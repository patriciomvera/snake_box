import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s18033 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 112160789856286) (lf 90119) (lf 90119)) (node (lf 7010555477762724118670) (lf 8191345238716696985614) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9076798002144061571270) (lf 1040507)) (node (node (lf 81605370651179753903570950) (lf 1135026961187029044) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8389091373) (lf 1153049058291286042) (lf 8389091373) (lf 8389091373)) (lf 140202699514015) (lf 3227927)) (node (node (lf 1269901) (lf 1022413881966198798) (lf 1269901) (lf 1269901)) (node (lf 5973286983) (lf 8117396151526836600880) (lf 5973286983) (lf 5973286983)) (lf 2056429) (lf 3457383)) (node (node (lf 11275640994) (lf 8560009903114404757516) (lf 11275640994) (lf 11275640994)) (lf 131406606508239) (lf 9445818464106941382832) (lf 1135002772669693998))) (node (node (node (lf 1105927) (lf 837765192095219756) (lf 1105927) (lf 1105927)) (node (lf 1080961229026295952) (lf 8117288050842128351254) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 104576584825608357357961290) (lf 14093884496544902398014)) (node (node (lf 2214731789) (lf 131953878499386) (lf 2214731789) (lf 2214731789)) (node (lf 17114325179) (lf 7674674284960909033504) (lf 17114325179) (lf 17114325179)) (lf 130307766132933) (lf 3227943)) (node (node (lf 52229017165839) (lf 1022413883174158368) (lf 52229017165839) (lf 52229017165839)) (node (lf 15638077641) (lf 1153035865627951152) (lf 15638077641) (lf 15638077641)) (lf 8389501029) (lf 3375481)) (node (node (lf 2751782949) (lf 1153035863212032012) (lf 2751782949) (lf 2751782949)) (lf 101553901283135817486237712) (lf 9224480056518695862450) (lf 981896878013235276))) (node (node (node (lf 1187975) (lf 16107044908) (lf 1187975) (lf 1187975)) (node (lf 12819259559) (lf 8191183113528157863958) (lf 12819259559) (lf 12819259559)) (lf 191323345494106) (lf 141304359002353)) (node (node (lf 1812127763) (lf 9150621006130030886998) (lf 1812127763) (lf 1812127763)) (node (lf 466977) (lf 8117504229121800667168) (lf 466977) (lf 466977)) (lf 9076870068535266394310) (lf 3342661)) (node (node (lf 105014166282383) (lf 936845486160740400) (lf 105014166282383) (lf 105014166282383)) (node (lf 51132727140421) (lf 8117459209618201296958) (lf 51132727140421) (lf 51132727140421)) (lf 8523735143) (lf 3539327)) (node (node (lf 15637749925) (lf 6493974567954688507918) (lf 15637749925) (lf 15637749925)) (lf 14698602707) (lf 8523800679) (lf 1026940570868416602))) (node (node (node (lf 13624254603) (lf 9150611976940543574062) (lf 13624254603) (lf 13624254603)) (node (lf 16711622825) (lf 6493974574551758274586) (lf 16711622825) (lf 16711622825)) (lf 52232909873183) (lf 3227913)) (node (node (lf 10404224882845061103626) (lf 1022408384273760268) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1026932878649893058) (lf 1153030367264423972) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 136905372803303) (lf 3178841)) (node (node (lf 8191210140077751713934) (lf 1022439174492110918) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8707854109071898083468) (lf 1153043563685855302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1974385) (lf 9060122668)) (node (node (lf 3288703013) (lf 1153018271159943182) (lf 3288703013) (lf 3288703013)) (lf 1761367) (lf 13872496543863466164280) (lf 1135039056553410672)))) (node (node (node (node (lf 286739) (lf 8412679154799943008286) (lf 286739) (lf 286739)) (node (lf 8781505959783715618958) (lf 5903651740395191353366) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9076798002144061472918) (lf 2089211)) (node (node (lf 113811198697611) (lf 16643981364) (lf 113811198697611) (lf 113811198697611)) (node (lf 8389042221) (lf 8560027928508030550048) (lf 8389042221) (lf 8389042221)) (lf 1144036915530023070) (lf 3162395)) (node (node (lf 1810593) (lf 1022425976594284558) (lf 1810593) (lf 1810593)) (node (lf 7047028805) (lf 7674701315354766327856) (lf 7047028805) (lf 7047028805)) (lf 2056431) (lf 3359083)) (node (node (lf 15302197413) (lf 6789194529629104635916) (lf 15302197413) (lf 15302197413)) (lf 8781650092566125297862) (lf 974931) (lf 119855827861556))) (node (node (node (lf 581639) (lf 102258474123308) (lf 581639) (lf 581639)) (node (lf 1532083) (lf 6789140491931134230550) (lf 1532083) (lf 1532083)) (lf 122610379350227) (lf 141304358953151)) (node (node (lf 5436088337) (lf 125358016593996) (lf 5436088337) (lf 5436088337)) (node (lf 12819226783) (lf 1153022670414479392) (lf 12819226783) (lf 12819226783)) (lf 8707908163813707907236) (lf 3408175)) (node (node (lf 34636696870927) (lf 1022431475360464928) (lf 34636696870927) (lf 34636696870927)) (node (lf 6107537483) (lf 1153043562209460272) (lf 6107537483) (lf 6107537483)) (lf 7315497005) (lf 3187075)) (node (node (lf 3288670245) (lf 6493929531958414721038) (lf 3288670245) (lf 3288670245)) (lf 132505178595529) (lf 8389566565) (lf 1117004866834595916))) (node (node (node (lf 1646737) (lf 1080989262411497516) (lf 1646737) (lf 1646737)) (node (lf 16577454231) (lf 8117423158830949711894) (lf 16577454231) (lf 16577454231)) (lf 1810651) (lf 141304291885296)) (node (node (lf 10256777027746147745798) (lf 126459138850916) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1597507) (lf 8191345248612301635616) (lf 1597507) (lf 1597507)) (lf 1908841) (lf 3260743)) (node (node (lf 105014032031895) (lf 1044959919931719728) (lf 105014032031895) (lf 105014032031895)) (node (lf 100344827939109294114947140) (lf 1153035866567475262) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523735087) (lf 918821194462494750)) (node (node (lf 8560118009301034123428) (lf 7674566188674247294990) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1777875) (lf 16712130791) (lf 15435874309))) (node (node (node (lf 13624369291) (lf 927843783054671924) (lf 13624369291) (lf 13624369291)) (node (lf 3959840811) (lf 1153009475872096282) (lf 3959840811) (lf 3959840811)) (lf 69825364418591) (lf 3195149)) (node (node (lf 10671579275) (lf 1022424876948422668) (lf 10671579275) (lf 10671579275)) (node (lf 98531217785703672605851654) (lf 8560081975002093977638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136904835899561) (lf 3359067)) (node (node (lf 10805829777) (lf 7674485122781442850828) (lf 10805829777) (lf 10805829777)) (node (lf 52232238784583) (lf 1153043564356943952) (lf 52232238784583) (lf 52232238784583)) (lf 13577312605488510795824) (lf 1105964)) (node (node (lf 1433647) (lf 8560117990604973473806) (lf 1433647) (lf 1433647)) (lf 103367511432038939215151174) (lf 141303956299993) (lf 1144052852877934716)))) (node (node (node (node (lf 1335431) (lf 126454441230366) (lf 1335431) (lf 1335431)) (node (lf 62125695688749) (lf 8191048005539336503318) (lf 62125695688749) (lf 62125695688749)) (lf 12691900403601495359512) (lf 14020088513050675347548)) (node (node (lf 7600842263877932630150) (lf 1144046255204073524) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8523341883) (lf 7231916398394055458848) (lf 8523341883) (lf 8523341883)) (lf 1876195) (lf 3178785)) (node (node (lf 18144022454295) (lf 140752723230734) (lf 18144022454295) (lf 18144022454295)) (node (lf 13490512069) (lf 8117450194722365145136) (lf 13490512069) (lf 13490512069)) (lf 1859755) (lf 3285391)) (node (node (lf 10847144904496058220550) (lf 8117360102938608271372) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 8781650092566125265038) (lf 2007251) (lf 918836587625283642))) (node (node (node (lf 1630343) (lf 12482723884) (lf 1630343) (lf 1630343)) (node (lf 12819308723) (lf 7010555464011580047382) (lf 12819308723) (lf 12819308723)) (lf 122610245001371) (lf 140204310257855)) (node (node (lf 11879456911) (lf 139651802185806) (lf 11879456911) (lf 11879456911)) (node (lf 1144019321196232862) (lf 1153025968949411872) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 57731273252903) (lf 3277113)) (node (node (lf 52228882882575) (lf 140752723378208) (lf 52228882882575) (lf 52228882882575)) (node (lf 14698520779) (lf 1153025970560024632) (lf 14698520779) (lf 14698520779)) (lf 16980484325) (lf 3416479)) (node (node (lf 7046832169) (lf 8191029986742780477454) (lf 7046832169) (lf 7046832169)) (lf 1080978823360118928) (lf 2040053) (lf 13825531982))) (node (node (node (lf 1006739467) (lf 11677368366) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974287270038) (lf 8191246163922941165590) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1810637) (lf 3195139)) (node (node (lf 117658348609670) (lf 139653412798566) (lf 117658348609670) (lf 117658348609670)) (node (lf 14161600707) (lf 1153049058693939232) (lf 14161600707) (lf 14161600707)) (lf 62129454243881) (lf 3440975)) (node (node (lf 122608365592731) (lf 1022424880303865918) (lf 122608365592731) (lf 122608365592731)) (node (lf 114912724033677) (lf 1153035866970128452) (lf 114912724033677) (lf 114912724033677)) (lf 16175194319) (lf 10604306462)) (node (node (lf 3959808043) (lf 1153009475066789902) (lf 3959808043) (lf 3959808043)) (lf 1810649) (lf 17114783959) (lf 17046757502))) (node (node (node (lf 9887797105876965343236) (lf 1026932871938015284) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1126004372998078618) (lf 8191147086930162090010) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 140202699612375) (lf 3162383)) (node (node (lf 14698111115) (lf 1022438071088152588) (lf 14698111115) (lf 14698111115)) (node (lf 7896134315035445444742) (lf 8117459196424061763622) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9150634525732254580904) (lf 3195229)) (node (node (lf 2886000675) (lf 6789077436038792790028) (lf 2886000675) (lf 2886000675)) (node (lf 52232104534031) (lf 1153043565162250332) (lf 52232104534031) (lf 52232104534031)) (lf 132507057856721) (lf 138547525812268)) (node (node (lf 34637770711055) (lf 1153025967741452302) (lf 34637770711055) (lf 34637770711055)) (lf 135804653084887) (lf 141303956185305) (lf 918821190502875166)))) (node (node (node (node (lf 106663500660870) (lf 9150611968144450551838) (lf 106663500660870) (lf 106663500660870)) (node (lf 97318457376912) (lf 6789122477532624715798) (lf 97318457376912) (lf 97318457376912)) (lf 16711885001) (lf 1139548161054703836)) (node (node (lf 1140973581) (lf 9298086856935755857978) (lf 1140973581) (lf 1140973581)) (node (lf 69823216705583) (lf 8560081971703559094304) (lf 69823216705583) (lf 69823216705583)) (lf 1876069) (lf 3178789)) (node (node (lf 18144022421519) (lf 1022424877619511318) (lf 18144022421519) (lf 18144022421519)) (node (lf 14027399365) (lf 1153030368069730352) (lf 14027399365) (lf 14027399365)) (lf 7584194661) (lf 3482023)) (node (node (lf 15503515811) (lf 8117396131735627300876) (lf 15503515811) (lf 15503515811)) (lf 62127843434573) (lf 2023603) (lf 1026922978682372154))) (node (node (node (lf 335897) (lf 13825065004) (lf 335897) (lf 335897)) (node (lf 12819308695) (lf 7010591492808599076886) (lf 12819308695) (lf 12819308695)) (lf 9224362949183415074970) (lf 9445881521099733975230)) (node (node (lf 14026940557) (lf 126458199326806) (lf 14026940557) (lf 14026940557)) (node (lf 4228325425) (lf 8560172043696106668064) (lf 4228325425) (lf 4228325425)) (lf 131407277777095) (lf 3195205)) (node (node (lf 122606352326811) (lf 140754334040102) (lf 122606352326811) (lf 122606352326811)) (node (lf 13893197963) (lf 8117504242315940200504) (lf 13893197963) (lf 13893197963)) (lf 7584211047) (lf 3408255)) (node (node (lf 12416524455) (lf 7010456380421731205134) (lf 12416524455) (lf 12416524455)) (lf 6107619411) (lf 2023543) (lf 1035945571099918422))) (node (node (node (lf 2885804043) (lf 113261375242286) (lf 2885804043) (lf 2885804043)) (node (lf 1515577) (lf 8191345243114743496726) (lf 1515577) (lf 1515577)) (lf 52232909938767) (lf 3547567)) (node (node (lf 3825475609) (lf 1022399588180606988) (lf 3825475609) (lf 3825475609)) (node (lf 97926681079912863791333380) (lf 1153018272636338212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 108807456308923179341512744) (lf 3244369)) (node (node (lf 122608365592719) (lf 1022438074846249028) (lf 122608365592719) (lf 122608365592719)) (node (lf 8707854109071898132676) (lf 1153035867104346182) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040911023) (lf 1116979578067157022)) (node (node (lf 12550758539) (lf 7010555459613533536270) (lf 12550758539) (lf 12550758539)) (lf 1810629) (lf 2023639) (lf 1144039658738401380))) (node (node (node (lf 112159850864778) (lf 14362001460) (lf 112159850864778) (lf 112159850864778)) (node (lf 483373) (lf 8117459189826991996954) (lf 483373) (lf 483373)) (lf 140202699612319) (lf 3293455)) (node (node (lf 120409073868939) (lf 1022401787338113038) (lf 120409073868939) (lf 120409073868939)) (node (lf 8486466157489704943750) (lf 1153042462026727462) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 893003) (lf 3391845)) (node (node (lf 12013854883) (lf 6789122472035066576908) (lf 12013854883) (lf 12013854883)) (lf 122609573945547) (lf 141303419117745) (lf 1035923580867362862)) (node (node (lf 105015240155303) (lf 1153030365788028942) (lf 105015240155303) (lf 105015240155303)) (lf 122609976631447) (lf 9445854497302812360888) (lf 7527109338470707314718))))) (node (node (node (node (node (lf 548871) (lf 9298077834343338311710) (lf 548871) (lf 548871)) (node (lf 8781505959783715651750) (lf 1153042460416114702) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8191327264458147414166) (lf 1007707)) (node (node (lf 81605370723237347941498886) (lf 15301640244) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 434221) (lf 6789140497428692369440) (lf 434221) (lf 434221)) (lf 1144036915530088654) (lf 3277079)) (node (node (lf 1810587) (lf 1022418280012775438) (lf 1810587) (lf 1810587)) (node (lf 7047028807) (lf 8191183127821809025072) (lf 7047028807) (lf 7047028807)) (lf 1941707) (lf 3178857)) (node (node (lf 125355601207458) (lf 6789140486433576091660) (lf 125355601207458) (lf 125355601207458)) (lf 122609573945487) (lf 9445818463007429755056) (lf 1144009971924451374))) (node (node (node (lf 122887) (lf 918829986595848236) (lf 122887) (lf 122887)) (node (lf 131953274978448) (lf 8191075027137100775446) (lf 131953274978448) (lf 131953274978448)) (lf 104576584825608357357961242) (lf 14093884496544365527102)) (node (node (lf 3288473613) (lf 138550948364346) (lf 3288473613) (lf 3288473613)) (node (lf 105015911243935) (lf 8117396142730743578656) (lf 105015911243935) (lf 105015911243935)) (lf 128108474179749) (lf 3309863)) (node (node (lf 17044242358287) (lf 1022418281220735008) (lf 17044242358287) (lf 17044242358287)) (node (lf 15638143177) (lf 1153040263674527792) (lf 15638143177) (lf 15638143177)) (lf 7315693613) (lf 3408249)) (node (node (lf 3288670247) (lf 1153042460281896972) (lf 3288670247) (lf 3288670247)) (lf 12396716465226540187664) (lf 8389599349) (lf 13691314252))) (node (node (node (lf 1384583) (lf 16643981356) (lf 1384583) (lf 1384583)) (node (lf 12819259543) (lf 8560117995003019984918) (lf 12819259543) (lf 12819259543)) (lf 191323345494092) (lf 141304358969585)) (node (node (lf 1237015) (lf 125358956118106) (lf 1237015) (lf 1237015)) (node (lf 401441) (lf 8191291205416773091360) (lf 401441) (lf 401441)) (lf 9076870068535266394278) (lf 3162439)) (node (node (lf 122606352326799) (lf 1022431476434206768) (lf 122606352326799) (lf 122606352326799)) (node (lf 44535388872717) (lf 1153030369009254462) (lf 44535388872717) (lf 44535388872717)) (lf 7449927759) (lf 86870478651422)) (node (node (lf 12416589993) (lf 6789122473134578204686) (lf 12416589993) (lf 12416589993)) (lf 14430134467) (lf 8523800663) (lf 1117012563415990362))) (node (node (node (lf 10403045515) (lf 8855473078959908634670) (lf 10403045515) (lf 10403045515)) (node (lf 16644513960) (lf 7010483408616565243930) (lf 16644513960) (lf 16644513960)) (lf 69825364451359) (lf 3260681)) (node (node (lf 10404368998033136959498) (lf 1022413881831981068) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1630279) (lf 1153035864822644772) (lf 1630279) (lf 1630279)) (lf 132506789404841) (lf 3227993)) (node (node (lf 1318945) (lf 140754334302278) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 1153049061244076102) (lf 1695823) (lf 1695823)) (lf 62129454063665) (lf 102263641554988)) (node (node (lf 26941055082509) (lf 7231952417295469838350) (lf 26941055082509) (lf 26941055082509)) (lf 52232775720983) (lf 13872496543863466033208) (lf 1135043454599921784)))) (node (node (node (node (lf 548899) (lf 8486466131094915432478) (lf 548899) (lf 548899)) (node (lf 8781505959233624260750) (lf 6493947550754970746902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9076798001593970114710) (lf 2056411)) (node (node (lf 113811198828687) (lf 16912449588) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564735) (lf 8560036935707285307424) (lf 1564735) (lf 1564735)) (lf 1144036915261587614) (lf 3195163)) (node (node (lf 1810573) (lf 1022431474152505358) (lf 1810573) (lf 1810573)) (node (lf 5973352521) (lf 8560145030894435418160) (lf 5973352521) (lf 5973352521)) (lf 1958091) (lf 3391851)) (node (node (lf 1368103) (lf 7010555458514021908492) (lf 1368103) (lf 1368103)) (lf 8191291231262545068174) (lf 111830139851395718072385586) (lf 1105972))) (node (node (node (lf 1171591) (lf 112155286732844) (lf 1171591) (lf 1171591)) (node (lf 1466531) (lf 8191093041535610290198) (lf 1466531) (lf 1466531)) (lf 122610379350171) (lf 141304358887647)) (node (node (lf 5436219409) (lf 117661569302606) (lf 5436219409) (lf 5436219409)) (node (lf 17114325167) (lf 7674701306558673305632) (lf 17114325167) (lf 17114325167)) (lf 9003056068993060733092) (lf 3457327)) (node (node (lf 52228882915343) (lf 1022435873407041568) (lf 52228882915343) (lf 52228882915343)) (node (lf 6107553867) (lf 1153049059767681072) (lf 6107553867) (lf 6107553867)) (lf 16175177957) (lf 3219847)) (node (node (lf 3825541157) (lf 6789077437138304417806) (lf 3825541157) (lf 3825541157)) (lf 1080978823360118984) (lf 7852564533) (lf 1135019265344110668))) (node (node (node (lf 1646761) (lf 1080990361923141676) (lf 1646761) (lf 1646761)) (node (lf 16577257623) (lf 8560145016600784257046) (lf 16577257623) (lf 16577257623)) (lf 14832853197) (lf 141304291852528)) (node (node (lf 10256777031044749778950) (lf 131956697071716) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4765294659) (lf 8560280130087163756576) (lf 4765294659) (lf 4765294659)) (lf 62129454243941) (lf 3293511)) (node (node (lf 122606218076311) (lf 140749300326448) (lf 122606218076311) (lf 122606218076311)) (node (lf 114912724082829) (lf 1153040264614051902) (lf 114912724082829) (lf 114912724082829)) (lf 7449731119) (lf 927828393717252126)) (node (node (lf 1400875) (lf 8117288046444081840142) (lf 1400875) (lf 1400875)) (lf 1810643) (lf 16712130775) (lf 15436144742))) (node (node (node (lf 7453250302387237781643) (lf 963872580610506804) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015911276699) (lf 6789194537325686030362) (lf 105015911276699) (lf 105015911276699)) (lf 69825364353055) (lf 3244301)) (node (node (lf 12550660251) (lf 1022425976460066828) (lf 12550660251) (lf 12550660251)) (node (lf 98531217821732469624815622) (lf 1153018272770555942) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9150666052579048063176) (lf 3391835)) (node (node (lf 10805821584) (lf 8190993956846249820172) (lf 10805821584) (lf 10805821584)) (node (lf 44535523106831) (lf 1153049061915164752) (lf 44535523106831) (lf 44535523106831)) (lf 132507192074449) (lf 126452897726508)) (node (node (lf 34637904994343) (lf 1153022669206519822) (lf 34637904994343) (lf 34637904994343)) (lf 122610110882003) (lf 136905775456473) (lf 837756396002181150)))) (node (node (node (node (lf 1335435) (lf 138549069316126) (lf 1335435) (lf 1335435)) (node (lf 3288719377) (lf 1153006177068728342) (lf 3288719377) (lf 3288719377)) (lf 1549304248486395928) (lf 9445872513900345131228)) (node (node (lf 7600842271574581174406) (lf 112162668904506) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8523341871) (lf 7674638256163890004000) (lf 8523341871) (lf 8523341871)) (lf 1892579) (lf 3211553)) (node (node (lf 18144022454287) (lf 140754333843470) (lf 18144022454287) (lf 18144022454287)) (node (lf 14027399367) (lf 1153029268558086192) (lf 14027399367) (lf 14027399367)) (lf 2056363) (lf 3375473)) (node (node (lf 10847144907794660253702) (lf 1153018271025725452) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 8781650092016033906830) (lf 2007219) (lf 927843786880041018))) (node (node (node (lf 204817) (lf 1116994970222805036) (lf 204817) (lf 204817)) (node (lf 12416606375) (lf 7674638250666331865110) (lf 12416606375) (lf 12416606375)) (lf 9224371956933029675210) (lf 140203773386943)) (node (node (lf 14026940559) (lf 9150611994532729618510) (lf 14026940559) (lf 14026940559)) (node (lf 516153) (lf 7305793446681575456800) (lf 516153) (lf 516153)) (lf 108203214782563847118798918) (lf 3350935)) (node (node (lf 88521357615255) (lf 1022413883442593828) (lf 88521357615255) (lf 88521357615255)) (node (lf 13758980235) (lf 7674728341350577111096) (lf 13758980235) (lf 13758980235)) (lf 15906676941) (lf 3506557)) (node (node (lf 7046897705) (lf 1153003977508569102) (lf 7046897705) (lf 7046897705)) (lf 1080978823360086160) (lf 16980549861) (lf 1135020364855738446))) (node (node (node (lf 1812045835) (lf 1026916379263402030) (lf 1812045835) (lf 1812045835)) (node (lf 1107986675349635222) (lf 1153030366324899862) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 2072797) (lf 3260675)) (node (node (lf 2214797335) (lf 139654889193596) (lf 2214797335) (lf 2214797335)) (node (lf 8338874188302428700867) (lf 1153012775078117412) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66528037642341) (lf 3457359)) (node (node (lf 105014031999119) (lf 1022425980218163268) (lf 105014031999119) (lf 105014031999119)) (node (lf 121510062301325) (lf 1153042464039993412) (lf 121510062301325) (lf 121510062301325)) (lf 16175194287) (lf 1026907585519583262)) (node (node (lf 90067113590792198824411146) (lf 8191093037137563779086) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 16443449541) (lf 2089207) (lf 1035953267681312868))) (node (node (node (lf 9887797121270329483268) (lf 981897974504865844) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1126002723126591642) (lf 8560081968405024210970) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 122610245099679) (lf 3211535)) (node (node (lf 14698373275) (lf 1022439170599796748) (lf 14698373275) (lf 14698373275)) (node (lf 8486430125394151096454) (lf 1153030367398641702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9150666052579047833768) (lf 3244381)) (node (node (lf 11208532131) (lf 7010438364923710062604) (lf 11208532131) (lf 11208532131)) (node (lf 52232104501263) (lf 1153049062720471132) (lf 52232104501263) (lf 52232104501263)) (lf 141303419347153) (lf 837765197262700590)) (node (node (lf 91277957943850287122169894) (lf 1153029266276384782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 122610110881943) (lf 141303956054201) (lf 10603626526)))) (node (node (node (node (lf 106501) (lf 9150620975343705309214) (lf 106501) (lf 106501)) (node (lf 131953275027624) (lf 7010483406417541988374) (lf 131953275027624) (lf 131953275027624)) (lf 136354006221000) (lf 2089087)) (node (node (lf 2214731791) (lf 9298122885732774887482) (lf 2214731791) (lf 2214731791)) (node (lf 69823216607263) (lf 1153018272367902752) (lf 69823216607263) (lf 69823216607263)) (lf 57731139018789) (lf 3195173)) (node (node (lf 34636831121431) (lf 1022424877887946778) (lf 34636831121431) (lf 34636831121431)) (node (lf 14564270277) (lf 8117504237917893689392) (lf 14564270277) (lf 14564270277)) (lf 8389533805) (lf 3391859)) (node (node (lf 15503581351) (lf 8560117989505461846028) (lf 15503581351) (lf 15503581351)) (lf 62127843434513) (lf 1859795) (lf 1116994971229945914))) (node (node (node (lf 598041) (lf 14362001452) (lf 598041) (lf 598041)) (node (lf 16577454265) (lf 7231952421693516349462) (lf 16577454265) (lf 16577454265)) (lf 9224371956382669815962) (lf 9445881521099197104318)) (node (node (lf 11879587985) (lf 139652339056726) (lf 11879587985) (lf 11879587985)) (node (lf 4228325409) (lf 7674737335355692335136) (lf 4228325409) (lf 4228325409)) (lf 128108608413863) (lf 3227973)) (node (node (lf 88521357582479) (lf 1022418282294476848) (lf 88521357582479) (lf 88521357582479)) (node (lf 14698504387) (lf 8560226100085774745656) (lf 14698504387) (lf 14698504387)) (lf 8523751535) (lf 3441023)) (node (node (lf 15637749927) (lf 8117261024846317568014) (lf 15637749927) (lf 15637749927)) (lf 1761491) (lf 8523817079) (lf 1135024762902249558))) (node (node (node (lf 9597722763) (lf 131953073193006) (lf 9597722763) (lf 9597722763)) (node (lf 3825639449) (lf 1153042460952985622) (lf 3825639449) (lf 3825639449)) (lf 69825364451415) (lf 3383707)) (node (node (lf 5972959257) (lf 1022401787203895308) (lf 5972959257) (lf 5972959257)) (node (lf 11953940559313576148996) (lf 7231952429390097743908) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 108807751488355205487591464) (lf 3260753)) (node (node (lf 7010483411371519295630) (lf 1022439174357893188) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8117504253868195217548) (lf 1153040265150922822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114718415) (lf 1134993976576671774)) (node (node (lf 837765199679471754) (lf 7674638246268285353998) (lf 837765199679471754) (lf 837765199679471754)) (lf 2007261) (lf 2039929) (lf 1117019160485757030))) (node (node (node (lf 1171471) (lf 1035945568885194804) (lf 1171471) (lf 1171471)) (node (lf 1024059) (lf 1153035864151556122) (lf 1024059) (lf 1024059)) (lf 140202699579599) (lf 3326223)) (node (node (lf 981886983952621706) (lf 1022405085873045518) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1646665) (lf 7010591507102250238000) (lf 1646665) (lf 1646665)) (lf 109412288176133264657432618) (lf 3457381)) (node (node (lf 55528894341157) (lf 7231844329804901122060) (lf 55528894341157) (lf 55528894341157)) (lf 122609573945543) (lf 9445818464107210014928) (lf 1080959577141149742)) (node (node (lf 97318524477583) (lf 8191291195521168441358) (lf 97318524477583) (lf 97318524477583)) (lf 118211661586583) (lf 9445854497302812229816) (lf 102265185058846))))) (node (node (node (node (node (lf 155659) (lf 113260301500446) (lf 155659) (lf 155659)) (node (lf 8781442908838841073806) (lf 1153043559927758862) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9076798002144061571222) (lf 1007675)) (node (node (lf 81605370723245044522893318) (lf 15435874356) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1024053) (lf 7674584212968361459744) (lf 1024053) (lf 1024053)) (lf 1004422578034032798) (lf 3293463)) (node (node (lf 14832328845) (lf 1022421578547707918) (lf 14832328845) (lf 14832328845)) (node (lf 5436416069) (lf 8560118009296671146032) (lf 5436416069) (lf 5436416069)) (lf 1941675) (lf 3211625)) (node (node (lf 125355601207458) (lf 7231862344203410636812) (lf 125355601207458) (lf 125355601207458)) (lf 122609439694991) (lf 974965) (lf 102263641554996))) (node (node (node (lf 188423) (lf 11677319212) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 8560009908611962896406) (lf 1466419) (lf 1466419)) (lf 104576584825608357357895706) (lf 115457101795695841518534718)) (node (node (lf 5435957261) (lf 113263388508236) (lf 5435957261) (lf 5435957261)) (node (lf 140200551866543) (lf 8191183119025716002848) (lf 140200551866543) (lf 140200551866543)) (lf 9003074085041039229124) (lf 3244331)) (node (node (lf 34636696870935) (lf 1022424878290599968) (lf 34636696870935) (lf 34636696870935)) (node (lf 1663051) (lf 1153042462697816112) (lf 1663051) (lf 1663051)) (lf 8389501005) (lf 3424633)) (node (node (lf 3825541159) (lf 5682272792713718054926) (lf 3825541159) (lf 3825541159)) (lf 12396716465226405969936) (lf 8121131109) (lf 1026932874287022156))) (node (node (node (lf 1646727) (lf 16912449580) (lf 1646727) (lf 1646727)) (node (lf 12013854871) (lf 7231979443291280621590) (lf 12013854871) (lf 12013854871)) (lf 14832853197) (lf 141304224751857)) (node (node (lf 10256524826167014998022) (lf 126458467762266) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3825606689) (lf 8560226086891635212320) (lf 3825606689) (lf 3825606689)) (lf 8781695141208057757862) (lf 3211591)) (node (node (lf 122608365609119) (lf 1022438073504071728) (lf 122608365609119) (lf 122608365609119)) (node (lf 51132727140365) (lf 8117504245614475083838) (lf 51132727140365) (lf 51132727140365)) (lf 7449927727) (lf 783713205641134110)) (node (node (lf 15637815465) (lf 7010483402019495477262) (lf 15637815465) (lf 15637815465)) (lf 14698569923) (lf 7986798679) (lf 1144034161180262490))) (node (node (node (lf 13624270987) (lf 9150620984139798331438) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 8117288053041151606810) (lf 1531963) (lf 1531963)) (lf 69825364418639) (lf 3326217)) (node (node (lf 10404369013426501148690) (lf 1022418279878557708) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 56630687948871) (lf 1153049058962374692) (lf 56630687948871) (lf 56630687948871)) (lf 136904835915945) (lf 3277145)) (node (node (lf 2214846481) (lf 140754334580840) (lf 2214846481) (lf 2214846481)) (node (lf 52232238784587) (lf 8191345275000580702288) (lf 52232238784587) (lf 52232238784587)) (lf 13577312605488510992464) (lf 112159246352428)) (node (node (lf 3288702989) (lf 8117396132835138928654) (lf 3288702989) (lf 3288702989)) (lf 48934106488855) (lf 13872496543862660726840) (lf 1144050653250650119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119857371365406) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 7010456384819777716246) (lf 1450033) (lf 1450033)) (lf 1777753) (lf 2056379)) (node (node (lf 6420178585566483398790) (lf 17046683700) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4228341807) (lf 6789194540624220913696) (lf 4228341807) (lf 4228341807)) (lf 827491) (lf 3244315)) (node (node (lf 120957017735308) (lf 1022435872199081998) (lf 120957017735308) (lf 120957017735308)) (node (lf 7047094345) (lf 1153025970023153712) (lf 7047094345) (lf 7047094345)) (lf 1958059) (lf 3457387)) (node (node (lf 10846892702916925472774) (lf 7231916387398939181068) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 8781587041621250719886) (lf 2023669) (lf 131950455947316))) (node (node (node (lf 1237127) (lf 426028) (lf 1237127) (lf 1237127)) (node (lf 12550824099) (lf 1153012774138593302) (lf 12550824099) (lf 12550824099)) (lf 121510733373595) (lf 141304358887615)) (node (node (lf 9731956877) (lf 119860592590926) (lf 9731956877) (lf 9731956877)) (node (lf 17114325151) (lf 8117423164328507850784) (lf 17114325151) (lf 17114325151)) (lf 9003074083391570215076) (lf 3227955)) (node (node (lf 52231030431771) (lf 1022439171941974048) (lf 52231030431771) (lf 52231030431771)) (node (lf 13893214411) (lf 7674701319752812838968) (lf 13893214411) (lf 13893214411)) (lf 16980517101) (lf 3375485)) (node (node (lf 7046766629) (lf 7010438366023221690382) (lf 7046766629) (lf 7046766629)) (lf 941365585509941392) (lf 16980582645) (lf 1144026464598868044))) (node (node (node (lf 109962438246534) (lf 1135039055815114796) (lf 109962438246534) (lf 109962438246534)) (node (lf 855785096216887446) (lf 1153025968278323222) (lf 855785096216887446) (lf 855785096216887446)) (lf 16980353243) (lf 141304157634800)) (node (node (lf 10256777031044682629126) (lf 139653278580836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13356277955) (lf 1153042461624074272) (lf 13356277955) (lf 13356277955)) (lf 66527500755045) (lf 3342663)) (node (node (lf 105014032031887) (lf 140749300523056) (lf 105014032031887) (lf 105014032031887)) (node (lf 121510062301381) (lf 1153042463637340222) (lf 121510062301381) (lf 121510062301381)) (lf 16175194343) (lf 963857190736281630)) (node (node (lf 3154485291) (lf 8191075022739054264334) (lf 3154485291) (lf 3154485291)) (lf 1728709) (lf 2040055) (lf 16107233392))) (node (node (node (lf 1155085) (lf 12482723892) (lf 1155085) (lf 1155085)) (node (lf 105015911211163) (lf 7010555466210603302938) (lf 105015911211163) (lf 105015911211163)) (lf 12913148743045081579550) (lf 3260685)) (node (node (lf 14698143899) (lf 1022431474018287628) (lf 14698143899) (lf 14698143899)) (node (lf 127007486173379) (lf 8560118003799113007142) (lf 127007486173379) (lf 127007486173379)) (lf 9150666052579048063144) (lf 3473755)) (node (node (lf 1335331) (lf 1152999579327774732) (lf 1335331) (lf 1335331)) (node (lf 52232238784527) (lf 1153042465382170712) (lf 52232238784527) (lf 52232238784527)) (lf 141303419363537) (lf 131950455947308)) (node (node (lf 26941189316623) (lf 8117423154432903200782) (lf 26941189316623) (lf 26941189316623)) (lf 119311441748119) (lf 136905775325369) (lf 10603560990)))) (node (node (node (node (lf 1597579) (lf 139648580960286) (lf 1597579) (lf 1597579)) (node (lf 7583703087) (lf 6051252714582900473878) (lf 7583703087) (lf 7583703087)) (lf 14564384969) (lf 1153060609606975708)) (node (node (lf 7600842271574514024582) (lf 7896134307331279798330) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8523341855) (lf 8117360113933724549152) (lf 8523341855) (lf 8523341855)) (lf 1859779) (lf 3244321)) (node (node (lf 34636831121435) (lf 1022405086409916438) (lf 34636831121435) (lf 34636831121435)) (node (lf 14564270279) (lf 7674737344151785357360) (lf 14564270279) (lf 14564270279)) (lf 1663147) (lf 3408241)) (node (node (lf 11745435815) (lf 7231952416195958210572) (lf 11745435815) (lf 11745435815)) (lf 1712209) (lf 2023651) (lf 981886982408585274))) (node (node (node (lf 335889) (lf 13690830892) (lf 335889) (lf 335889)) (node (lf 12416606359) (lf 8191147084731138834454) (lf 12416606359) (lf 12416606359)) (lf 9224371956933029675162) (lf 9445881521099734106334)) (node (node (lf 10805715085) (lf 119861129461846) (lf 10805715085) (lf 10805715085)) (node (lf 516145) (lf 7674728328156437577760) (lf 516145) (lf 516145)) (lf 108203214782563847118798886) (lf 3522881)) (node (node (lf 88521357615247) (lf 1022424878559035428) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893198019) (lf 8560172056890246201400) (lf 13893198019) (lf 13893198019)) (lf 16980484301) (lf 3359103)) (node (node (lf 11342766245) (lf 5903651735997144842254) (lf 11342766245) (lf 11342766245)) (lf 1080978823225868432) (lf 2072821) (lf 1144027564110495822))) (node (node (node (lf 5033271307) (lf 1116988373152989230) (lf 5033271307) (lf 5033271307)) (node (lf 1107989974287171734) (lf 8191291199919214952470) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 16980353229) (lf 3416479)) (node (node (lf 3825410071) (lf 9150621013826612281444) (lf 3825410071) (lf 3825410071)) (node (lf 1613893) (lf 7674638258362913259556) (lf 1613893) (lf 1613893)) (lf 62129454227497) (lf 3178833)) (node (node (lf 122606218043535) (lf 1022431477776384068) (lf 122606218043535) (lf 122606218043535)) (node (lf 130306155323533) (lf 8117504250012521594950) (lf 130306155323533) (lf 130306155323533)) (lf 17114718439) (lf 1035914784774340638)) (node (node (lf 12550791339) (lf 1153011674090078222) (lf 12550791339) (lf 12550791339)) (lf 1777861) (lf 16577781975) (lf 1117018059967332359))) (node (node (node (lf 13758472331) (lf 13825065012) (lf 13758472331) (lf 13758472331)) (node (lf 9224227823600260169882) (lf 1153018271965249562) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 140202699612367) (lf 3244303)) (node (node (lf 102815008776331) (lf 1044959917515800588) (lf 102815008776331) (lf 102815008776331)) (node (lf 8486466154191170060422) (lf 1153035864956862502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9150666052578913616040) (lf 3244383)) (node (node (lf 11476967587) (lf 6051252709085342334988) (lf 11476967587) (lf 11476967587)) (lf 100949364644900102929465414) (lf 132507057660081) (lf 927837189810274350)) (node (node (lf 91277957943850287122169870) (lf 8117459183229922230286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 119311441649815) (lf 136904835801273) (lf 1035914782559338526)))) (node (node (node (node (lf 303109) (lf 9298194927933650157598) (lf 303109) (lf 303109)) (node (lf 1080961229026295952) (lf 7231844335302459260950) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1794139) (lf 14093884496544902529118)) (node (node (lf 3288473615) (lf 9298140900131284402234) (lf 3288473615) (lf 3288473615)) (node (lf 12819325103) (lf 7010591498306157215776) (lf 12819325103) (lf 12819325103)) (lf 107598678076773038304280644) (lf 3227941)) (node (node (lf 52229017165847) (lf 1022407286104293408) (lf 52229017165847) (lf 52229017165847)) (node (lf 15638012101) (lf 8191291214212866113584) (lf 15638012101) (lf 15638012101)) (lf 7584194637) (lf 3424627)) (node (node (lf 8486285992611741450374) (lf 1153025967607234572) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 62127843418129) (lf 1859763) (lf 1135009369739460666))) (node (node (node (lf 598057) (lf 14630469676) (lf 598057) (lf 598057)) (node (lf 12416508055) (lf 7674674279463350894614) (lf 12416508055) (lf 12416508055)) (lf 1810525) (lf 9408965512754617893054)) (node (node (lf 14027071633) (lf 8486529212276024311894) (lf 14027071633) (lf 14027071633)) (node (lf 4228259873) (lf 8191246169420499304480) (lf 4228259873) (lf 4228259873)) (lf 131407143297191) (lf 3260741)) (node (node (lf 105014166282391) (lf 1022424879364341808) (lf 105014166282391) (lf 105014166282391)) (node (lf 14698504331) (lf 1153035866164822072) (lf 14698504331) (lf 14698504331)) (lf 7584211023) (lf 3473791)) (node (node (lf 11879653541) (lf 8191048001141289992206) (lf 11879653541) (lf 11879653541)) (lf 1794259) (lf 8121147495) (lf 1144031962157006934))) (node (node (node (lf 10403029131) (lf 8486529190285791756334) (lf 10403029131) (lf 10403029131)) (node (lf 8120639541) (lf 1153043560464629782) (lf 8120639541) (lf 8120639541)) (lf 52232909938719) (lf 3178761)) (node (node (lf 5973155865) (lf 1022405085738827788) (lf 5973155865) (lf 5973155865)) (node (lf 11953940561512800755716) (lf 7674674287159932289060) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 108807751488355205353373736) (lf 3342673)) (node (node (lf 8191075032088930599054) (lf 1044959921273897028) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8707854109071898132620) (lf 8191345269503022563398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114718383) (lf 1144001175831429150)) (node (node (lf 3020251173) (lf 8191147080333092323342) (lf 3020251173) (lf 3020251173)) (lf 2007237) (lf 66527500640313) (lf 1135033558995271782))) (node (node (node (lf 43433863667727) (lf 1135024762163740724) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959857197) (lf 1153042461221421082) (lf 3959857197) (lf 3959857197)) (lf 122609976598687) (lf 3162391)) (node (node (lf 1319067) (lf 1022407284896333838) (lf 1319067) (lf 1319067)) (node (lf 4899528773) (lf 7674674293757002055728) (lf 4899528773) (lf 4899528773)) (lf 1958125) (lf 3359079)) (node (node (lf 88255274378863047984037892) (lf 7674566187574735667212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 131405666967751) (lf 9445818464107210014896) (lf 1116988373152940039)) (node (node (lf 105015240155279) (lf 1153035863346249742) (lf 105015240155279) (lf 105015240155279)) (lf 122609976533143) (lf 9187586568371679461560) (lf 8855274911780210950174))))) (node (node (node (node (node (lf 548875) (lf 117658348077086) (lf 548875) (lf 548875)) (node (lf 8781505959783715651726) (lf 1153049057485979662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9076770979996205891734) (lf 2072827)) (node (node (lf 96217938911371) (lf 16107044916) (lf 96217938911371) (lf 96217938911371)) (node (lf 1024045) (lf 8191093047033168429088) (lf 1024045) (lf 1024045)) (lf 1144036915530088606) (lf 3326231)) (node (node (lf 1319053) (lf 1022424877082640398) (lf 1319053) (lf 1319053)) (node (lf 5973286981) (lf 1153022671488221232) (lf 5973286981) (lf 5973286981)) (lf 1958115) (lf 3228009)) (node (node (lf 15302172834) (lf 1153011673955860492) (lf 15302172834) (lf 15302172834)) (lf 122609439662223) (lf 958547) (lf 117656804573236))) (node (node (node (lf 319495) (lf 1135002771930857516) (lf 319495) (lf 319495)) (node (lf 11289668610479358230546) (lf 1153009475603660822) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 104576584825607806998102042) (lf 141304358953183)) (node (node (lf 3288604689) (lf 117661435084876) (lf 3288604689) (lf 3288604689)) (node (lf 140200551866527) (lf 8560118000500578123808) (lf 140200551866527) (lf 140200551866527)) (lf 9003074085041039229092) (lf 3359023)) (node (node (lf 52228882915351) (lf 1022425977802244128) (lf 52228882915351) (lf 52228882915351)) (node (lf 5302231115) (lf 8560289146082511536176) (lf 5302231115) (lf 5302231115)) (lf 8389500973) (lf 3449251)) (node (node (lf 7046766631) (lf 5903633721598635327502) (lf 7046766631) (lf 7046766631)) (lf 132505178595533) (lf 8121131061) (lf 1035940073541779532))) (node (node (node (lf 1384593) (lf 17046683692) (lf 1384593) (lf 1384593)) (node (lf 12819161239) (lf 7674701301061115166742) (lf 12819161239) (lf 12819161239)) (lf 16980353243) (lf 141304291885304)) (node (node (lf 84023517438318590189256710) (lf 139652607492186) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1441185969377509408) (lf 1153035864554209312) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 9076870067985174806694) (lf 3227975)) (node (node (lf 87421577519247) (lf 1022439173015715888) (lf 87421577519247) (lf 87421577519247)) (node (lf 51132458639373) (lf 8560226103384309628990) (lf 51132458639373) (lf 51132458639373)) (lf 8523735119) (lf 837756401169678366)) (node (node (lf 15637881001) (lf 7231844330904412749838) (lf 15637881001) (lf 15637881001)) (lf 14564352197) (lf 17114800375) (lf 15301927012))) (node (node (node (lf 11476885643) (lf 9298239972726016966702) (lf 11476885643) (lf 11476885643)) (node (lf 4228341787) (lf 8191075029336124031002) (lf 4228341787) (lf 4228341787)) (lf 52232641437727) (lf 3178765)) (node (node (lf 10404369013426501148682) (lf 1022421578413490188) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 98530627489893313900199942) (lf 6789194543922755797030) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 136905372803301) (lf 3342681)) (node (node (lf 1297054836638023696) (lf 5903597691702104670220) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 44535523139599) (lf 1153042464845299792) (lf 44535523139599) (lf 44535523139599)) (lf 13577312605488510992432) (lf 113258757996588)) (node (node (lf 3020201997) (lf 8191183109130111352846) (lf 3020201997) (lf 3020201997)) (lf 52232641372183) (lf 13872496542763149099064) (lf 1144050653854679160)))) (node (node (node (node (lf 1138823) (lf 125354929586206) (lf 1138823) (lf 1138823)) (node (lf 3288719405) (lf 8117261029244364079126) (lf 3288719405) (lf 3288719405)) (lf 1549287205854838808) (lf 2072701)) (node (node (lf 7600770206283894702214) (lf 1135033558256894004) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228341791) (lf 7010555469509138186272) (lf 4228341791) (lf 4228341791)) (lf 843875) (lf 3277083)) (node (node (lf 1302559) (lf 1044959917650018318) (lf 1302559) (lf 1302559)) (node (lf 7047159881) (lf 7674728336952530599984) (lf 7047159881) (lf 7047159881)) (lf 1859787) (lf 3506539)) (node (node (lf 88859811084653856798556166) (lf 7674638245168773726220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8781650092566125297806) (lf 2007267) (lf 138547525812276))) (node (node (node (lf 1368199) (lf 136347495333932) (lf 1368199) (lf 1368199)) (node (lf 3825639461) (lf 6789194535126662774806) (lf 3825639461) (lf 3825639461)) (lf 122610245066907) (lf 141304358756543)) (node (node (lf 10805715087) (lf 126457662455886) (lf 10805715087) (lf 10805715087)) (node (lf 140200551768223) (lf 8560145022098342395936) (lf 140200551768223) (lf 140200551768223)) (lf 1892455) (lf 3178809)) (node (node (lf 34636696838159) (lf 1044959918857977888) (lf 34636696838159) (lf 34636696838159)) (node (lf 13758980291) (lf 8560145035292481929272) (lf 13758980291) (lf 13758980291)) (lf 16175177933) (lf 3391869)) (node (node (lf 3825606697) (lf 8117243010447808053262) (lf 3825606697) (lf 3825606697)) (lf 8855378520966094717072) (lf 16712114405) (lf 981897977524863054))) (node (node (node (lf 1138699) (lf 1144046255204073516) (lf 1138699) (lf 1138699)) (node (lf 1107989974287270054) (lf 8117459187627968741398) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 16980353229) (lf 3162371)) (node (node (lf 14429708439) (lf 131956831289446) (lf 14429708439) (lf 14429708439)) (node (lf 13624729795) (lf 1153043561135718432) (lf 13624729795) (lf 13624729795)) (lf 66528037642343) (lf 3490125)) (node (node (lf 122606218076303) (lf 140754334122032) (lf 122606218076303) (lf 122606218076303)) (node (lf 130306155323589) (lf 1153049060707205182) (lf 130306155323589) (lf 130306155323589)) (lf 17114734831) (lf 981871589245796382)) (node (node (lf 3959791659) (lf 8560009904213916385294) (lf 3959791659) (lf 3959791659)) (lf 14832836805) (lf 17114783975) (lf 16912539772))) (node (node (node (lf 9887652990688889487364) (lf 13690830900) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1126004372998078634) (lf 7674638252865355120666) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 122610245099727) (lf 3326221)) (node (node (lf 12550627467) (lf 1022435872064864268) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 1153022670817132582) (lf 127008023109831) (lf 127008023109831)) (lf 8855486620552901755048) (lf 3490139)) (node (node (lf 2617548835) (lf 5903633720499123699724) (lf 2617548835) (lf 2617548835)) (node (lf 43435743043599) (lf 1153049062452035672) (lf 43435743043599) (lf 43435743043599)) (lf 132507191877809) (lf 136348502523948)) (node (node (lf 25841409253391) (lf 8560145012202737745934) (lf 25841409253391) (lf 25841409253391)) (lf 122610110881991) (lf 141303956283577) (lf 1134993975837818910)))) (node (node (node (node (lf 1597603) (lf 8486529181489698734110) (lf 1597603) (lf 1597603)) (node (lf 7583703085) (lf 6493974572352735019030) (lf 7583703085) (lf 7583703085)) (lf 16711885015) (lf 1153060609606910172)) (node (node (lf 1187857) (lf 113262180548666) (lf 1187857) (lf 1187857)) (node (lf 34638576082975) (lf 8191147090228696973344) (lf 34638576082975) (lf 34638576082975)) (lf 1859747) (lf 3277089)) (node (node (lf 52229017165851) (lf 1022413882503069718) (lf 52229017165851) (lf 52229017165851)) (node (lf 15638012103) (lf 8560181059691454447664) (lf 15638012103) (lf 15638012103)) (lf 9224444023323630321834) (lf 3457393)) (node (node (lf 15503532199) (lf 7674674273965792755724) (lf 15503532199) (lf 15503532199)) (lf 44535523156041) (lf 2023635) (lf 12483354682))) (node (node (node (lf 598033) (lf 1135019264605519916) (lf 598033) (lf 598033)) (node (lf 12819308711) (lf 1153018271696814102) (lf 12819308711) (lf 12819308711)) (lf 9224371956933029609626) (lf 9445881521099734106302)) (node (node (lf 11879456909) (lf 125358687682646) (lf 11879456909) (lf 11879456909)) (node (lf 516129) (lf 8117450185926272122912) (lf 516129) (lf 516129)) (lf 108203214782563297027211302) (lf 3178821)) (node (node (lf 105014166282395) (lf 1022424878693253158) (lf 105014166282395) (lf 105014166282395)) (node (lf 14698537163) (lf 1153030368606601272) (lf 14698537163) (lf 14698537163)) (lf 1135039063399366860) (lf 3383707)) (node (node (lf 11879653543) (lf 6493947546356924235790) (lf 11879653543) (lf 11879653543)) (lf 1728595) (lf 2007269) (lf 14362402902))) (node (node (node (lf 1812062219) (lf 112161863598126) (lf 1812062219) (lf 1812062219)) (node (lf 1107989973884518550) (lf 1153035863883120662) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1826911) (lf 3514795)) (node (node (lf 5972893719) (lf 1022395190134030348) (lf 5972893719) (lf 5972893719)) (node (lf 11953832472922519257092) (lf 8560081973902582349860) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 66528037642281) (lf 3211601)) (node (node (lf 122608365592727) (lf 1022435875822960708) (lf 122608365592727) (lf 122608365592727)) (node (lf 121509793800333) (lf 8191291226307494019142) (lf 121509793800333) (lf 121509793800333)) (lf 16040911055) (lf 1080950781048127518)) (node (node (lf 12550758563) (lf 1153012773601722382) (lf 12550758563) (lf 12550758563)) (lf 2007257) (lf 2023655) (lf 1135032459483644004))) (node (node (node (lf 13758505101) (lf 1135020364117164084) (lf 13758505101) (lf 13758505101)) (node (lf 483381) (lf 1153025968546758682) (lf 483381) (lf 483381)) (lf 122610245034143) (lf 3260687)) (node (node (lf 120409073901723) (lf 1022399588314824718) (lf 120409073901723) (lf 120409073901723)) (node (lf 8486466157489772093574) (lf 1153040263003439142) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 909421) (lf 3318163)) (node (node (lf 12013838499) (lf 6493974566855176880140) (lf 12013838499) (lf 12013838499)) (lf 100949364644899552838074382) (lf 132506789224625) (lf 11678048302)) (node (node (lf 105015240155307) (lf 8191246159524894654478) (lf 105015240155307) (lf 105015240155307)) (lf 135804250415255) (lf 9445854497302812360920) (lf 1080950779504132126)))) (node (node (node (node (lf 565253) (lf 95661001654316) (lf 565253) (lf 565253)) (node (lf 131953275027600) (lf 7674566193072293806102) (lf 131953275027600) (lf 131953275027600)) (lf 52233044189211) (lf 14093884496544902529086)) (node (node (lf 5435957263) (lf 126456320278586) (lf 5435957263) (lf 5435957263)) (node (lf 12819325087) (lf 7231952427191074488352) (lf 12819325087) (lf 12819325087)) (lf 107598678076773038304280612) (lf 3162407)) (node (node (lf 34636831121423) (lf 1022408385615937568) (lf 34636831121423) (lf 34636831121423)) (node (lf 14564335817) (lf 8560226095687728234544) (lf 14564335817) (lf 14564335817)) (lf 7584194605) (lf 3252619)) (node (node (lf 1384489) (lf 1153029266142167052) (lf 1384489) (lf 1384489)) (lf 12396576851988690042896) (lf 1728691) (lf 1144016568994218042))) (node (node (node (lf 79791760605869320014184452) (lf 15301640236) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16577405079) (lf 8117396137233185439766) (lf 16577405079) (lf 16577405079)) (lf 68725718605901) (lf 141304359002361)) (node (node (lf 14027202705) (lf 9150611998930776129622) (lf 14027202705) (lf 14027202705)) (node (lf 466993) (lf 1153030366995988512) (lf 466993) (lf 466993)) (lf 135805189808295) (lf 3293509)) (node (node (lf 122606352326807) (lf 1022425978875985968) (lf 122606352326807) (lf 122606352326807)) (node (lf 1679437) (lf 1153029269497610302) (lf 1679437) (lf 1679437)) (lf 7584210991) (lf 3506559)) (node (node (lf 12416524453) (lf 1153006176531857422) (lf 12416524453) (lf 12416524453)) (lf 1728707) (lf 8121147479) (lf 14630838362))) (node (node (node (lf 11476770955) (lf 8855464071760653877294) (lf 11476770955) (lf 11476770955)) (node (lf 11511308765289616048152) (lf 1153049058022850582) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 69825364451407) (lf 3211529)) (node (node (lf 1269787) (lf 1022407284762116108) (lf 1269787) (lf 1269787)) (node (lf 15369609413) (lf 8560118002699601379364) (lf 15369609413) (lf 15369609413)) (lf 132506789404901) (lf 3424599)) (node (node (lf 8191210140627843104910) (lf 140752723673156) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8707854107422429315212) (lf 1153042464174211142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040714415) (lf 95666571690028)) (node (node (lf 3020251149) (lf 8560081961807954444302) (lf 3020251149) (lf 3020251149)) (lf 1098999269854691524) (lf 13872496543863466164312) (lf 1144040758250029158))) (node (node (node (lf 81604190059559036492267526) (lf 14630469684) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8389091381) (lf 1153043560733065242) (lf 8389091381) (lf 8389091381)) (lf 140202699579551) (lf 3211543)) (node (node (lf 10805797005) (lf 1022408384407977998) (lf 10805797005) (lf 10805797005)) (node (lf 5436416071) (lf 7969822198936891752496) (lf 5436416071) (lf 5436416071)) (lf 1941731) (lf 3424615)) (node (node (lf 88255274414891845003001860) (lf 8117288045344570212364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 114912858267791) (lf 9445818464107209818288) (lf 1116988374160179246)) (node (node (lf 131404458762415) (lf 1153040261392826382) (lf 131404458762415) (lf 131404458762415)) (lf 135804116066455) (lf 1024123) (lf 9297996769550045495326))))))
set_option maxRecDepth 524288 in
private def p18033 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1acc36646a38dee1a8a328c72b0ca11a7e39586f08d171cac35c46658e561a2a327c7290c9d197e394869e844f1ab411341d38d4a074a01fc665007d197632f803e8ca7197401f400d8ca60032328c6510019161e30085868c2317fc30846258c021892212c6030849109e30184268843180c21044238c06108a24fc48d093d01960158064981b125460f4be38c1230325ecc52f18352f4e3048bd28e5f182439743f1805a0fc25bec60716f9196e303865a974700c45d14bb98a8e2ee2073c60b01cd0676017819c85eb00c417a42f380620bca178c03105e10bde01882f6859f00c416746398c1218e231bc6090c6d18ee304863a8c6b182431a463d8c1218f25bac60916e910de3058436886b182c21a42758c1a09d221dc60b087510ce30584328873182c21c44ed8c1613b230ac6070c290b4e24a82d2812300ac048409580560252263c493098d034601680d0812700ac049408d80560232047c02b011d129e24884a68957124425544c589261312261c4930985130624984c084df183413742718c1a09c2139c60d04e512a624884a8895b124425646198c0e186230bc6070c2d184e3038612930f182c5ec44a58a561292433c60b17c51c26017870883c307940f089868c9f193c006484d940e044c5404827909a085410b8826909b219c107884c85a30bd424a82d10b4130a628881d903ae16841e1c3c30031309e288850f00d62eea4b1c963049d12d62a084b480cb01940474c25805600bc1024c238b5e139c2fb440984520a7c20445458a8a17043124c218b9616c420b85fa983f0c5418d82d284c309840264c1d808600440c24a6594ca288409189ca983715441d3857e9817124c605496185ca2582605c4e10b92302a60cc54d0af9305e1508c0c982b0ee422d84228da71c643694c1388b61872608c42b01f5300e1858c028d4f1cdc3534c03980600fa607c03f180601ca606c54f0c6d302e2a684c2981311fc5e944a5892216bc27384a48df71c6437d4c078a8212ca330c71f0cc200fa338c6710e521a440b341f983f2067238dc6e10cfb1ca433e458b8e621c6c2c54c0584fe0a043b04bf782ce2fdc3404c0392ca197a600c43f0f452ffe5ff88b108b222ea5ffc45b08be22aa5d0c8c7115a119445a4669974219a25fec02d005e095a38ec5ab0e4e1c742c546e38e3e1b8a5fdc7290ce12fe63718bf78e3e1a52171c5c10a82101c202845705c6189437f84b292cb1cac334496382ae094a49cc965127212c44b147c18f8201325fac7c70099198e01f86630dc91b66371871f0db11a7638f869c97e702cc0264bf18c0e114c5be4bef817a05aa5f6c6090b9e155431b4b838c0e16d45c14beb817605aa386c70d0c6d1b7e39386de89db0ef427647018e321c025f4c20f03e9140628084fd055a2dd25f3c04b04452eae2478baa97cb17042a0861c97c7143c2cd843897c30b942594bdf8996159a5eec1c304c52f6e1d3838c97b30cc41de844508712f5e296864a8d131ca43444bd58cc600fa5bcc60d0a2a075c0ec8b788e1b166413744fb8e1a13ea5e9c54f0c691cbe2e88634866718342cf822d066610ea32ac6550e5d2f461cc8568979f08a45d64bb18c060ca42928bb0979b075428b432f865e145a39ac2df06b11bae07583be8dd31cdc37446238c02188a32dc5b508a618522c3c5470c4513e62ff87350e72196c32a872d0dd6109421184f90b0e18425e5c1d901ea2f2614f8bbd8c1a2ef25d3c60d04522e9a1dfc60d04520a7c138421f877e006210dc21f008e086a204c5d9019e095a201c4090b2e100a19ac339066a006230fc6010b82150430f44b7891e12da5e3c4930aae0bbc2ea84c6978b0aac31b47098926125c0ce46ef8cb61c2427d46578cae1bba5e1c60d0c311ad6292843f08be18045e186110e5a196c37487350d692f0e22f832b0a8e18042c285870c3a0ec42104bc18e621baa199c33b00310cbe199832f00310ec61d886ea977f085c2b346ff8dfe1cea5dec22904e92eee24a849700312ee62e184650c392ede5bf8712976b0eec2034bb3865218045d8c7390caa1bac39a865b0e5a10fc308858708412ebe29d86010c3d2eb62ec80cf04a11bfe39386fe8e171c2c27d4bab85ca12da5d4c0b704412e9e14f826e8c3b180430e47038d861c0a5d2c6e90e6e1cb2355c7190d55198e388866297470b341794b9d836a2e725d0c72b0d25039e1e0843481cb039c00280e487e3176406842f98bae0be21f5c3eb07e216825cfcb9f151a06cc54c4b9f835e06c45534b9d82e6060a5cdc37907592aee5cd8ab9060a2b12559cab305fe0bf455a4ab395760c145594b9b861a0c2455a4b9986220c4c1ac4b97805e06e40264b9586260dec1d94b9395a2158c5634b91892618242e785a08d371cac34d46c38e521b0a387c32100991b3e36784fb0cae1c3a5c7c55f07250ec632a873887570eac02483b096ef2ddc21d4b8d892212925c5c5d90b411ad63008547065618742c484208cb3196435a446f8c160f04237833708652e2630583c108de0cdc21d4b8789220b7c2564b858c1a08a41374b8388a6184a5c0c4fb0e721c2e398870a8bc7169c12e85e296ff1cdc39a4b7d8b6a18625bdc4390b3e09ca5bcc43916ef0f1400c42f9892615640cd84c6859f0b3c17c4b758ba618f2276c447086513ae275804b09d9) (ReplayFast.packedGroup 6 0x27fc122819719322e3425543ff804e275c11e89eb0496091c4f88bed0ef90f3601389d7047a27ac4888913005227e412584bf05a212ec5ce83ff13fe1f541e68c9287ff009c4eb8911122600a44fc824b097e0b4412283c90b410b4601489f9004e275c12584bb140e16dc11e8b9d13d61cac4ea424b804e275c01489f9005a244c488824b048a08f44f582d107ea0ffc61089ff0b6e2e742fd89d50fca281a168c9eb004e275c01489f905a216c42db8b9d13aa17ec503872b8fca0f5c4ff45fb83763322168c02913f21cac4f5802713ae244c168804b062a0c5c2fd89ff171a1f5650389f313aa12ac3ea4cc9862e13c23f2c5b70b621f541ee89f28fab177424d87d48d7b1af4372477d804e275c01489f90976066c50385dd0fca0a4c3be43ff87f60ffc2d04cc787e2324a5c6c173030109be11681d704dd15d625681c1171912762d2849c8adf15d42b7851682c300b4015816081ef03dc39382748667167c19947278a2a075c0ec8726998b0ee42134cbd85422dd2390ccbd0e411c960df81888b0719dc34745818b0613f42c0442f891e1c92214c59f085210bc5bc827488772a4c55582b915410cce21d833d0665304e2e18c1298cf17345c3444f889e2df25c3c60d18cd1c8e2db8b868dcf148c12e817b0e4514e62658539177d12ce2ef86e709652efe28f8bbe9987137c2a6857a998307040c44cbf85be1292378c6f10e291c8e24f87230bc11276269849c8e471bc43914cbd96fe187265dc4b116e532e615680d08d4b048c645467b83e206322f6c5f50bda08f426143618d4a19ea1adc3610a060d6a0c7c4b1031d12860008070869f12841a782e0996f15c42b58516996b17d419184f1095a17d4650852b09e10e46352868687170e2c1c84cb38aaa18f2658c2d70d6619ba657c5d3055a18e25b7c0bf07691cc63988b6e995b0d4c1da4cab81720eca654c0090319329e1de844901da10d21aec4fd0a160d72368c5d30da132960848b249947012c02383b2994317d42794c9f84722c1a64ec5610435166602582208ab3175c2ac819b098509561a583550a2d093612a85990499326e0e383230bea13d264cc3c707a6168264bc01500f131f60568c7c992b08fc11a85a0992709142d04c91800a01c234cc65f0d31322e0288c8a991f2594339408380a2020a646cc770ce9322e0408c8b0ce51a3606080e3018e1a043464c8b92ca01c2644c05b015a023a643c59d0b2a094a642c33708ee10ea641c1bd030932060df818298ff04640698c79018219d434080c698fb016c03c48a390620a1c4514c7b8182031263cc057010131de34080c498eb175c2634c7382de0642638c5c10c3e1bfc388472b86221caa414c28704f60a144144c6f8c1a08a45c54093815e024a636c5570332131a4e2c123138931ae0d68bd498d309c45de85990a1a18da208c71b082131462dd86209857037c139473f854a3142399c22504e51846114829d185513de39f87330c46188427b85850c21319e11485a098cb155c2ea82ef0981318e0bd85ab093d1c5e2e9855d0e2d3186115819c98a70a8411485d318a618da62fcc2904e50e262ab838898bb171c31c4c5b80b6006262cc4f90c411cde2a5873698af07645de4c558992130a629c50d04dd31462ae81d50e19313e024816a989b195c39f8620989714842d486109893115430c4c4783ae076410f438985de0e22222c331088918d62e785550c6931160bb818098870b341784c418646106a61fc5550b9e0c5419184c0987b15542e784c7098206ec27a4c3b87760f7a55fcac7157e0dac4e84c398d8a1a2c16c4c378d760b7261ac2d70d6600fa373c6e70e4130ce2c58738982f14c460b4c3180c602322fdc5b1083217ea617c5a5099a1782616c5b10bed30ae0ea826e812b018c04a4c1f8366069425a46518ca219ca60dc5b71719305e2d98b8c8e6b14cc39a4c1580c6023a607c55d1813171c31a4445888a0ef4219463b8aba18ea603c5250c212dde2998b76976714d42da8bb2974b168c5cdc525087e2e6c5d2861097c3156c3974bc587de106a5d9c4550c252e6e1dc843f065210825bdc1c509dd2dde2db82df17192d6e0e284f28dbf171c368c55b0c690fa636886df07d12bde05880928e6f073427d438b8a160e2a398caf709622d6a395c2cd05e90b8e30082e28e53006c60747278c162dda392c5c517c11c36304870c8a37146c5d9471f8c1a2dea25ac48f0969151630085448e33182460b47178c122f12388c48f180d1c1e3048c0883f300bc0fc46fd8c02305237cc31f17351bde05b8222893b123424e44b3891e12ca0bec01d02f905fe00e817e85b3007c16c42d7803e0b5a16dc01f05b501be00d806e80e3006c0384073803601ca064c0250191031e01280c6819b009406640cb804a032a062c025018901fe011807e8107008c041408180460202042c0230109063e013818e8323009c0c8418d804e063216ec01f05b9064e013819285d300a417442eb80520baa173c02905cd188630086208de31cc437c46e78e6e1bf2006c71100191af638886bc8cdb1c4433646778e2219da36dc7110db51b2638886c8844f1c7c11346dd8e3e1c1a35dc71f0d751a8638f86a08d031c7c34046c78e3e1b1a27dc71909f51b3638c87168d831c9c39246b38d661b0235cc6b30dcd1ab635986dc8d4b)) (q (ReplayFast.packedGroup 6 0x572424c48119f11b3e42484cd109513062aa84c086931b3c1a44569842a14fc2b44d8f8ba210026c6c55d055e18f207ac59504520a7c5e480f51b172ff45dd4c298bb230a26c4c5570981361e2e484c09aff00bc01884c698ab04640b3466980a602843344995891e150c27d46cd878216822acc5591afe0be22b3c997068226522b2c3990ac907ce0dc820083171aac36681f30ace062c62a44c38aaa173c2614ac9996613aa3ffc55d05562dd23f7c7ff04f21fba4f2c11313c9290605b807894332a5c5308127142d279e4e58a2102622b224d5c9ab154a286409889c29357279c520812113552f4629e8bd08e4f04844d443338e4e0ccc1394c6389fa142c1ac4bad8b92130a378c229175a10240dc819c8a73146426585390de2318a58bc9df06e62c5a6c2c0eb177915d6256857503010a8e0ea82a304e9360e14a84630c4536065df86ef0e2535fe0e3831709e9127e29085a9093d345e19e8018878b0f1419d843285e30c5c1784bdf842a2f7a62fc60d18bd0b8e24782e2970318045c046bd860e1af25fcc0db17f11b9e17e8d168b5716ac3734c298c1a30a26b6c0991ad922ae09188aa9a9f03046a74bf781822fda6a5c09f1a951a9604f86a49a4302846904cb5838e32d26bdc5d11af5342e04f8d0a9a1f027c6874d078612341a009c0b10025322e04c8c8a831f069c0c74ca1838e3282617c5bd185d128e0e084a2869f0c841a7437d862e0df25adc32116b5344618e8d10893b146424e4cef829e33ba217c543085d330e2958cc298db175c63640838132020a60fc5c1183d12d62e084b48e23170438847078ba21c1a0fcc1b703f135f60e186f68e33174c38c424b8046092a668c0ad19a1104615684109967173c659444f8a6a113a621c31118852e8e1888ba29703123c5c0861e93cf046408e89e6970b0a845c24bd38b8e2f4a21bc16900990cc6198844b086d35ee2aa8cb307fa131a6bcc1c30099325e64b82e09aef16dc25547058d161c126bac31306f60bda251c31d094505f60d3849b02de05f22d7c5af094d35ce05983831ae3053c60a4d6f8abe0e32001c01f0d76198400182d69adb0d1c645470f987a13aa25cc11319d101a60e2870e80cf01a4033851686fb12e41be82f296b715dc5ad4d6b84560062030c06100f135a61c18d6781660eb235ec6bd05ad35962e88be297a7190c5e94d638aba0abc31b40ef81de2eea1a4c3270691358618982f2915734240608c8c8413012420d42018412143410041f58a7e07d225ec80508fe22aa214c531097903de2cf842901ed357e27e863c9a4f0c1416583691a4d35761fe80d09ab7011c0b54d59868a35560288d549aaf13ac391c5330e45355604c807088db107c2364d5382de06326a8c01f060a2f526a7c09b17ed19a633480709a9b0c540264d0b80ae342a352c3450d49352e0948d0a9a932f546a3c69702cd32c61a18cb11a79351624c82da9a8703241c882ea8947128c27846bd8d7a103a362c6c505b535060a1816a9a7f0d441d64d3d814a0d0c0384d3b80a601c269cc5d108f633e269bc41f10192fde069811117ee031a69ac1c7009934ce2248d31877a10e2697c0af02d502060288099010134b6087816a9a57139c694c52b0af9092612182490b41349e1f382e6846308ec11885a09a4325943458d209a4b0ef421a475d8eba0132691c3c907ae3252690c34705ae001c0384d1f801e013268ec14b19ed346e1a380709a330c7c05e83ac9a2f00a41658c349a2b047464c4d138aae130a030c05f00c2145a688c4a305c1343e1b68121010134360f8807e836b06d45c64d0b86d60202684c12318f1341e16584b105d134162da86149a070eec2054d01816a013267fc0bf044533f618f83b499f70bf416582e705ae1b1634586c499f3156c31e4be188f62f82176c01705da06725fcc16717f2103a67bc3f301a10646351819099eb007406b8025061e31aa679c0d3018204445fb80c487f30fe40684065870a0192678c38705e1313e627841a82ff06840b7817e99df0e1c60a4ced87660eb4297835e99d70c441c38c428e1f02fc387401383f60674009809099d3015c03f493b85820b0c49d4ce780c62eea63fc09b18fd339604d890a99c7158c4944ce18b2a16740a0813b04ad337e056805b011933760508cdb80a601ba66cc491092e320a66bc143041533561b1877c99a7028405488ec99a3016c0484b9d862a2e72664c0a100a63322667c04704c5333602582628e37031c38d840e999702645ea4cc980de19a633481669903071c13148cf8922125c64048cb9196232426988ce9197133426788ca995b126c4924c9981a6031a649c5950b36124c24a8407080a0dec1794c218b2a16742498497033a0aac1284b9d892612541f782f493e30c641704961863e106a3f2c31901720d441da47d5817232b23bec0b9075902260448bba8e57197c329466388ca20122fdc46b115517b62ca85070a1e166c249802d005600c43e5840b07261edc2f687b08bef01745dd45ed88ca25822d9c3210aee12fe05f83b2897b16cc30c40f181e20062208c55b09022dd21ffc2630bb61044064424b804a092c4d943cd8cc6103a168c4fd0a0a081a125c029004e27e44eb824b097612f425f82d1079a17dc2f685f8879b2444489802713ae00a44fc824b097e0b4425d83cd07fe) (ReplayFast.packedGroup 6 0x167400980d11232022412b89510e12257c2434951926a25445ce8953011224dc2c7801301a2321c4678493196a25742588919005601043aa8907023205ac49240898026034448c8935005e1c2404489518026034449ec9190372219e2cd858f07bd06e608181b88e13125c24a886701e206e6084891b124a379c63b4089973a00bc06885950a0e143c2438485127a06e411b87090c6e17cc4b08089071924f62ca859d0b1e0944610862f009606ec2fc841a802724d4009813f02ae249415b89508027246449e8013123524f649a85950b3a03a40a88d8a802724d4288859d01be004c0838143028a09cc4a882670f2e309a009c0df126a14442ce892504e633cc24980a9014e026c4aa893d120e35d401581590706254c03489510026257413389370962227a63bc0d30182042c47481e519ba31dc3354b6f8af22dba6f3c1110232246c66489069197124424988ca926b24d46f2c4ff0b1e1864422495b81a6059a49ac95b07a2255c08181090216246c49288e9022e036c49a4cc98056339a305c493092a182a49accc903cb079c0f289349bc706dc0fd870892bf18bc4af4de18152059a49ac93519b224f26efc1a50319377604d80a71201376e015802f041524ee22883ac91a7249c48f84b1125d23461a38728919b070c67f45bd8416086a2d5c14102d514e646985ab1b7614e22d5c93b0922124c36688d1108e233444685bd0b5524ee249893b0d9a13344684dcf91d20d144aa4ce383760672158c0b7184d081610282b0832b06540e44cad892612541fa82f4817702ec2044bf3899a1b32469c8d3050a22325e7c5950b3a124c24b825103f2321a48eccad12392e2e08380fd184d01d628784ff00e9219e24b849510cd213e0aa8cf68a73213c2488493108e233446885391119219e07888669277124446649239276248c15f8920912324bc6718920909f2244141884e881304f40b541d9881207625b2c31f17e512de5f286ff096d102607a83c38776373a151c3bb0b6a31ba0ecc409053e2f3c0dc85d904522ff406780eb199a333c1518275078610dc0ec809102b516466b58b8a8b1b16342c88dd296bb2d94500836b16b92da64fe837316b12d865b48b6106d628126ecc77300fa1d1a6ebc5d10782374a6e4c3371b9137562ad832d07252f4e0228bd30836361e2e883bb1ba52f6e2a8803100560cb45ed45cf8aaa173c6bf484d909a2b42378c5510a060de42bd44e189c2361a1e1c0cf08fa0a7c5e481d703b21bc41e18d9c97d307345f44dd3805a00c42054dd18bb208ac2d04dcf8b6231ba346c0d70d1935360188d4c9b9b2fc42828b84980f10fc6034dcb877a11242194dc98ab60e4a25ac61f0dfe12d2305c31305e918162e28604886b219c305843508720cdc19d833d091635ac2e985a09b8f16d45c04dc5816208826c0c51f1b0101d603a835e98db124c24884f0989b2fb40ce4bab8a6219320ebc22d03ae09d2444c50517e1210e14488888d9b210c14188888c0b150c5d545bf989a10922b2c60b0d99074624681d10e261592259c5bf05ca150c25945658a7a1592291c48d0a45074630281d08e6f14541ac472b9626126c56c4711899a1c42259c4cd096515962698564893f06ac24f45238a461cda32bc72b03250e26177838918da0cd227bc65709ed370e265881a8c4714ec31141f5842207d26e0c4cb085d36fe18a82f488670cdc23a843289db13b42818bf09b7b04241ef4dbb8c8a2e0a6dcc06701f536de05d82229b6b018c07d4db386d6295a52eca05023229722d3c25d0b4e17826d8c4810dbd2f4610b8bd09b5f03b44c34c8581da32122a7c2ad0a9d129e2db84a6970714b45c14b8f8b8e18f203fc05100fd2de62d6861296630af4598444d971e11345bc400d801a1a3c0704dad8a5a2fc26d5c45308512f363068bcc9a97015c6a544658b86119225bc5c1096d03d628880f499430c8c6504b8f889a03cc13985931b561c7a1ffc0d707fd15f602384f48a5f14bc2be472f89fa1cba260c5cf0981022e0458b8e86930c9c1a44dab8a0618625e8c51d17a136762ea8d9c9b53176c6d3c5b508a6228a170c2cd05c1335e0a28cd69b4b15441c6471b81ae1c6a6d1c50b06bd0ce663e8a4106720e3a6d0c3e10d19367e2238d249b3b0bbc20544658a8e11943124c498a9a131226fc54d09bd304e29a8c488ddf00b4015815a89bf14ac26f41d183a21bba1d8c3b11825366e29d8c129b13175c6c44d17878231ba103c515040d137e26f857c8ddf152c19386ee8c7318dc31c855b09090f161e28d17086518762a3846b0c3912de2a084b69b33116c4034d9789a623222a7c5d30a9d004e0db801290eb21d44374d9582ee168243ac887073221d25ebc5d10b412e0629686410c25153e31c854f0c7922d623a8cf88a9f153c32648b18a822e02456ca8f146204644ec48a38c2a2f5c30c446988d222d2445c8251082083c42d46fd9b2a228a331c45b189a1bf22fdc5fb08d2198a2fdc5fb100d11866cb846108d6118c4564461918e118445848459b32222c14188449b330a14143882c9b2f2054406845f10092f362a98bcc9b2b09ec13c88448b3301242cc4b7981e62de26c9c5d3055a2f8a198c0ed066112f625e880508f6201a25ec10f090212f2556c9ed149204645564d91855a2dd2412c217042a2092425c15b0c5e))) (q (q (ReplayFast.packedGroup 6 0xd1458741f98a9a13820b2c52d02c9079629d8bbe8387123438e412b8256048c51141b9939a049c4d3419194c6271450d407580a2026403a807e82cb19145bc40cf805e00b42cf859704ad0276017802b0a2a142c105408b8116118c23587ae81171d2c22f874e81130c44170408783f606dc6e2404f8036008c6654037825233a2019c3c907ae1682004c009010e041c01b8929013e00ca01bc0870012041c01b89310af223345e740378012021c0838921013a00ce48c88fa8013021c00982d50b36163c02780a3011600246de89208013022c0278099010e004c16a859b0b1e00246f18dbd11f500265e781650a72022c044860b009e02640438033006e00d404b8013019e06e4495891f11a6249c16583e505d6350c3658009032106e60b5895519c22442067c04f0132021c04b85950b3a245406788f6811316542cd8089080d022e0458165809e029405189430132242c6f180871252025c2ca859d019f16ac12b408b812e004c16a850f063e033c0458d1908a233b2045c0130116013c05180991202254c49f891706c60e0c4a383e719f60d1c1e889448117013c04c8097019e022c18f8031179e025c6bc4155805e0132045c31f12b22f3c0b581c3063e022c2bc81548117141c28785110766088466b808a82ab232c48840cf863e013c0518099010e025c47d8921019e0e0c1d985791261033e4a980870a72378c469892f124e245400982d50b2a166c2488493125a102c1f388bd19b22472044c3131925013e04488eb0062236404388dd0066004c16a859b092612542c7810901fa23c446d83df173a0c545dd88f305ea013c20f81271b41022646c8037006a025c00982d50a1e13fc04483e107ce0f9447988ef019e235c04f809d11da238c18f89610a7225642ed88f507a22384258835f19da0ed41b185611a0e1c0c26d408980260b2c46c808911da027c46b8cc911b603040aa88f306d2049c4a84155813e235c067c08711ba025c6a04089810e237400982cb11b200cc01b808911ae0274471853911ea03f446d80c10e12031c33f868b179e0964467849b05b5022604388dd00260b2c46c80971992236c0608d2d12a20d8c084801305aa143c2cd84ff0b1e0d7c68c83de810f00dc04b80130142026c492808919a6235c29c8de311ea23844a988eb059612c404388d91992236c0608111019e0bac1c88c98819f254c475801305aa143c1f383e511e623bc1c1831f07a233b2043c0a10112026c46b802b19ce24dc04480a1124a026c46b8de311c2334c29c88f512a623ac25880130922124c66c88df0936021c0a98165102d021e46d85950a0e14442ce84910926239c13a8115113e205c0aa80870c7a079442e4089811224644744089892e24942488c830136004c2ca84930b1e14e448c890f11fa126c4ab890901120ea448688ff005e07e448285f7037208f447c85fd120622dc08a85dd1166206417280cf117d17de482890d1212058c2ca859b092223dc20383e5023620242fb815a91ff026c48c83a912ae242400989250a72243c24b8491190623f424d88ff096222dc48889558af2233245bc90d121e165424884930b1e17f448185dd11a90ea604d891912ae242400989250a72243c24b8491190623f424d809709260c7c1d4895911fe12c43e9895487530c7c009809b1232255c48482cb124a14e448784970922320c47e849b006e025c016804d036e23fc25883a90d7e0b6a1d4c16f006a0642044c013013624644ab89090596249429c890f092e124464188fd093600dc04b8363116e00b4044831f009a0b6c0db86b711fe1b0c68340899232125c49284911906026c47e8957116e00b41b189090a72243c01b809701120ea447f86c5836e01321d4c0130596126c3628d06811324941d48d7d013624644928539121e16542c785fd011122de1b1809b1212004c4928539121e126c2ca859b092223dc4ae831f121a101c1f288b692bb026c4928539121e026c0098925006a025c4ac88ff1a0e12c436586a318e52566017895492a300cc01b895092af249404d8919012e0c4c4ab87d50af224424abc03100260b542cd858f12aa32b41ef49559af22f3a4a9c37f092612546b04539864214e24a8c951018d0b9e16582e692a31a0c36482e6924b377448c892488870a1c22148e585fe2f52058c0b11ae10f661c684848027004c1ec8de4919f237c46788e4927b0f942074937805a2eea49ac1110e35249605380a111c50f361f283cc92371da414387ce923300ac24a849718b523a60548ce4919733840b5471b81821c6a33cc6a30cf1219e0a28bea8e1302f4094812311ce102446c45398922124c1fec57716f50a66317848883cb0a6429c41b9805a17da03acc8f00dd004e49a801307c201d44ab81b907fa254c180870902060424085891b124a23a406d81e519ba19ac371840e8e1301d443341b9927a01d603a802f126e010c0228013126a2e744a984930f96105c2588c6d12b901d6009893507e624640dc8959082a2eec03a8709124a041c5c588e91ad207946e788348e132eec009893507e624641f08de70e12246c46588e9120f02845fb48cb802624d41f9891901a60f846f381b917761c2448d80c1018e1a0c33b8075082a2e744a9805b120e342c63f8cd512a91c2608080e911d207943f6408991961b32009c9350b2a) (ReplayFast.packedGroup 6 0x4ac40a48fd899e365a47dc12f191523e64e08a1702622a5a47bcb0715360aec58648f5842e1da2411c217042a208a479ca7b158e044452b485785860afc554480b8ac2202c42b48f189e6173c02648ef8be2193229bc53700c123b622988e491d70ad455548e9829e36d2473c0a701562b120f1c1e300e502466c6809091cb17cc32648e194be046450348df8232047c525475f842e08543af48dd863e236e05c83b491b319343258d5f17e122ce05e88b291af114c326481b90362232469c31507ea106a289c9a316a629f402982cb19611426317864686c30dac685836105cd081655282bf152d02ee09e824704860fc408380bb005a05ac07e80af184e00cc30685090a26182410241a391a6235c0d881a315d9235e4698ae7034e2c12469c1a5036606bc57448cf95de068c58345ab804625cc5228a4b148e01440d98d3d12ca16aa466cc570031232e1148c28918f28345318119137104564638129022a04944d348c78322044c08889ac8c170fb4305412b837204ac0888117136106e6463812b0371231e4da8a090262299a049c1410125230646088c713460d044cf48c786860d145a948c196a226841a38b66917f27841b58b18917b2d841b6836913f122ee31f85ad116f114c30a42eb83c20baa459c319076921ee169801890f300ac5b2417582ea060238dc30b0e35216e2c9859f07bd2166287850707190ba61b58d4b06c20ba2424c0b9063234fa095c113025520564db8a610232282a234c7f30ff609f43f640c38186299408881191375104e185841288bb11a440a88bb08ba231a41cc02d005e093240ec177030d206e43f845b10f111a640d84691019206e2318d989017216c1cc885890130e6441c47f583ce126c41f47ef9142138627088928fd729d453d856315011ebe28284fd1bb51d2e00f801d0036261239acbff17411c7e508811913791c7623c8ca68e130f042bf46ff8b522e6a0e7c29f039d1b9e6bf87da8d7b014c07046798132336a338c0d7060224f22ebc0db0d79127e0948074878734e442480d08643030409180e281df1bac2e185c101de2074142849e81df170407785c310161d542dd8321045216e42d68c5e81df170c2e0880b0eaa16ec19080ef0785127e3fa81d910f510060d9849e83e735e40f943898236032a1bfc0990ce201fa19ac31306fe359a190c81b03b223020ddc3bb03750bbe19083b4837731945e381bb03320bbc2eb85571afe0e24200833516ca0e4a0c6c4b90cf20632365c02b015a34d2322cae515c212c456945c581720eba2a1c42f0dfe2ee2171c3bb05c50fa6060812501c10dd62e282e50a86116419583b907d20dd20fdc64503f62c6c1a18b1083f70d1c0fd46459322263c1a0898c8c4b18245eb44658c0a1bfc232461f841233f230ec7171899163606a80c4805300a42c646178142256a259c5a5096517b624b8dd085cf0bf417345e38342354a25cc09b0971175623a8dc880ff026403f45cb88e2375a249c01f0dcd00061a180030cd601c4000800709250fe61fc8cc68b1b02a4472451b868614e20ebc7ef04f60a1c3f541cf8b6203d45e580eb18ce075c10f408b8116073c018802b0716121c19b838d0a1a0f045be87cf0a36151660287968a3703cc38f44fb8b5a2f0a24ec5ad0c3111be52d8a0302322b321acca5b0246280a14dc113135d073e1ac808b08de1f44015803107820e2c22b87510f7e1e8c24e87cd0aa20e340e7843f16fa1f3a0e7c58d0f960ca43a881cf0eee0a6c2a2873917820eec21285ed0f161b3406f8751008200ac016804302d6098c532825d13c9073e2c687cb0b82150424783290c02027414586250ed21cf429484fb039e0a743cb449d88de1efc015803107820e2c22b85610a7612742af8d6f013a0a2c2c687cb0b82189428d83bb0f9e17b432586168b1b17546bf449d88de1efc0178777093a2f1c3e5449d8536147429d83290c02123c2a2873d09f607343b44359811600c4015832d071a155c1e0835905aa35bc5ed87d10716115c3a887cd0eee1f2c14d85450e7a1bec0208043008a0eec39a85ed17ea1274366446b806200b42e5841717690f0627e85030719022e3e8808b0ea21ec4235848b078217b436685bb0c3a1cec360858d081a178c3c5458d878200c4016858c8bdb00c401684170b96101a2c6c5d9080d11ae3a8846b0c3e163432986448b1b11ac020800f00561c244fd84450f460d1403c896a811712243e8808b0ea21efc3d885ed0656194c32286cb0b0e1ce45e0858d0e1300c401681190e0729441b58a548b1b1efc3a8800f005600b44d88111137a109c07d83b707721edc2c68c6e8d9700ac016811f023626c2329c04102d51916018802b158627341b58abc8c3f00c40158b5c8c17090c2d045fd999e05aa2fbc0db02cd17761fc8c9489c7138c60c45af8222031a16dc2cb05fa0b6a2d5c305003e02a406c865c8b3704840b34597803602643294595849a3184128458f968227b41b58b448a930c7c5b74539814234ea15cc53915620ae45544539858a2cc228cc01d18d5144606b80c689c30e6444b44db809a35e40e285f880d302fc0348d790bf1125629584e70b5d124e00f8343060a30d222fc9df161607c45744297852e27ba1d4c11f025e285a175c99303ce2b620e8c51903a10b8628c82930a922f7c5db861e83f7)) (q (ReplayFast.packedGroup 6 0x24f412d893683a3243405580a312f9000600081c58ac20b740d1c5d311b102ce1048be708350006410801505ba18242b08629106e114c0598001064613d42758047038a31041dd8d9d07660f543ff88928167114c2da8bf1021a13fc1e4826b0b41000641b84530b6a18a400a86090ac20f241ea844f17e213fc2d080010a9233f404b80b3055a1ffc12081a303a2207c0f1846883a3207c28c40018c5220dc00a83d508a615840008d8d0436224a000c3c9106e16d44718bf10a06113c46884ed07aa114c3168821002a0b742b080fb00c61ffc1c7821b000207ec35982bf1355000600081d10e96158c40a48e3906e114c00a810c912720940fdc35b03f621bc13b88928e972e7c486874b1519234626182411721000655d8a991572260451288e700011fd600988e312921fd449941d183a2205c56245198a322a3241bc56105ba1932410c5b705ba15841ea8bab0959207e10b8215103e09dc4104819939e23445124817906e2064267881691bb0c545e248d1825e2aba1f5c4910b6e35dc1f58c40918f328462083ef098d20ae08d8a3c901b2004415880c9097337c2408cd0822b231c08a483789a6370a415c43f1025205648289c8901313844058211101220dc13f882a8e6f141439b45958ac213ac4a184d1154d0ce62e9859483a31384405880f0d9a20040e88804802b04042b082dd002a19343178339199a2f74131841b08fe11ec6518c89089e212c46382f3102a0adc584484b822a0bcc4758a928673158416e864d07b20ce42b082dd002a1934317884b118e113c46e85610c9a114c5f88503079210e4317844f00be234423d86b291a3106c242831507810ce62b082dd0c9a0ce41ecc44f18f90ce62b082dd002a1934317884b022a113c46e85610c9a114c5f88503079210e4317844f00be18ac19c8415062a0f6219cc5610c9a113c20d847b0671005616e8561002a3334468864c83231ffc2e98191012123462e986090b6a106c1dd8bf111b213fc1184871815200940698d511a8d205610b87ec802b005416e85610def113c326401598fa0052048c0ad00b6024464441918822337a00ac561002a0124025831f062a0e2c37b807900ba212c40a81910d6520560dc83388aab15546c8455d8242269200ac1010ac20b7400a841b0ba2236200ac55d0ac20b74326884b11b600543168bf10a0606441c786b385e6185e16082c315f915762b082dd0c9a212c00a81b90aba13f45f8455d8ac2236c3268bf10a060e3c19cc2f315260afc55042f38ac221d414187ec802b158400a805e858b1b14126405f8dee086c52081b70aba017c10540158ac20b74314862d016e33f437b8a41067207140db801509860bcc681841a83230b1440a4115832204544da812f141112860218d6a822f282c08b8a34881734e42e88cb308150b1616289aa88172e8c205449b885223ba0f1c9291206048451a41b1885219320d4c11d0c2d001e184849b125e078a001c0030942001a041c1b1035206bc3598ade80032e7c2b0800101aa165c55083d119fa0eac55180b306c6270c6b689ab025e18bc54e4001804a1584000800710e233f41d580b306c6020c1e889ca90e30f445604007803e198433583471a36001c61a408380a2006c33080830cd60844037451992ee2a4450b8a99152a008c4e0801b01aa0c2428c474b92ee2a4450b8abb11aa2a4a250c66b094106ce35981b2892f20740c384970b411ace0cf8b8d034506ce0d581b315ad165e5468563154d06b651e8b3b16662b744cb8b39004a034c0f38309035a028446841bd8c120f240de456785560932041c59717f6020a28cc66100a219ac68d42dd8c7e211201fc39506b635dc160803f148625c451d8a2910e228fa01fc74b01520e5401280d30a320c14000803f130626644cd86b30936159c16e451981a600940548b3513c62b6c1868519127d22a61a088a890e30d144a2425b81aa096c4384945893622a24a1c1ab03662a220deccd9037a36540c04023804a008a49ec39515762a8c4bc8aa7127a2a0c54f83450cd6126c61b49378e960e544858abb007e1984359866b126e251c4a28943000225d24a3c97f00022ada4a1c943128b25ec6ac89c690e30e541ad8a2112de289450a8a1d068a126c438494389360d0416e46c5805e1b1249fc69718a924f655189791ab2270a49bcacb139e35644c04129825229b40978a0a9263278453a8123146d04a60948123146124be61b866a925b2a6c4f08119146d24ae54d8111146d24a64d48903023618bc4ec49278ac21fbc47e8a8104ce2d3a26ac3431a7a000433584d5186d008e01189a6924b018c0a680fa924329cc1338b0a91fb23f4366407583e201d248fc0511a1d24761828cb08b57046408f85ab1471235606a800089af2bf41598b0889a3135c26a84d111a924661338b0c8a3729d44c9851b1625245e68f8078922b05bc6ef48c7822a231c08f811b1349244654d82c1160d243e59483e3146d22964528b6b06062d62452c30d05fe2d8a1cec12314650e6e1ce839b1149243648680a10152263a486c977014a2a4a47dc9c112ee285c47d8a8e9217242c48680a5013e259a486c97d01322722485c0a10152026c4b442bb95fa0aec584490994d227440918a26920b287c0988ac29207046408e89dc920327f408c8a5691ff00ac056804c902b) (ReplayFast.packedGroup 6 0x201c40284b30d99004e18a82f6800f17942c285e68003158400080070be633342fe841b0ba60ab423f88d8800f15840bc841711ae05e42e88415082e0eec0098065000215841eb83d5002a18bc31680071ba605ac32680bd015e10a42278bf11716140c1c782a30ac205ac02384f5015e02f45f580fd07ae008c15580e9026601dc01f80ba81d3090447e880b042a02c200ac179082e158400a849b034501de58f8077102d00562b0800100ca004c0bc8417002a05ac5f5864d008e02bc07441a383d62b2200ac0150981065668f80fa82f305e445d884482f300040098c4e80ef29bc1ce89da802b0fbc65940138002005423f8077002630fc2e784c3032e10da009c001002a11fc03b8479090218bc09c806502f2106445d81a30ac205a41d9840d049a20e41df81b5086e06540d58829104e004c5378267161106ae08483d5020e0d6c00441a38002019400a862f02f210640b482c482f3000400a847f0c5e050c03285610c9a106c059804b01d32fc41688338802b104400a40238792234200ac555000203a420c81a30bd222ec20b8065020e0bdc2b0816907663634087802302820a9c1e883d506b60052011c63d0a1a36142b0816907660f4431e835d1b1a10342b0824d04a220e40bc81b50b3e0f140048829104e008c56a822f15f9068e07485e91b1a3272074c56101d21932099c0bb04ee0a0c44f84cf106502ee59d82bf163d02c656b822f160901960328cf700ca02c420b80d081630004032816b04120fdc05d80b080cb000409f813d196604ec099802d0c12019420b84190bd22e3c67c850d0a16141c17b83c907aa041c01982d300d635aa074c50117e101962b08001027e04f40d14015801220945878b1b162a276c58e80e9131d000600080650be600541f98187999a106a074c3731ad9020e00c821f05a50196000801519ee000400a83f300ca057c2d880771a3a189c1ea862f036a020c0c08561037a1204651818718362ddc2828bc9001203a421d4065800200541f9806500ef17c462040658002005468e86270c560fcc1ea862f005a18246bb83d1109e03441e18065083218fc0e781ab124600cc122862f039201340d88077021906c61008561075606b6004882503662a4a0d5c3f301a20f0c4278d1d005a18240d5802d048a1b1415880328357258c2ce81ab009a02dc08641ab8ac2328c0d587370b7906ae02385610a6e0432074c2c1056e2cb2032c01500020fcc06886270c5e0f0c42783d10c560f546bb802d0c12158446e841b041219344b084c10096088c032824501d200ca032c9630b3a08ac03287370a6a0cba032c20100ca080447e880b104a117a0afc41b009606d40c08cb9010705dc2e9824e802b020c00080150c5215840af864c83232c5c593415f99720f5c304860b01d313fc5f84083802a000404183f70163158446c40838002005446983d107920f5c1ea802d0c12106c06889610ba61ffc5ba850d0a16141c5d382d30b4235ac074815f032215842cc889280cb209415d8a92807f00fc108883f09a620ba01fc85309a6215200ac001005a182420b84190bd20f5400a8cb3171e33e4285850705ee03441e483d100660b4c6b580e902be016c086400980120902011c877111e22041ba887c802b105c65c80008027227c44d889906ea2272004c27709c1000616e8001001206fc1314009800200240da824c80130f5400082dd0ac20f5c1e480078c52182424b86290c1212442d081770c9a14c42ba400185ba15840008009000e0c7c20d847b199e0eca003c0090ac223b4003801505ba0024000862b0c4e18242b083d506b6008c08688dd0ac2326c2608bdd0c56189c3178ccd199e239420d8b9717e211ec12b85051ae208a4101803f11fa004a01fc47b057a23f4270880b11be0a5a003c3d105ba0024000801507aa04341eb83c9000d008e6bb83eb0466231a003c35b17ba23743178561199a333c640826311ca106c5cb8c1709822244021847108f631bc00388e903e5002600082dd0ac2002437b82d48013000431586270c5e005416e86090ac20f5c1e483d507a2043446e8009035607ac011864d17e213fc28185050b420b4c01f802b029e018c00c822d02f207141018209186100fe2608083007e185a011c8dd0ac207ac011847b0162189c31786090ac219345f884ff0b4208a403282c10359019623d84c106b60af447e84e10b560a3c4f740238ac202ca004c0150002189c1eb83c907aa0f44086800905ba23741ad862f0ac22acc03281ab03d613042ca81d11b9611ec20d80450046018c474838504de21ea0d5c3d105ba15840d84065956a2b044be8aa1143e078c55081ab150900263048097121600242198d708013025c004890b0b4200ac0a7806319de23a4116806510f50b5630f847b07550af623f83e110020e6425e425b890a019469842418ac221d20f5c32311ba1c3a0e8c39b11fa2ae44c08a2511aa2a9a0e2c47f08e203ea000c0010389004e5a382bd163d001e2b083ab03a2004c5498ac1158a25f45428ab5068e001a009c8fd10162abc54c81eb1515000616e80150002004c3048bdd19021ffc1508d7703f6207c3fa41fb87ae0f2411840138c120b541e3831b07a6004c118840b0835020e2b084eb010506ce1608afc8107020c2688b05010606ca0f1c0d500070d1c00140238046)))) (q (q (q (ReplayFast.packedGroup 6 0x29720c5c09b0b3504ae06f812a82ef036c209416981a60e220afc0d30b5d04960d08c72824317d464041118a7e062a078c82b165902de4ec89a9024a26da059c8ad075226a408d89c08127047409089ae80eb01d45864091857223da034c47d0715019602b8320807f121c24583371a61008e2af82071add005627e85050405004e2cb8aa08013008c00086d10ac2002405980090026258400a401387ae00041e880130c2a008c0808d2500ca00fc06880090ac231040348168802b15840048001004618d40f58065002600fc64480d103620052034c31f0b8901960d5801387a200240e883d1000234142b0800100120194009831f075e333c11540138002008c31a800907a20194620803f01a20f54009820908360bec0348c150362073a034cd250222087a032c03f189e002601180010ac201a40048c0f0b8e0f5c05b400987a20004011803f00d22fac06886350026303c2b08599181205dc2838c5d0b8e18241ea83d7079206b42d084bf039e0194135800903e501a6011800100d200fc06886350026171c08380910ac2106465581cf020206d2034c3d102be0004011803f01a2024c60484fd0c12141c2e38c5d181e03c45bc83d507ae0f240d685a104d601a20afc10d012703f401180011812142c6078c5d0126143403584fd0c12171c2838635002615841ea83d7079210642d082d302be0a5c25084ee82bf0f241eb8023000230242838c5d0b8e18240af40b7883202da0fdc121023a26ca00ac5610002008c31a81eb081a2ddc00a41cf82f220120d5c03f016b02d40b54179917a2da45b040ab813e02ac4f04131944e2b3c09889d082ef07f431d8af6814b028c0528b2081e3053404a408d91f2240c3938a3480d315841d581ce80cb06e40958a13023a29fa02fc065143100fe0118001195d008e02f81010046017c08181d10c12000402f85c70536008c0818d1d07aa0f5c1e4841906b605e40d685a11ae603f431b826b02a200fc23a80fb001e07ec034824e807f008c1ea805f0206171c00081ad0c6e054430483d702f20f242d0826b06b603f46b98419053634742b084bf007e17d4127403f80be040c01183d50b8e00040d686370c120f5c0bc81fb0bf1008e2b0826f0c3e017c00083d7079200fc240847504122374011806311d21cfc046402388ea12042ad860900460f041c681ab0a2a03ec3868631043900fe137805f007e08246b8403f8ac209bc30f805f1a3a000401f84790836310461f80fd01e2124412b40f180be09bc01f847901fa106c61f8c4107ae0f542b0861f1a3a000407884ab04ad03c6137803f08360f2402f8431181a078c30485d307920f5c2d0817701e100fe2e9803e843b1824319828e807f0f542b0826f00be0004104803f083631042428c3f02a2358c31b84fd1836087441288fd16550a6e0818240852f13a462284ac851f16841358db884df000402f8103048221120bac1750a2d095e12b88fd11c20bcc5b5425b93d20464521425791fa2b42128ca3702362c320d8c1b111c224b42b181f28463026c050896c839f23040e7823103e5093e0eb8857125908c6404892c83e7240456341eb864613cc0e08d56836706cc595405f80be00045d9884483a325840e4c3d506b506ce57584b1163106b627e8da2830f0a0444f40e38cca038a02fc3d100bd057e11885f8827f0acc586405f827e057c068805f083630fc620820907aa158430f80010cb6061c23a8d3104b6140c60d81ad11e607ca0d6c2f311fa21320c3c0010ac202cc0b4c1c9022220320afc48100be04fc20d8c3f18820f5408685610c3e00040af82a7055e16640d6415f830e000463481691aee31f40af815a82d323f44938b6a827f017c20d8c3f007e0824000818702d604fc0a281ea80bf017c0d980d11a620cf423a800103a204346448a410ac20eac0da82f302d107460d9805f0b620ef40b58041086906ce00084190b6206cc0e8810d0ac2236c2e3824f039217d442b8b2483a306cc02f848506c60004697816b017a02d406883d51182280c1168c8b134506ce02f84190b62000432d81b3021a171c000856103a2093e38b80b683a303442b088db101a06d408886cb10ae030a0d9c00100be12141b185c703a2219c0d942338f461f3c21f87be8367000432d880d1a5e05ac05e80b501a20f5411987171182208c0d9405f883216c42e380010ac236c46b1805f028a0a9c086824f016f02dc5d4804309b5093e2b083ab000206b60048169958e0b0c590405f8b8e000431b85071b6231a42b083ab1ac618240b4810d1096056c691805f035905a620c85b10ac205a412784db00860882127c561075600245a482b5164109163198516848316b430a423393fa29ec0918a56845b0d6453e41fd83fa2bda115c857122104460d887eb022223cc061856314bd087e4068b670a262d7a0f9c81716d507ae38b833883c7011420d41d18c6e18e42858d30839f200c3f8827f0ff107265b38b250ac62dca0dac909036a26fc08c8a12837b1cac59541b5822604444d941b393c2264c51b86a514e9030e4958a7480ef01dc061829b14c906c65c98a9a8357018c01180668347288409789ca80bb017403c417989fe143c1af413384de233208bc245041503a6644811480ef030c5074065822e04740888a70807f012c20d4023973a216200ac811101e) (ReplayFast.packedGroup 6 0xbac66e407581422bac0288d0d0cea1a8433d400d808e012c5cb8aeb037e043c006813501fe04dc4f0899305d601d2006ca75025a06fc56c801d008e012c5cb8aeb02de009c021810f0212041c4c982eb00a6341437e82650d7a003434782c90cda04cc33c814113c104b60198a370182031a019c12d160e00cc121813e806704b4583894f027604f41f8810700660424123899316462c9457581af01ba009c00d813d08122fbc04b80af164227846018d5882772c3409682b3160d04b64a780fd14ea08e4586813b046a09c4133812d16520ebc0b585b1199d04b609687fa827704ec4f08239161a03f453a823d15d607c4084810713260efc24f83df05d5059e0f88aeb029708f4048411d8142026c08e41218206042c0d640a596420c2c06b8a7507c20f9458c810713260294029834500e2199c3378bfb0d5a04841cf83a516260d8c48e835b05920bc4595412199d6310c4f080ab06c6342208ec99318fa2782063c0fd14e902e620f80530d190016592899301b6015405081670d26031c5898005017228da063c3071a41001606d8055132602840b386950dc619c458c869117f60c44166800507c2310c67883630355001606d8055132602840b386950dc619c458c869312ca1a4433e8bf9018e1444187833f000a2cac15b811c80cf030c59180db00aa2ca40338a3707c6201c2018101132602840d48bf90d221a4c063830f060e19f44b2833f16562c4c68a82b7000a0476175806e80cf015459180c30ea2253c08080d113260f840508bf9061e0c2c183830116562c845898b19059a0fec1be834f00ce0f741ce40c382022c9459180db00aa264c05081670d221a4c5fd896501860484594811d13c201440408d551a360d8c1b9833f16260eac58c808909be2e8a090c99301862c8c06d8055164a02840b3869312ca1a4433e8bfb029635cc0a88a3713c22c3402880811a360d8c0b48b1307c20f946218b18823b1a543718147146e19c41f18b19018e0cfc19a40c39646036c02a8b250142059c349896516420c2c6ac8bf913c2053c0a3890e80e704144c9405586a2264c167810f02c602e4061892d063228dc08e8b291ae62c841828063011e0094128823f129a252c0818b25068a01cc0cf81a71656015437282630242176c0bb8b2280e7198439486f30885015633686db00e60e7c1d2807103be14f402a8d80834f069c11b8aea86a302e40b1810101850c6600d810113250c1618582ff060a2c8c58c8b13070e0fbc62140b982c602e2047c0970152023c1c18b20859f058c115423f929e036c06c80d316462c1c51b80d1047e08d41eb83ed059d02e61158239053501864a780b906a20c64030852b192d08461f18bf8823f1c0c4d84111839a0844088407780ee047c136819487d3099c1f443eb81be06d21efc72508521bf21d4c3bb0b6a0ea21e9c429107d0f26437828310690a9e15388891b090f1e5f681570c690f16474810c838307045f9886309a621920e0c8610382217a08bc249022d0e2606f873283ab07541c4435986022fe2122c35904890f0e1ac8cb682eb0d640ba425586b20952103c359040d080e1ac8202843f0d6410f41b186b206c2030c35900c10ec61ac83f8875f0d642ee43a986b21892019c35900650e8e1ac8d22873b0d642c842a386b20a8a1cdc3590ac90e4e1ac8bcc871f0d6468b406786b2019a1c4c3590add0e161ac8cc686c30d645c3435f86b231ba1aec3590a2d0b3e1ac85a08587034408a424986b2092212bc45b04ad0aee15d838a85730b3c16142af855e1602036c06d0571097e06a825e86b70c1426a425f834a097a1acc4ff17e2211219cc04500820eb2197c04500820ed2191c6cd0f8e13343e5432187060eaa0d7c1af119d0916306826d04890bee1a9877c85e70eec6818d4d08090bbe0548d5085d32c8458c89e116260d8453a42df880e02241ef42dd8976338a16ac40f0db20e8a0e0c4cf09a621720baccc1038214cc0ba42d38086098c41c41fd805600c40fe42578772095a168c01705e907ae24781ea832f17242728196858b168c2ef42c397320bda07bc53301ed09d62ab8bac81ef0b7c2db857481eb0a7c11480f504ea17345fe40cf853e03d410f80cf01ed0afe24a883e83ab075410c42ab85a2222a102c2ab0409065e0cb8d12857b140c285857a85771bc46d24099813222aa089c113191506be0d281af15d50ae6118809913a109d62d88c670452311c13a42b7859a344215ac0cf04c10ac6029805712d90abe1d385511a5227c2155c2c305822c0a12ac00f0022076c12a40bf817e15dc177429b85860adc58641a38af2192208fc11f03462ab214bcb6d14b60f945af428f93a628ac08c8a8684fb01242be41d18a4e0742137c5bb0e421782135c5a50bc1095e29d83b1084d093e41882771059087e2d68c66843b0a0c13c886a8413160c032420781720182101c56d0ae6145a0ffca5314be12c4516411f823e046c08c89ec823f292408f89ae83fb15441c941fb805600c41c541f796be32ec57c41eb8c0217046198be483a3148441f41cf9142221c13e884083731cbc30941b183ee07fc28b409393ce024c52c8119140104a617f82e8816f04a405b41ad9326241c53a412b825606e438f811d0ab906ae04089e0818f1a44349867d12ca3244063415f8182057a098c13103f6)) (q (ReplayFast.packedGroup 6 0x8c51b400b8016005c54d84b9004e055c5948035047a2c1a01acbfb0d22005c54d80d90315009e00580170295002e5758027002e2a6c25c86750d42178c56c86bb001a00e401d80db031a2c8c0b6800b07aa06146a28b12804f005c54d84b9021e19d43408023146e2fec348809b004e0a2c04880171536043c4a783a30bee2c8a013c10f002e2a6c25c86750d02008c51b8b0d02ae2ca400b8a9b09722fec348818a8047034c63d4017806628dc0138b290272050c0a28a7513c22c3402b801700ea19ca00bc10f006628dc0138b29028604e453a8145161a013400b8aeb00462c8c4f081f104020f8402b800d19d201fc04280970156264c1b18d4d16422c6418f83b312c20b946808c0b0ef1008e4f081f107c2035c1f28c7b16321a1434186a30cee33a401a80ab03262c842578d74802f00bc0068437002e07a40268033146e009c594813914ea03040a189e1021e008c59180d707ca2c641898b21015632346744023804e2ca40a28143002e1c5c02683e1027229d44f08057006628dc060810f063e0c545908b190046342c2418673083a038a00bc02f004e2ca40a28b0d0286278409c8a75001a013c5918017033a12bc029831f06360c5402e4017809e2c8c017804d07c200cc51b8027165204e453a80c102862784012800d021e005c0b6817315b200740cc8dbf163210dc02b831f06362c845898d0b0596194202ecb1916422c4c1658128809f009c594813914ea00cc51b80c1021e035c02786830189013e02683e1006628dc1f28b19009e2cac06b8027165204e453a80c1028a050c4f0800d021e19dc05e805d06262c840558cf515b205cc063405d81820514087805d018f1874062867f00cb1994241841d00c902f64f0836306f631e40558b2080bb005c0cc82f4809f0c5c16e84bb05a101360138b29027229d40878033146e01340278b2280a7003421b404d804e2ca409c8145161a050c4f0800d021e031c02980bd009a0554575820103e21dda029c10f004e2ca409c8143018e00340298031086d014e0138b29028604e408783d505d1009e0198a37001a014c59180fd14ea01744f0802b015e21e46a6804d16422c6418d83e71626349c36386f5004e329202ec053164600cc51b800d00ba0f9c58c8031062a10da02ec07b01fa014c591810f00ba031e18f831b062a0ba202ec00d086e03f40198a3714ea0304087803116320dcc02e86830199017633b86c90102342c1738993164201845894053818e00cc51b83e3021e013e06085110cfe259433281071326014c02780e10282278413c867880970f8c38d400d801a29d407e805c801b003412c804b146e00cc115404b801a012c19f825904560304087812d0cfe1632096c9650cca041c4c98d5513c20504027409986a60d5c59082ef16250176099800c8097003402581351535012e006810f006604b451b804b13c205042c6867f0cca0174027cb0d006628dc02983e8809700340198a3701aa04b40cf80470096043c08389930b1a026433f868306c6259402783ad1aaa0e5c590413582c604ce12c822a80eb19941f4405d820e264a013c10f08da2c6445f836902862ca2006c19f008e012c0878b07172e06fc0e38aeb15b22cac0b7800d153601d4099805d164204d458c813b067e009c1ab8b13037a0b2c16c86bf0d6e1a8c361818f1a0e07a41b18cd1117d009e0d98b2101522b6400e8aeb004e352406d8b2307aa0f5c0de8c6309561314464413b964202a40e38133037e2b6400e804700962e5c5758027033e042c5928d4901b62c8c1ea83d7162606f425588a8826b2c1c0068a9b00ba2c8405481c700ea04cc0df8ad9003a011c0258b9715d6009c0cf810f026a2f5434b8de0826b011c021804b01a6036c51b8b2304c2234a02ecb07038e01d4099800d153606fc56c801d008e012c5cb8aeb004e067c0308b13037a01743be8cab05f60cfc1aa85610a5e138c2a98cd113c2026c09a8d6105720b241f082d90bae1a2c591865d07ea034c51b413596562c640d982cb09b21c1416c405d960e06fc0e3807500c206f45898133001a2a6c595804700962e5c575810f06c601741da833f026a2c641658c391a0d04d658381c700ea01840df804b008e043c0068a9b00ba0ed41aa84a90faa2c940de8b9516520cc4461841f023b040453a405d86c606fc0e381bd162604cc56c801d008e012c5cb8aeb004e2cac0cf856117b2017408e8c7d14ea278463c86750d8e1b743308d0709ba034c06d8b190bb628dc4698b2280c321243f2855100c104ce595830d06120c0c5908b13163221243f282cd055d01d6583800d1536264c05081bf15b20074023804b172e2bac01381c71656067c087813b164601d418480ff87aa2c4a03ac10f033e2c1c023804b172e2bac01381bf15b200740068a9b1326028403a8d491536034c11c8a3680eb003454d8993014206fc56c801d008e012c5cb8aeb02de009c0e38b2b033e043c586807513c204d451b814714ea04ec59183d5162603fc335869d026504ee06d830f1a9104d6087819f008e012c5cb81c7037e2b64575816f001a2a6c4c98b0d00ea27840508b2b01a604d45918cf50d06032c63d813787c629d40a78b28826b034c4c980a1038e2cac023804b172e2bac0df819f15b2007401383d516260c2432e869b02670bac0be40ff9326) (ReplayFast.packedGroup 6 0x45c5f58c89078900a6275803311fa00a2019c21b075602ec44589210fdd00a6366821b07561b3c0e0820f09ae09e43f740278b6a2e0430a863f07de0fcc23d801d05320a8c1dd86070bda000416985b50c32141428183d5010600a401387fd04ee1fda014cd2f020e01aa013c0e90219009620b88a280470eec16f401d8776111c21c833b0c0e0cf42da8b89130e367c238839d0672022a00bc0170fd9006e1948256802f0a0c3f9400b821e194a001c01d13a2041c00e89d1006227e401789d7005a26cc0088043049625b400d80fd021226fc50182b10182000c4f982fd05960d1c16b86b70c9e05bc00b4003805a26cc00e89d101fa26fc060800313d600c44fc804300160f544ff83e507fd00760088043003a005a00fc0430022060200ec01f13e6007401889f9005a26cc080800b07aa26fc4ff83e51269007600f89f3005e275c0d0801d005a26cc069803113f2092c118800b07aa0f344ff401f805e275c0d0801d005a26cc069803113f2092c17e801f12da08c40f387290cba0d1c4b28a0319ba040c4df401f805e275c0d08163005a26cc08081b5003e21c44fe401f8202196c01789d7034201040218045122e058c01681b5006227e44d980d312260cfc24980a7000a0104021834b06aa088c10c81d503621bbc0eb400b85fa0c044f983d513fd000e00f800b005e00b44eb81a51366035412c803113f201040218787049a17641dd840705e60f541e889f314060bf4011896d0006028c03688670009008e08382c113a1007e0088043045e005e0c089d4801b010402283b50115002e005802d136600c44fc83e513fe0f840f185db0b9a00341ea89f2801700b44d9803113f20f944ff83e112c2176c005400d93fa00b40178259049a26cc01889f907ce28144eb81a501aa007c006825f0d6200a44e881450ca500360168259005e094c11482770f2d002e01689b3006227e41f289ff04b200bc2e6825304521e5c2c985f907ce28144eb8041001e0044489800b0df233f405f83c30ad634ac60e89d5001a197c48a81e903b50036357827704bd002e01889f9005a26cc1f289ff005e275c008833f001627ac06a81a507aa27cc17e82cb09260b5c35f86a301ee00bc4eb8045183a275448a8125042612bc1fe800480170f841f289ff0bea2582002c0170016001454d8033001a34bc4984017800a03f454d400d800a2a6c0058017000a2a6c07e8a7502122c940068b23006628dc1ca804b0e360294594400d801a2c940028109153500360028a9b0016003400bcbef164100361ca800b000a2a6c0068801068a02d44c9400d887a001454d800b016a0722002c0050016015468288130fe60a243f64005800a0f445914005859e001453a80170535001600681030202001200bc00d002e08e46798a36802f02844c9800b0136278402d808e801b002c00683e116520f8c0688a36801b002c11f8055001a2c641808bf9081e02a4050809b0dc22c844c989e10d8601846448b1306c60b9a006c40d00aa002c403800d00aa002c4038121146e0fec005894f02060f6c1af824914ea24643fd400d965201540058b2500ce039c69b8a748017043c00b8a9b001627840138a37001a2c8c0128993014200d4590802314ea053c0618b2907c600e419a834d16260c1c5fc4039801a2c8c0138a37001627840118a75029e2ca41f18017153600944c980a1021e0d6458c40238016278401a8b21002e2a6c0128993004625940068b23004e28dc29c833f066a2c641f28906806b00940118965001a2c8c0138a370016278400b8a9b021e00d453a851b0e36012c1f083e5165233ac58c4035801a2c8c1858017153600944c980a1004e28dc00589e1021e053c1088b28804b009400589e1001a2c8c0138a3707c62ca40ac803a804b002c4f08c7d006a1a1c35c800d1646005c54d8027146e034c087802514ea1c6c590806116260c1c2074025806a1a1c35c8683001a2c8c00b8a9b004e28dc06980250186026401e840e806b009c51b80171536057c08e40238cfe003459180171536009c51b80d3001627840878023026e032a006c00b13c2003401a8879164100d600b8a9b0016278401a8b2902b20a6a01ac00b13c2005c54d803514ea053414d4035802e2a6c0138a3701a6043c01a89930cd20d0c07f4035804e28dc00589e1002e2a6c00680ad11fe353418d8b1916260f9c693839102bd009e00589e1002e054c01c400b802e2a6c0058a75007605445948149146e034c0c5869312ca009c04d80348077005c01cc29b153500d6081810107aa2c944c98b1300a2346a013c00b14ea005c54d80271652054414d4027802e2a6c59180db001629d4061818b0d222fec013891f00e5009e00b8a9b1646036c0c586950dc61a4c4b2869117f6002c53a80c3087a026c087894d12962c84082899300a201c4037837f010214a40e683630a960dcc1a48b19060e0c4c20783e107c60bdc51b80ed078e1cd2005c0171536002c0138a3701be01ec0ae803501a6026c08782ad004622ac33f836300c900d600b8027146e2a6c1f08d4e804f002c00b8a9b004e036464f40278016055c59480df002e2a6c0878027164a34940c5841f0d221a4c344869f01ca110413f887e804f253c1ed83cb0491002e00580df00f6005c586816702b5002e0878017153612e433a86810016))) (q (q (ReplayFast.packedGroup 6 0xbc0218045095e13c402e805500d22d641b38031005e004402181d1030620fc4ca81dd0c8901a61b584b115e9015602a8c7080bb1334388805586d62daa029c03d00d21f8a026c28b0b0e1d0432c873b0d82151c02687e300a600ac001828b006200bc0168043008a12bc278858103fe083413d82c70f36046414f8758809b00ac001828b006200bc01685bb009a168c13784c90b02312410682c7050e09ec3b58c2f03fe1e6408c829f0ea50136018802f0fae09ac61784c918921f72003c28b0b0e1cec360803d006e01343f1805d006200ac00180550fc6330c3ee852b051608ec035802d000e150c20682e30f75017612e878e809b00dc661804d007a00dc015800300ba01bc3bf807d0eb20a7c3cd82810edd01be3b7829d05021e6a034c03d10861dba02ec52b0516161c39d86c10e7a1c0401e80370056000c02080430b4601bc03481e900ba0864264800503da12d2037c54704de01ae264805c80d300dc60f828b0b8214ac66184990056000c016805d0992150c63882c5096a0dac06e8a570b4e01a457184a316a201ac35b82da80d719f432f8ca9019101a60bf86990bc501760208031005e010c2c08939057a06c410c4055967a0dac59b404f809e1eca01ec037006200ac01e803b82f200ea01ec61b00aa00c40fc828b006e01040158043008a00f415d8da509ce0c9428a8337170611ac02e80690e7219543e782331762312c3e0406997ca18842e187b880bb1eac3d387a10f4a229c5f285a90a420ee439c81eb11622f041128269198a30ac3c8403d806e00f402bcb830f9d00f630d806b00f500de01e845700ae183c03786490c8e00dc145807300d601d402e87d100f600c40158da500d20c943df807f09ee108203fc589077218845d888a680eb01ac5ed807a80d701ac2258daf011501ae01881f908ae11ac22483bd011632140a8806a80e700c40fc860f08ae10f403a808b08ee11cc0768daf00d734c4192828b0bfe1f443e587a30f6e1ec4247854117ca149417284650e7a1ce438586d306ee07bc1548776806f015c307806f0c8e192401e8073006e01d403587d080eb08cc02ac46b00a901ae020816b006207e42ff845708ee11cc6d787cb0f461edc3d8848f0a822f94292832705ca1cf439c870b096e1b4c0e5837700d607bc3bb4037807a015c037860f0c92191c039804102d604e401b807480f308a45fe4037807a015c037860f0c92191c039804102d6115c23b8473006e013c01881f900f21cb45bf8be517721ee203ccc4b050e01e201bc03d0082015c037807302d611cc23b841d0c1e1924323807f027200c40fc802f005600b43ef87bd0f6a0b942c78af1149e27d45aa8a7903e2027c104803680ff01040b58139089201d601881f908ae01d403dc46b090501e6008804303020afa03ac03100562f6c6d28515177a1f2c3e88be504f61e545d8879080e700c430786490c8e07e43e887cb0b8201cc00b86ef01d61512039c7d108ae00ac016810f022a0a5404580df087a10ac62c87be80e318bc32182d280df01bc01e80570c5e20e42f786270082011415a83610a8901be02c803c80db1b343d18ba50f7d01860c3876a80b7003c608405780ae1f3c030805a80d700bc0158553041501863208da880b7176c325803d0bb6016631782d280af015c3e787cd00b21b342d680610f62016c1cc87a308aa14d427d80678f2e019613c876880c300c401583c117e1016e3e887b118261e8c1938041001e010c3b4822300f2016a02ec46b090d016e28e86010a7a2f4410b87151282263c0ef870a80b318fc36640579b5a1f3a02ac45117b6022c6d7848280a700d43ed40518eae2f6c3a4404d850e1daa01ec02b00620e2c3d8804d007a173c018802b0f7e1f2c2e587b705ca1c7400b846713ee01f43ff8776807b0134018802d007a116402a87b6807b00f402685cf00621f3c3e58d870f6e0b940288b570f462e941cc80530d9901562e88d0280a3173c3e5802b006200b408f832b05ca27dc0288cc50dda1c0421784c900aa2ddc3e340558b9e1f2c21784991b820c8c029c6430f99014606f8123002e0ab40b0404d807a00c4015802d00760134301832b0f9e014422c83b9023e1f442a386b51772170c3d1873d0e721c045e08cc50182192432381f9197e1f2c3e3848f05ca181429085a90e16162c4fb827b050e0a140f7817100b2089c0e940518f6e00f42358646809b01343df404f850e1d9a026c4491a4a03b4045403d807a013432087d0809b00ac018838b0f62013431f87d0809b010402180450c96173c4788041006200ac02187cd0f961b3426782230ed2085c0c8404b8ec2085c3c6403d8f16114c13b861b01161bac3cb403b805600c41c587b0807312245e38486806b00c4017854d18e900ce015802d022a06d409586430a11009e1968026805300ac01881fb1baa0cba013cb7702ea1c8a012c78f04f61e1200ec453077616d430385d10372000461d8d8f080a09246598d39174500562298015003a16d4012401d803a005424485b51876009c30c852d089e0434459801d002a12242da8c3b004e043422784290112186428184fd1a5e0e32013c44f085202242da86190a5a0f643f283c0802b0a8c00e83bb0b6a181c2e8847b07522e0430c8615089e10a427e8505053218fc0138023075e0e146bd8029002a) (ReplayFast.packedGroup 6 0x3cc0758bef0912118407b82850ee21f5c3ad817b051d003611980f30f2d002e00180650c36001c020802f0056010c02283b30c9233fc002800b0402157c612826d00761e72005c75f0eda083c3bd4009801a03ac004800d01d603b406f800300161efc3cb87b70522003a005c00b001a05440038041008a11f41d98dbb05a50036006800b08ae037c001861b005e007c3a780390eaa2f9439c84f917821d6c21285b50652304c3a4401f81e61d1c13c8742801b0104087816b001a03cc033400d821e002c06f8041008601140ca801f0042010c020810f005a00ac02280770c1a000c30d800709120e041bc846f06ba080c00685350c91008608784570006186c01780390f7e1f2c2e08c590b7e1f3c19484550f45007e14a80028017037c001802b005a007c005809300420a5401680030062009420187b7001e1efa012c003004a118c3df4025805a00ac0988093000e000c30d84530346191c2f982048017002c00f4021800e0104022844b085a0eb40fe832e803f005c0758066801f170c33140038fa2008400180250c12001c0208031001e00ac0168043008a0ed41d98029067e0d8c2ea855b0c5e120407d801f02d604543a2822104aa1d5c3a38215051a29b447d898b02262762012c6410c860094038854e804b01043218641000e00c40158045004a17541d6805908890096020800f02d603ec01980168013009400482770f39007e017802b008633fc1004009850a0092001c007008201143e880031276007c2e78009000e2f8402180451706009c20d84f10f6e1f2c1918034804f0e9c018802b0baa2f8436f84570f6e1f3c3df87a30dfe1f1a00fc00700122f84001801f12c20f3c252401f800e00241d3852b006e173c0138b5b000a156c304801f040e07843b440378a56007c25340278b8e308a004c0370007173c30480070082010c022803d0006156c5f0804b076a2ecc3ee87e10f760024013804d0fad012e01e8056800700f40158003000e010402283b300961ecc6c9875b00fa1c5c3c0404b800e01040228dc7076500f60158003000e01040168043008a00f45f085cb0ba20ecc3d88be30e0e005c03e8777054a05ac025403d8b9e1f2c0158003000e0e5402080450f6e00f41d987b1009e10345e983750f7e11e400b807d00a1013e01887b70b9e1f2c01e87b105ca00bc5798041000e01141d6802b0006013c2d9800503da014638b8776809f173c3e580350b9e2ddc19185c7185900f63db85cf0f96182400380310056010c022855b0baa1efc01e8c0117b61f3401380090f8e013627784cb006900f6018802b0baa156c3db85cf0f9600bc007802d14b62d7c01e81f707ce258400485eb16e236c43e680170c6e0de42b8822d048a03ea025c195036900f6018802d052d00de0038041008a11441da4007806e001c3e680410086088c47a8004807701040218223000a0a140254035806200bc0168b630e620f940ff40218ba60a8403c4007806e001c010803b007a00c401580350f6a0a4c3ba809d0f5e0e4c1488792807b174c5f1403b800e00dc5a4803116860bfc0158003013e00b452680210ac200f401d8b3f07aa2d2c1f280d705a900f604f83a10daa1b5c5fd89651a12355453b8101133900ee1a08343169a042c4ce40359b4a02741e085510afe010402182188043001c01b8031005600b40018021006a04bc6d98a52806b00d4026802b000600c401081f1007a1d1438b803a807b364c026802b000600c401081f102f20d8c021848301da00f43c182910ee620e407a8262807b03b404e8d328077010402180450eba1d1404e87af07260a443a340359aca01340158003006200840f88777013a1ebc1c987d105221e5a010cb4906d62d0a003c037000e00c401584570075001e01b8035007a001c5c187b2800f001c01e804f006e00846c980530eb5013e01b8b830fd100f601a8007006e01040218045009e01443da803d0eb901460278035006e1ec413d805080a7010401ec16b0079014602882a5050e1d8a028c02b00061c646ec404f806e364c003829f04f61e7a026c02b000600c40178af306d62bd201ec02b00622afc001802d03e604641b58a52806b001c01b8031005607ec2a88bdb1b4a1c24192833700ae00d401e847b00da1eda01ecbdb008200ac0168043008a1f9c3d687c50b462e9421f8867180e1ef4396847d0dd21d741f58424806b00dc0038057005600c46d2833705762f6c27380350f5a1f143ec846b0b522e6c3de403597b600ac01880370576139c02b860f1b4a0cdc2a8870903f6158423d8db1046600d4028874d0e9e1bfc3a9403590ce183c01b802b005a00cc2378c5300b5001e01b803d000e2e0c3e7828b17b600ac0188da5066e154401a802b0062369419b8bdb051631442d182bb099216ec39d86c10bc201341438764809b2ec412e8788806b1f0c3d48bb117ca18842dc86e6800f00dc5c18006804300dc5c14007807a00dc01580030516010c022804f0b0e1cf439c8701000e013402980210fae00d4278805d0fb9008637d80370516010c0228055004200d427840218a8e18040158003006200bc4528c490f921f4c2468521080200845ac8af506de1c2c0f78779053a0182010c02b000600c40178021005a027c1b5836714a62bcc38580d503de195a02ac7010c0200dc01580030062)) (q (ReplayFast.packedGroup 5 0x2e00e82930a3e1cf408882830aae09e4434400783d200142b0861b0c961734149851f000e1cf408884fd08a61272003c265003e079426481e9000a158430d864b002e00741498baf0c46170c22b802104ea36240cb82ed03320a0c40d800b01f2001a00fc1e9000a158430d864b0b5a005c00e82e105261c4c5bf827905062ebc31185c308ae007c01181bb1036000c43540238b8616e429d889f045203bc6c188c5073622e200fc5c30b5a008400f88ae8043186c39a8895019e17ea00fc61b112e00460ec838f002100760e68293091a147c29d8601003a15a438a87130e162dfc353862306e207d200ec1cd0526123428f853b0c02007439e862306ca0db438586a917d100760e686ab0a460d9c0fa40158c3615840f48014802f0a0c44140158c920012009c5ad004100066d48001054e003e13b8283106100066d48dcd08a6371c0e785db08a6371c6d58017089e007400f8bf11a0a18bc007800101a2004c28284fd0436082c0db822304fa2f7401288fd1032097412d4013855602ca000c4531a0a189c5f8850509fa36ac0008dc70b6a181c1d483bb0052008c40e8089004e0ebc1d884c7022e23f4412821b0161003e00b801d003e114c682862f002a16d4031800f00420712007c5db003a114c682862f1b8e03440078bdd010e0932007c0d10bb6005c00e801f08a63414317801500c60404313802b002635c445a8611001d004e2ed801d002e113c00f84531a0a18bc6e383211b56333c13e825d002500ae6d584531b8e209404a8c31070e01240238ccf04fa30f40c488fd016100562298015021a0f64161401f88a6371c2da80171ab636dc07e88b702d600545f8862f015e034415580b6803b00ac07e85db08a6007401580d11b8e356c6db85fd00021ffc412810704ba007a015c01d08a6371c00b802d0ffe209410d802a805b174c3ff845317e213f400e80d10c7a13b46e38017104a086c0468cbd124900ae068805e8003114c0008d048053216c1d44025804a1ffa013c31d0e1d004e009802701e2158c597811b1485009e517811b15f5007e5358aff13122c0c580801f145d009617c819b0ab235742b3402187760d7a008c01108c1007e1f18127017100662d68c12800b158410b80048023115c0dd845c801f03ec086400d8c7e0902002c21b0009000e001844c8017000c19940098006232a003c0190007001c0058bef12360024001861b005600b400b812b08a6005401f400b8dd6019a004c78b00ca1e5c0058009087a001c0208045001a13ec0b285350769003600580030c36369a005c00b001201940068bdb0006186c0038011005600b4021818100ce) (q (ReplayFast.packedGroup 3 0x13ec00c83b91b360f4c28283c90e76006c1c481c28017001c14180048013001c13b800588a600342298165110e20b4446827910da36ac002861110a1001e3668001105a2fc46d38505170a09e4004886c8007002c001800710d9002e13c80071059002600086cc800f000c0074005802a005c170800505062212002c1e9000a158430d864b0b9a005c00f81e5099216b400e82930a3e001c63280210e7a1ce400581111782087c114801100120e3c14184fd076e09cc24e80df087a108c439402183d200142b0861b0c9616b41498623002209e444b400783d200142b0861b0c96173400b8293000e002c5d785c30439) (ReplayFast.packedGroup 1 0x211400580031076002c00286cd000220b2002c00b0026093a001c453000e05940018005117600240058847106220f442086010b86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18033 : (runProg 6 (evenMask 217) (s18033,get4 s18033 0) p18033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h48 h64 h74 h78 h86 h91 h96 h106 h112
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s18033 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4995 u48 48) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1176,Z7031,Z1176,Z1176⟩,Z2236,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z303,(R Z5395 u90 90),Z303,Z303⟩,⟨(R u30 Z1509 30),(R Z7397 u64 64),(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2447,Z3425⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z6054,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u4 Z1827 4),Z7639,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2739 117),Z3789⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),Z6791,(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,Z2011,Z2910,Z4248⟩⟩,⟨⟨⟨Z88,(R Z5059 u86 86),Z88,Z88⟩,⟨(R Z1233 u96 96),Z7198,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2316,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z345 4),(R (R Z5568 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1592 91),Z7438,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2598,Z3501⟩,⟨⟨Z714,Z6302,Z714,Z714⟩,⟨(R u68 Z1863 68),(R Z7677 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2758 53),Z3858⟩,⟨⟨(R u4 Z973 4),(R Z6873 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2053,(R u121 Z2945 121),Z4484⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5174 u48 48) u86 86) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u91 Z1378 91),Z7245,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R (R Z2371 u14 14) u42 42) u48 48),Z3292⟩,⟨⟨(R u1 Z398 1),Z5808,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z7475,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,Z2660,Z3641⟩,⟨⟨Z739,Z6469,Z739,Z739⟩,⟨Z1935,Z7778,Z1935,Z1935⟩,(R u53 Z2817 53),Z3886⟩,⟨⟨(R u68 Z1012 68),Z6934,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u121 Z2121 121),(R u57 Z3010 57),Z4628⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5300,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1429 91),Z7295,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2416,Z3353⟩,⟨⟨(R Z620 u14 14),Z5978,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1761 u66 66),(R Z7551 u64 64),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2697,Z3725⟩,⟨⟨Z757,Z6642,Z757,Z757⟩,⟨Z1976,(R Z7831 u64 64),Z1976,Z1976⟩,Z2859,(R (R Z4128 u86 86) u90 90)⟩,⟨⟨(R u30 Z1087 30),(R Z6981 u64 64),(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2189,(R Z3074 u64 64),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5023,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1180,Z7173,Z1180,Z1180⟩,Z2240,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z323,(R (R (R Z5400 u48 48) u90 90) u112 112),Z323,Z323⟩,⟨(R u30 Z1518 30),Z7409,(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R Z2451 u112 112),Z3441⟩,⟨⟨(R u78 (R u74 Z691 74) 78),Z6074,(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨(R u4 Z1834 4),Z7654,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2743 117),Z3801⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),Z6818,(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,Z2024,(R u57 Z2921 57),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5074 u86 86) u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z7204,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2322,Z3244⟩,⟨⟨(R u4 Z352 4),(R (R Z5687 u48 48) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1596 91),(R Z7443 u64 64),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2609,Z3538⟩,⟨⟨Z719,Z6326,Z719,Z719⟩,⟨(R u53 Z1879 53),(R Z7686 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2763 53),Z3866⟩,⟨⟨(R u4 Z982 4),Z6905,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2062,(R u57 Z2951 57),Z4504⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5179 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u91 Z1386 91),Z7261,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u106 (R u78 Z2381 78) 106),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R Z517 u27 27),(R (R Z5838 u48 48) u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1659,Z7483,Z1659,Z1659⟩,Z2666,Z3647⟩,⟨⟨Z743,Z6486,Z743,Z743⟩,⟨Z1945,(R Z7786 u64 64),Z1945,Z1945⟩,(R u53 Z2821 53),Z4076⟩,⟨⟨Z1018,Z6940,Z1018,Z1018⟩,(R u106 (R u74 Z2166 74) 106),(R u121 Z3027 121),(R (R Z4653 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5329 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u30 Z1452 30),(R Z7306 u64 64),(R u30 Z1452 30),(R u30 Z1452 30)⟩,Z2420,Z3373⟩,⟨⟨(R u78 Z627 78),Z5998,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1788,Z7576,Z1788,Z1788⟩,Z2707,Z3733⟩,⟨⟨(R u78 Z786 78),Z6725,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1982,(R Z7841 u64 64),Z1982,Z1982⟩,(R Z2883 u64 64),(R (R (R Z4164 u48 48) u86 86) u112 112)⟩,⟨⟨Z1129,Z6990,Z1129,Z1129⟩,Z2210,Z3084,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5037 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1186,Z7185,Z1186,Z1186⟩,(R Z2266 u42 42),(R Z3179 u64 64)⟩,⟨⟨Z330,(R Z5414 u90 90),Z330,Z330⟩,⟨(R u32 Z1557 32),Z7426,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3469⟩,⟨⟨Z706,(R Z6098 u64 64),Z706,Z706⟩,⟨(R u68 Z1848 68),Z7663,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2748 117),Z3823⟩,⟨⟨(R Z941 u27 27),Z6825,(R Z941 u27 27),(R Z941 u27 27)⟩,Z2028,(R u121 Z2933 121),Z4376⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5108 u48 48) u86 86) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z1368 91),Z7229,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2336,Z3256⟩,⟨⟨(R u68 Z366 68),(R (R Z5737 u48 48) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1603 u96 96),(R Z7460 u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2623,Z3585⟩,⟨⟨Z723,(R Z6346 u64 64),Z723,Z723⟩,⟨(R u117 Z1905 117),(R Z7704 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2784 117),Z3875⟩,⟨⟨(R u4 Z989 4),Z6914,(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2080 u112 112),(R u121 (R u106 Z2975 106) 121),(R (R Z4528 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5201 u48 48) u90 90) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u91 Z1390 91),Z7275,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u106 (R u78 Z2392 78) 106),Z3319⟩,⟨⟨(R (R Z541 u73 73) u76 76),(R (R Z5846 u48 48) u112 112),(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨(R u65 Z1700 65),(R Z7488 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2673,Z3683⟩,⟨⟨Z747,Z6570,Z747,Z747⟩,⟨Z1963,(R Z7807 u64 64),Z1963,Z1963⟩,(R u117 Z2835 117),(R (R Z4096 u48 48) u112 112)⟩,⟨⟨(R u53 Z1038 53),(R Z6945 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u106 (R u74 Z2175 74) 106),(R u121 Z3037 121),(R (R Z4672 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5357 u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1496 u94 94),Z7340,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2439,Z3382⟩,⟨⟨(R u78 Z634 78),Z6014,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1813,Z7614,Z1813,Z1813⟩,Z2716,Z3743⟩,⟨⟨(R u1 Z823 1),Z6753,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1992,(R Z7850 u64 64),Z1992,Z1992⟩,Z2897,(R Z4184 u86 86)⟩,⟨⟨Z1146,(R Z7008 u64 64),Z1146,Z1146⟩,Z2221,Z3095,(R Z4940 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z5044,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R (R Z1229 u86 86) u96 96),Z7191,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,(R u106 Z2282 106),(R Z3209 u94 94)⟩,⟨⟨(R u4 Z335 4),Z5540,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1568,Z7432,Z1568,Z1568⟩,Z2560,Z3488⟩,⟨⟨Z710,Z6202,Z710,Z710⟩,⟨(R u68 Z1857 68),(R Z7672 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2754 53),Z3830⟩,⟨⟨(R u91 Z958 91),Z6835,(R u91 Z958 91),(R u91 Z958 91)⟩,Z2033,(R u121 Z2938 121),Z4400⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5141 u48 48) u86 86) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u91 Z1373 91),Z7239,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2346,Z3260⟩,⟨⟨(R u68 Z373 68),(R (R Z5797 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1611 32),Z7466,(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2645,Z3633⟩,⟨⟨Z735,(R Z6448 u64 64),Z735,Z735⟩,⟨(R u117 Z1913 117),Z7719,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2807 53),Z3882⟩,⟨⟨(R u68 Z1004 68),Z6923,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u57 Z2095 57),Z2999,Z4604⟩⟩,⟨⟨⟨(R u1 Z187 1),(R (R Z5261 u48 48) u112 112),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1394,Z7287,Z1394,Z1394⟩,Z2412,Z3339⟩,⟨⟨(R u4 Z563 4),Z5962,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1735,(R Z7511 u64 64),Z1735,Z1735⟩,Z2689,Z3691⟩,⟨⟨Z751,Z6614,Z751,Z751⟩,⟨Z1971,(R Z7822 u64 64),Z1971,Z1971⟩,(R u117 Z2845 117),Z4112⟩,⟨⟨(R u117 Z1069 117),Z6973,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u106 (R u74 Z2180 74) 106),(R u121 (R u91 Z3041 91) 121),Z4692⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),(R (R (R Z5383 u48 48) u90 90) u112 112),(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z7379,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,Z2443,Z3388⟩,⟨⟨Z645,Z6038,Z645,Z645⟩,⟨Z1817,(R Z7629 u64 64),Z1817,Z1817⟩,(R u53 Z2724 53),Z3776⟩,⟨⟨(R u65 Z851 65),Z6782,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2005,Z2905,Z4236⟩,⟨⟨Z1160,(R Z7021 u64 64),Z1160,Z1160⟩,Z2228,Z3100,Z4967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5000,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1177,(R Z7033 u64 64),Z1177,Z1177⟩,Z2237,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z304,(R (R (R Z5397 u48 48) u90 90) u112 112),Z304,Z304⟩,⟨(R u32 (R u30 Z1511 30) 32),Z7400,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,(R Z2448 u112 112),Z3427⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z6058,(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u4 Z1828 4),Z7640,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2740 117),Z3793⟩,⟨⟨(R (R Z913 u66 66) u86 86),Z6795,(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,Z2012,Z2911,Z4252⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5061 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1234 u86 86) u96 96),Z7199,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,Z2318,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z346 4),(R (R Z5570 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1593,Z7440,Z1593,Z1593⟩,Z2602,Z3505⟩,⟨⟨Z716,Z6306,Z716,Z716⟩,⟨(R u68 Z1864 68),(R Z7681 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2760 53),Z3859⟩,⟨⟨(R u4 Z976 4),(R Z6880 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2055 u48 48),(R u57 Z2947 57),(R (R Z4488 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5175 u48 48) u86 86) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u91 Z1379 91),Z7246,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R (R Z2374 u14 14) u42 42) u48 48),Z3295⟩,⟨⟨Z493,(R (R Z5817 u48 48) u112 112),Z493,Z493⟩,⟨(R u32 (R u30 Z1620 30) 32),Z7476,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,Z2661,Z3642⟩,⟨⟨Z740,Z6470,Z740,Z740⟩,⟨Z1937,(R Z7781 u64 64),Z1937,Z1937⟩,(R u53 Z2818 53),(R Z4052 u86 86)⟩,⟨⟨(R u68 Z1013 68),Z6935,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u121 Z2123 121),(R u57 Z3011 57),Z4640⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5303,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z7298,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,Z2417,Z3355⟩,⟨⟨(R Z621 u14 14),Z5982,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1765,(R Z7556 u64 64),Z1765,Z1765⟩,Z2699,Z3727⟩,⟨⟨Z758,(R Z6652 u64 64),Z758,Z758⟩,⟨Z1977,(R Z7832 u64 64),Z1977,Z1977⟩,Z2878,(R Z4136 u86 86)⟩,⟨⟨Z1088,Z6984,Z1088,Z1088⟩,Z2196,(R Z3075 u64 64),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5024,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1181,Z7176,Z1181,Z1181⟩,Z2241,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z327,(R (R (R Z5401 u48 48) u90 90) u112 112),Z327,Z327⟩,⟨Z1553,Z7421,Z1553,Z1553⟩,(R Z2452 u112 112),Z3443⟩,⟨⟨(R u78 (R u74 Z696 74) 78),Z6078,(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨(R u4 Z1836 4),Z7658,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2744 117),Z3803⟩,⟨⟨Z917,Z6820,Z917,Z917⟩,Z2025,(R u57 Z2929 57),(R (R (R Z4288 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5076 u86 86) u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7212,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2325,Z3245⟩,⟨⟨(R u4 Z353 4),(R (R Z5718 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1597 91),Z7455,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2610,Z3540⟩,⟨⟨Z720,Z6330,Z720,Z720⟩,⟨(R u53 Z1885 53),(R Z7687 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2780 117),Z3868⟩,⟨⟨(R u4 Z984 4),Z6906,(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2077 u112 112),(R u57 Z2955 57),Z4508⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5183 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z1387 91),Z7263,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u78 Z2383 78),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R Z518 u27 27),(R (R Z5839 u48 48) u112 112),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u1 Z1663 1),Z7484,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2667,Z3649⟩,⟨⟨Z744,(R Z6489 u64 64),Z744,Z744⟩,⟨Z1954,(R Z7790 u64 64),Z1954,Z1954⟩,(R u53 Z2822 53),Z4080⟩,⟨⟨Z1023,Z6942,Z1023,Z1023⟩,(R u106 (R u74 Z2169 74) 106),(R u121 Z3028 121),(R (R Z4656 u48 48) u112 112)⟩⟩,⟨⟨⟨Z225,(R Z5331 u90 90),Z225,Z225⟩,⟨Z1485,Z7332,Z1485,Z1485⟩,Z2421,Z3375⟩,⟨⟨(R u78 Z628 78),Z6002,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1789,(R Z7577 u64 64),Z1789,Z1789⟩,Z2713,Z3735⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z6728,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1984,(R Z7842 u64 64),Z1984,Z1984⟩,Z2891,(R Z4172 u86 86)⟩,⟨⟨Z1134,(R Z6991 u64 64),Z1134,Z1134⟩,Z2216,Z3086,(R Z4907 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5040 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1190 32),(R Z7187 u64 64),(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R (R Z2268 u42 42) u48 48),Z3205⟩,⟨⟨Z332,(R (R Z5525 u48 48) u112 112),Z332,Z332⟩,⟨(R u32 Z1562 32),Z7428,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3470⟩,⟨⟨Z707,(R Z6100 u64 64),Z707,Z707⟩,⟨(R u68 Z1851 68),(R Z7666 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2750 117),Z3826⟩,⟨⟨(R Z942 u27 27),(R Z6828 u64 64),(R Z942 u27 27),(R Z942 u27 27)⟩,Z2029,(R u121 Z2934 121),Z4380⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5112 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u91 Z1369 91),Z7232,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2342,Z3257⟩,⟨⟨(R u68 Z367 68),Z5740,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z7461,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,Z2634,Z3613⟩,⟨⟨Z732,Z6354,Z732,Z732⟩,⟨(R u117 Z1907 117),Z7706,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2785 117),Z3878⟩,⟨⟨(R u4 Z990 4),(R Z6916 u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z2081 u112 112),(R u121 Z2977 121),Z4548⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5202 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z1391 91),(R Z7277 u64 64),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u106 (R u78 Z2393 78) 106),Z3323⟩,⟨⟨(R u4 Z551 4),(R (R Z5852 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1706,(R Z7500 u64 64),Z1706,Z1706⟩,Z2677,Z3684⟩,⟨⟨Z748,Z6602,Z748,Z748⟩,⟨Z1965,(R Z7814 u64 64),Z1965,Z1965⟩,(R u117 Z2836 117),Z4100⟩,⟨⟨Z1044,Z6956,Z1044,Z1044⟩,(R u106 Z2176 106),(R u121 (R u91 Z3038 91) 121),Z4676⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z5365 u90 90),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1498 u94 94),Z7341,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2440,Z3384⟩,⟨⟨(R u78 Z635 78),Z6018,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1814,(R Z7617 u64 64),Z1814,Z1814⟩,Z2717,Z3745⟩,⟨⟨(R u65 Z840 65),Z6755,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1995,(R Z7851 u64 64),Z1995,Z1995⟩,Z2899,Z4200⟩,⟨⟨Z1151,(R Z7015 u64 64),Z1151,Z1151⟩,Z2222,Z3097,(R (R (R Z4945 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5048,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1230 u86 86) u96 96),Z7193,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,(R (R Z2293 u76 76) u112 112),Z3211⟩,⟨⟨(R u4 Z339 4),Z5557,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1573,(R Z7433 u64 64),Z1573,Z1573⟩,Z2576,Z3489⟩,⟨⟨Z711,Z6262,Z711,Z711⟩,⟨(R u68 Z1859 68),Z7674,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2755 53),Z3835⟩,⟨⟨(R u91 Z961 91),Z6837,(R u91 Z961 91),(R u91 Z961 91)⟩,Z2040,(R u121 Z2942 121),Z4412⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5158 u48 48) u86 86) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u91 Z1374 91),Z7240,(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2347,Z3261⟩,⟨⟨(R u68 Z377 68),(R (R Z5801 u48 48) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1612 32),Z7468,(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2649,Z3635⟩,⟨⟨Z736,Z6450,Z736,Z736⟩,⟨(R u117 Z1914 117),Z7721,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2808 53),Z3883⟩,⟨⟨(R u68 Z1006 68),Z6928,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u121 (R u106 Z2112 106) 121),(R u57 Z3000 57),Z4616⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5294 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1406 32),(R Z7289 u64 64),(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2413,Z3341⟩,⟨⟨(R u4 Z564 4),Z5966,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1736 u42 42),Z7514,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2691,Z3692⟩,⟨⟨Z752,Z6618,Z752,Z752⟩,⟨Z1972,(R Z7826 u64 64),Z1972,Z1972⟩,(R u117 Z2846 117),Z4116⟩,⟨⟨(R Z1070 u86 86),Z6976,(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u106 (R u74 Z2181 74) 106),Z3052,Z4700⟩⟩,⟨⟨⟨Z281,(R Z5385 u90 90),Z281,Z281⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z7387 u64 64),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,Z2444,Z3390⟩,⟨⟨(R Z651 u73 73),Z6042,(R Z651 u73 73),(R Z651 u73 73)⟩,⟨Z1818,Z7634,Z1818,Z1818⟩,(R u53 Z2736 53),Z3780⟩,⟨⟨Z882,Z6785,Z882,Z882⟩,Z2008,Z2906,Z4240⟩,⟨⟨Z1161,Z7024,Z1161,Z1161⟩,Z2230,Z3101,(R (R Z4972 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5005 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1178,(R Z7035 u64 64),Z1178,Z1178⟩,Z2238,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z307,(R (R (R Z5398 u48 48) u90 90) u112 112),Z307,Z307⟩,⟨(R u32 (R u30 Z1513 30) 32),Z7405,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,(R Z2449 u112 112),Z3428⟩,⟨⟨(R u78 Z687 78),Z6066,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u4 Z1831 4),Z7641,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2741 117),Z3794⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z6798,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,Z2018,(R u57 Z2914 57),(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5066 u48 48) u86 86) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1235,Z7200,Z1235,Z1235⟩,Z2319,Z3237⟩,⟨⟨(R u4 Z347 4),(R (R Z5656 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1594,Z7441,Z1594,Z1594⟩,Z2607,Z3521⟩,⟨⟨Z717,Z6318,Z717,Z717⟩,⟨Z1871,(R Z7684 u64 64),Z1871,Z1871⟩,(R u53 Z2761 53),Z3860⟩,⟨⟨(R u4 Z978 4),Z6901,(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2056 u48 48),(R u57 Z2948 57),Z4492⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5176 u48 48) u86 86) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u91 Z1381 91),Z7257,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u106 Z2379 106),Z3301⟩,⟨⟨(R Z514 u27 27),(R (R Z5818 u48 48) u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u32 Z1623 32),Z7477,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2662,Z3644⟩,⟨⟨Z741,Z6478,Z741,Z741⟩,⟨Z1939,Z7783,Z1939,Z1939⟩,(R u53 Z2819 53),Z4056⟩,⟨⟨(R u68 Z1015 68),Z6937,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u121 Z2126 121),(R u57 Z3013 57),Z4648⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5304,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1447,Z7303,Z1447,Z1447⟩,Z2418,Z3359⟩,⟨⟨(R Z622 u14 14),Z5986,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1782,(R Z7566 u64 64),Z1782,Z1782⟩,Z2701,Z3729⟩,⟨⟨(R u32 Z766 32),(R Z6712 u64 64),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1979,Z7837,Z1979,Z1979⟩,(R Z2880 u64 64),(R Z4144 u86 86)⟩,⟨⟨(R u30 Z1090 30),Z6988,(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2198,(R Z3077 u64 64),Z4727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5029 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,Z7179,Z1182,Z1182⟩,Z2242,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z328,(R (R (R Z5402 u48 48) u90 90) u112 112),Z328,Z328⟩,⟨(R u32 Z1555 32),Z7423,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3445⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z6082,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u4 Z1837 4),(R Z7659 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2745 117),Z3806⟩,⟨⟨(R Z938 u27 27),Z6821,(R Z938 u27 27),(R Z938 u27 27)⟩,Z2026,(R u121 Z2930 121),(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R (R Z5081 u48 48) u86 86) u90 90) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1279 121),(R Z7226 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2330,Z3246⟩,⟨⟨(R u68 Z361 68),(R (R Z5725 u48 48) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1598 91),Z7457,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2611,Z3557⟩,⟨⟨Z721,Z6338,Z721,Z721⟩,⟨(R u117 Z1900 117),Z7699,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2781 117),Z3873⟩,⟨⟨(R u4 Z986 4),Z6908,(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2078 u112 112),(R u121 Z2973 121),Z4512⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R Z5188 u86 86),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R u91 Z1388 91),(R Z7264 u64 64),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u78 Z2384 78),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R Z519 u27 27),(R (R Z5842 u48 48) u112 112),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1689 65),(R Z7485 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2668,Z3651⟩,⟨⟨Z745,(R Z6491 u64 64),Z745,Z745⟩,⟨Z1961,(R Z7793 u64 64),Z1961,Z1961⟩,(R u117 Z2833 117),Z4088⟩,⟨⟨(R u53 Z1027 53),Z6943,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u106 (R u74 Z2171 74) 106),(R u121 (R u91 Z3029 91) 121),(R (R Z4660 u48 48) u112 112)⟩⟩,⟨⟨⟨Z228,(R (R (R Z5333 u48 48) u90 90) u112 112),Z228,Z228⟩,⟨Z1487,Z7334,Z1487,Z1487⟩,(R Z2423 u48 48),Z3376⟩,⟨⟨(R u78 Z629 78),Z6006,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1803,Z7586,Z1803,Z1803⟩,Z2714,Z3738⟩,⟨⟨Z811,(R Z6730 u64 64),Z811,Z811⟩,⟨Z1986,(R Z7845 u64 64),Z1986,Z1986⟩,Z2893,(R Z4176 u86 86)⟩,⟨⟨Z1135,Z7005,Z1135,Z1135⟩,Z2219,Z3088,(R (R (R Z4914 u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5041 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1191 32),Z7188,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u106 Z2270 106),(R Z3207 u94 94)⟩,⟨⟨Z333,Z5533,Z333,Z333⟩,⟨(R u32 Z1563 32),Z7430,(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3471⟩,⟨⟨Z708,Z6174,Z708,Z708⟩,⟨(R u68 Z1853 68),Z7667,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2751 117),Z3827⟩,⟨⟨(R u91 Z948 91),Z6831,(R u91 Z948 91),(R u91 Z948 91)⟩,Z2030,(R u121 Z2936 121),Z4392⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5131 u48 48) u86 86) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u91 Z1370 91),Z7235,(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2344,Z3258⟩,⟨⟨(R u68 Z371 68),(R (R Z5789 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z7462,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,Z2635,Z3619⟩,⟨⟨Z733,Z6370,Z733,Z733⟩,⟨(R u117 Z1909 117),Z7710,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2787 117),Z3880⟩,⟨⟨(R u68 Z999 68),Z6917,(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z2082 u112 112),(R u121 (R u106 Z2978 106) 121),Z4552⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z5205 u90 90),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u91 Z1392 91),Z7280,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u78 Z2394 78),Z3331⟩,⟨⟨(R u4 Z554 4),Z5854,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1712,Z7506,Z1712,Z1712⟩,Z2679,Z3689⟩,⟨⟨Z749,Z6606,Z749,Z749⟩,⟨Z1966,Z7819,Z1966,Z1966⟩,(R u117 Z2843 117),Z4104⟩,⟨⟨(R u117 Z1064 117),(R Z6958 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u106 (R u74 Z2177 74) 106),(R u121 Z3039 121),Z4683⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R (R Z5366 u48 48) u90 90) u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1499,(R Z7342 u64 64),Z1499,Z1499⟩,Z2441,Z3385⟩,⟨⟨Z639,Z6022,Z639,Z639⟩,⟨Z1815,(R Z7622 u64 64),Z1815,Z1815⟩,Z2718,Z3753⟩,⟨⟨(R u65 Z843 65),Z6779,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1998,Z2901,Z4212⟩,⟨⟨Z1153,Z7018,Z1153,Z1153⟩,Z2224,Z3098,(R Z4947 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5049,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1231 u86 86),Z7194,(R Z1231 u86 86),(R Z1231 u86 86)⟩,Z2295,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z340 4),Z5564,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1590 91),Z7435,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2581,Z3491⟩,⟨⟨Z712,Z6294,Z712,Z712⟩,⟨(R u68 Z1860 68),Z7675,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2756 53),Z3837⟩,⟨⟨Z966,(R Z6855 u64 64),Z966,Z966⟩,Z2046,(R u121 Z2943 121),Z4416⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5165 u48 48) u86 86) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u91 Z1375 91),Z7242,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2348,Z3263⟩,⟨⟨(R u68 Z378 68),Z5802,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1614 32),Z7471,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2658,Z3637⟩,⟨⟨Z737,Z6462,Z737,Z737⟩,⟨(R u117 Z1917 117),(R Z7722 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2809 53),Z3884⟩,⟨⟨(R u68 Z1008 68),Z6929,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u121 (R u106 Z2115 106) 121),(R u57 Z3001 57),Z4620⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5298,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1407 32),(R Z7291 u64 64),(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2414,Z3351⟩,⟨⟨(R u4 Z566 4),Z5970,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1738 u42 42),Z7516,(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2692,Z3696⟩,⟨⟨Z753,Z6622,Z753,Z753⟩,⟨Z1974,Z7827,Z1974,Z1974⟩,(R u117 Z2847 117),Z4120⟩,⟨⟨(R u30 Z1081 30),Z6979,(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R u106 (R u74 Z2182 74) 106),Z3072,Z4704⟩⟩,⟨⟨⟨Z301,(R Z5388 u90 90),Z301,Z301⟩,⟨(R u30 Z1505 30),(R Z7394 u64 64),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2445,Z3422⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z6046,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u4 Z1822 4),Z7637,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2737 117),Z3784⟩,⟨⟨Z887,Z6787,Z887,Z887⟩,Z2009,Z2907,Z4243⟩,⟨⟨Z1163,(R Z7026 u64 64),Z1163,Z1163⟩,Z2233,Z3102,Z4975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5022 u48 48) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1179,(R Z7036 u64 64),Z1179,Z1179⟩,Z2239,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z321,(R (R (R Z5399 u48 48) u90 90) u112 112),Z321,Z321⟩,⟨(R u32 (R u30 Z1515 30) 32),Z7408,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,(R Z2450 u112 112),Z3430⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z6070,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u4 Z1833 4),(R Z7642 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2742 117),Z3795⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),(R Z6805 u64 64),(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,Z2021,(R u57 Z2917 57),(R Z4280 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5071 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1256 u27 27),(R Z7201 u64 64),(R Z1256 u27 27),(R Z1256 u27 27)⟩,Z2321,Z3243⟩,⟨⟨(R u4 Z351 4),(R (R Z5673 u48 48) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1595,Z7442,Z1595,Z1595⟩,Z2608,Z3536⟩,⟨⟨Z718,Z6322,Z718,Z718⟩,⟨(R u53 Z1874 53),Z7685,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2762 53),Z3861⟩,⟨⟨(R u4 Z980 4),Z6902,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2059,(R u57 Z2950 57),Z4496⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5177 u48 48) u86 86) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u91 Z1384 91),Z7259,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u106 Z2380 106),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z515,(R (R Z5822 u48 48) u112 112),Z515,Z515⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z7478 u64 64),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,Z2665,Z3645⟩,⟨⟨Z742,Z6482,Z742,Z742⟩,⟨Z1942,Z7785,Z1942,Z1942⟩,(R u53 Z2820 53),Z4068⟩,⟨⟨(R u68 Z1016 68),Z6938,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u106 Z2164 106),(R u121 Z3026 121),(R (R Z4652 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5308,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u30 Z1450 30),Z7304,(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2419,Z3372⟩,⟨⟨(R Z623 u14 14),Z5994,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1787,Z7567,Z1787,Z1787⟩,Z2703,Z3732⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z6716,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1981,(R Z7839 u64 64),Z1981,Z1981⟩,(R Z2881 u64 64),(R Z4148 u86 86)⟩,⟨⟨(R u30 Z1093 30),Z6989,(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2207,(R Z3078 u64 64),Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5036 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1184 32),Z7184,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R (R Z2264 u42 42) u48 48),Z3158⟩,⟨⟨Z329,(R Z5410 u90 90),Z329,Z329⟩,⟨(R u32 Z1556 32),Z7425,(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3446⟩,⟨⟨Z705,Z6094,Z705,Z705⟩,⟨(R u4 Z1838 4),Z7661,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2747 117),Z3808⟩,⟨⟨Z940,Z6823,Z940,Z940⟩,Z2027,(R u121 Z2932 121),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5085 u86 86) u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u30 Z1299 30),Z7227,(R u30 Z1299 30),(R u30 Z1299 30)⟩,Z2334,Z3247⟩,⟨⟨(R u68 Z365 68),(R (R Z5733 u48 48) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1599,Z7459,Z1599,Z1599⟩,Z2613,Z3581⟩,⟨⟨Z722,Z6342,Z722,Z722⟩,⟨(R u117 Z1903 117),Z7703,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2782 117),Z3874⟩,⟨⟨(R u4 Z987 4),Z6913,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2079,(R u121 Z2974 121),Z4524⟩⟩,⟨⟨⟨Z175,(R Z5189 u86 86),Z175,Z175⟩,⟨(R u91 Z1389 91),Z7274,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u106 Z2391 106),Z3317⟩,⟨⟨(R u91 Z538 91),(R (R Z5843 u48 48) u112 112),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u65 Z1698 65),(R Z7487 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2671,Z3677⟩,⟨⟨Z746,(R Z6492 u64 64),Z746,Z746⟩,⟨Z1962,(R Z7796 u64 64),Z1962,Z1962⟩,(R u117 Z2834 117),Z4092⟩,⟨⟨(R u53 Z1032 53),Z6944,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u106 Z2173 106),(R u121 Z3036 121),(R (R Z4668 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R (R Z5356 u48 48) u90 90) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1495 u94 94),Z7337,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2438,Z3380⟩,⟨⟨(R u78 Z633 78),Z6010,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1808,(R Z7587 u64 64),Z1808,Z1808⟩,Z2715,Z3739⟩,⟨⟨(R u1 Z814 1),Z6749,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1990,(R Z7848 u64 64),Z1990,Z1990⟩,Z2895,(R Z4180 u86 86)⟩,⟨⟨Z1141,Z7007,Z1141,Z1141⟩,Z2220,Z3091,(R Z4919 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5042,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z1197 32),Z7190,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u106 Z2271 106),(R Z3208 u94 94)⟩,⟨⟨Z334,(R (R Z5535 u48 48) u112 112),Z334,Z334⟩,⟨Z1567,Z7431,Z1567,Z1567⟩,(R u121 (R u117 Z2551 117) 121),Z3472⟩,⟨⟨Z709,Z6186,Z709,Z709⟩,⟨(R u68 Z1854 68),Z7671,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2752 117),Z3829⟩,⟨⟨(R u91 Z952 91),Z6833,(R u91 Z952 91),(R u91 Z952 91)⟩,Z2031,(R u121 Z2937 121),(R (R Z4396 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5136 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u91 Z1372 91),(R Z7237 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2345,Z3259⟩,⟨⟨(R u68 Z372 68),(R (R Z5796 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z7464,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,Z2639,Z3632⟩,⟨⟨Z734,Z6418,Z734,Z734⟩,⟨(R u117 Z1911 117),(R Z7717 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R Z2805 u86 86),Z3881⟩,⟨⟨(R u68 Z1002 68),Z6920,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2083,(R u121 (R u106 Z2980 106) 121),(R (R Z4596 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5251 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z1393 91),(R Z7282 u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2401,Z3337⟩,⟨⟨(R u4 Z555 4),Z5954,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1734 u42 42),Z7510,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2684,Z3690⟩,⟨⟨Z750,Z6610,Z750,Z750⟩,⟨Z1968,Z7820,Z1968,Z1968⟩,(R u117 Z2844 117),Z4108⟩,⟨⟨(R u117 Z1067 117),(R Z6970 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u106 (R u74 Z2178 74) 106),(R u121 (R u91 Z3040 91) 121),Z4688⟩⟩,⟨⟨⟨(R u78 Z269 78),(R Z5371 u90 90),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z7369 u64 64),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,Z2442,Z3386⟩,⟨⟨Z641,Z6034,Z641,Z641⟩,⟨Z1816,(R Z7626 u64 64),Z1816,Z1816⟩,(R u53 Z2721 53),Z3756⟩,⟨⟨(R u65 Z845 65),Z6781,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2003,Z2904,(R (R Z4228 u48 48) u112 112)⟩,⟨⟨Z1157,Z7019,Z1157,Z1157⟩,Z2225,Z3099,(R Z4948 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5057 u86 86) u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1232 u86 86) u96 96),Z7196,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,Z2299,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z341 4),(R (R Z5567 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1591 91),Z7436,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2582,Z3498⟩,⟨⟨Z713,Z6298,Z713,Z713⟩,⟨(R u68 Z1862 68),Z7676,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2757 53),Z3854⟩,⟨⟨Z970,(R Z6862 u64 64),Z970,Z970⟩,(R Z2052 u48 48),(R u121 Z2944 121),Z4420⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5172 u48 48) u86 86) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u91 Z1377 91),Z7244,(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2356,Z3291⟩,⟨⟨(R u68 Z379 68),Z5804,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z7473 u64 64),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,Z2659,Z3639⟩,⟨⟨Z738,Z6466,Z738,Z738⟩,⟨Z1924,(R Z7775 u64 64),Z1924,Z1924⟩,(R u53 Z2810 53),Z3885⟩,⟨⟨(R u68 Z1010 68),(R Z6931 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u121 (R u106 Z2117 106) 121),(R u57 Z3002 57),(R (R Z4624 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5299,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1418 u27 27),(R Z7292 u64 64),(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2415,Z3352⟩,⟨⟨Z599,Z5974,Z599,Z599⟩,⟨(R u106 Z1755 106),Z7520,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2693,Z3719⟩,⟨⟨Z755,(R Z6626 u64 64),Z755,Z755⟩,⟨Z1975,(R Z7829 u64 64),Z1975,Z1975⟩,(R u117 Z2848 117),(R Z4124 u86 86)⟩,⟨⟨(R u30 Z1084 30),Z6980,(R u30 Z1084 30),(R u30 Z1084 30)⟩,(R u106 Z2183 106),(R Z3073 u64 64),Z4708⟩⟩,⟨⟨⟨Z302,(R (R (R Z5390 u48 48) u90 90) u112 112),Z302,Z302⟩,⟨(R u30 Z1507 30),(R Z7396 u64 64),(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2446,Z3424⟩,⟨⟨(R u78 Z680 78),Z6050,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u4 Z1825 4),Z7638,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2738 117),Z3787⟩,⟨⟨Z888,Z6789,Z888,Z888⟩,Z2010,Z2909,Z4244⟩,⟨⟨Z1164,(R Z7030 u64 64),Z1164,Z1164⟩,Z2235,(R u57 (R u53 Z3110 53) 57),Z4977⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18033 ok18033)
