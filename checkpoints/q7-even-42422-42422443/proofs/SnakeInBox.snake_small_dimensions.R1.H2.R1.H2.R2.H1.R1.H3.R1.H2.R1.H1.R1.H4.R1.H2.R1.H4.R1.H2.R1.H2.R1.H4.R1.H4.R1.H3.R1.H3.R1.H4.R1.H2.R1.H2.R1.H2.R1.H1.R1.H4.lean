import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33080 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260681) (lf 8560289140584953397286) (lf 90117)) (node (lf 52228882915343) (lf 1144027563976278094) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860077) (lf 9371927890719907987540) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766869) (lf 7231790286609372577804) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 1646725) (lf 3424567) (lf 1646725) (lf 1646725)) (node (lf 99517413531813) (lf 1026907583170478110) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 846754801915494414) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 7010483402019495477262) (lf 1859779) (lf 1859779))) (node (node (lf 1543675923) (lf 3506535) (lf 1543675923) (lf 1543675923)) (node (lf 130304007577741) (lf 9297996781644673400884) (lf 130304007577741) (lf 130304007577741)) (node (lf 1941725) (lf 1130531060154433562) (lf 1941725) (lf 1941725)) (node (lf 1958059) (lf 5903651740395191353366) (lf 1958059) (lf 1958059))) (node (node (lf 50029859659795) (lf 837768495663366196) (lf 50029859659795) (lf 50029859659795)) (node (lf 33538661720085) (lf 9371873833230728282170) (lf 33538661720085) (lf 33538661720085)) (node (lf 990910679573217476) (lf 1022420481854636088) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8389566517) (lf 8191345245313766752282) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1204359) (lf 3195157) (lf 8560289146082511536176) (lf 1204359)) (node (lf 122606352326799) (lf 1135024762768031830) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738356244511) (lf 8486529214475047567450) (lf 35738356244511) (lf 35738356244511)) (node (lf 6376054815) (lf 7969732107153134878732) (lf 6376054815) (lf 6376054815))) (node (node (lf 10403045515) (lf 3375425) (lf 10403045515) (lf 10403045515)) (node (lf 1384489) (lf 8412697169198452523038) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 1022418280415428628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65427989127207) (lf 8560081961807954444302) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10182836929063844724740) (lf 3473779) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16040583345) (lf 8855419039062914973748) (lf 16040583345) (lf 16040583345)) (node (lf 14966972559) (lf 1130522264463933472) (lf 14966972559) (lf 14966972559)) (node (lf 1974509) (lf 7969714098252183502870) (lf 1974509) (lf 1974509))) (node (node (lf 14698373275) (lf 113258757996598) (lf 14698373275) (lf 14698373275)) (node (lf 846777897163571348) (lf 9372080998813587701818) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 119311441748119) (lf 972880880249536572) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 6936768493214165762080) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1220741) (lf 3178785) (lf 8191345265104976052286) (lf 1220741)) (node (lf 8191210140627843072142) (lf 1144039658604183652) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356260921) (lf 1022395190134030348) (lf 35738356260921) (lf 35738356260921)) (node (lf 122610245099679) (lf 8560289126291302236172) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1187981) (lf 3457359) (lf 1187981) (lf 1187981)) (node (lf 12416524453) (lf 1135001672419295276) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 1022407285433204758) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 6493929535256949604372) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 84023517438318590189256710) (lf 3506559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416605713) (lf 117653516058678) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430150867) (lf 1022435873675477028) (lf 14430150867) (lf 14430150867)) (node (lf 17114718439) (lf 7231970436092025864214) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832607387) (lf 113254932676613) (lf 14832607387) (lf 14832607387)) (node (lf 94298575369917379513745432) (lf 1080983764853276736) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564384981) (lf 1022425980218163268) (lf 14564384981) (lf 14564384981)) (node (lf 139105000063164) (lf 8191210140623480274976) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 598021) (lf 3309863) (lf 598021) (lf 598021)) (node (lf 11476967587) (lf 810734798640676894) (lf 11476967587) (lf 11476967587)) (node (lf 35737953509409) (lf 1022438071088152588) (lf 35737953509409) (lf 35737953509409)) (node (lf 6376103969) (lf 7969669057857863204878) (lf 6376103969) (lf 6376103969))) (node (node (lf 2214731791) (lf 3440987) (lf 2214731791) (lf 2214731791)) (node (lf 1417261) (lf 9371900847131911159852) (lf 1417261) (lf 1417261)) (node (lf 6107521035) (lf 1022405086678351898) (lf 6107521035) (lf 6107521035)) (node (lf 893003) (lf 6936768486617095995412) (lf 893003) (lf 893003))) (node (node (lf 3825410069) (lf 1134993976576671774) (lf 3825410069) (lf 3825410069)) (node (lf 1080961228892078224) (lf 1135032458745249846) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 51133264076821) (lf 1044959919260631078) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085498367919587504) (lf 8560289131788860375062) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 990895282853150860) (lf 131948912050181) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 105016045559963) (lf 8855401038958056620110) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350171) (lf 1044959922616074328) (lf 122610379350171) (lf 122610379350171)) (node (lf 1024113) (lf 7969786163542802956324) (lf 1024113) (lf 1024113))))) (node (node (node (node (lf 155659) (lf 3195149) (lf 8191183127821809025072) (lf 155659)) (node (lf 52231030431767) (lf 981901276059746388) (lf 52231030431767) (lf 52231030431767)) (node (lf 68723570810925) (lf 9298239993616737894484) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353243) (lf 6789077436038792790028) (lf 16980353243) (lf 16980353243))) (node (node (lf 1384601) (lf 3227961) (lf 1384601) (lf 1384601)) (node (lf 8412526037914533249156) (lf 1144001175226941470) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940565910645915652) (lf 1022435872199081998) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 64328208785445) (lf 8117288046444081840142) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10403094675) (lf 3309929) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 1080962874132135988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970471896088716) (lf 1130500274231050272) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2056363) (lf 7231817313704694988822) (lf 2056363) (lf 2056363))) (node (node (lf 10404224882845061103626) (lf 98965106720820) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 93091568025196665124454420) (lf 9298113878533520130106) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 990910679573102740) (lf 1022438074040942648) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8523800679) (lf 6789140497428692369440) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335435) (lf 3326229) (lf 8191201146618365050936) (lf 1335435)) (node (lf 122606218076311) (lf 1035947767908483077) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823350956063) (lf 9298239996915272777818) (lf 69823350956063) (lf 69823350956063)) (node (lf 52232909938767) (lf 7969786150348663422988) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 13624369291) (lf 3195205) (lf 13624369291) (lf 13624369291)) (node (lf 7046766631) (lf 9298185920734395400222) (lf 7046766631) (lf 7046766631)) (node (lf 127008023060679) (lf 1022421578950361108) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 8191201123528620867598) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10182981059645284720644) (lf 3187075) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12819193999) (lf 9371972909123995729972) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092016033906830) (lf 1130525562998865952) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676909) (lf 6936714444521079078934) (lf 15906676909) (lf 15906676909))) (node (node (lf 120409073868947) (lf 138547525812278) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638441930791) (lf 1135020364117164096) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631447) (lf 999902478013808700) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007675) (lf 8191147090228696973344) (lf 1007675) (lf 1007675)))) (node (node (node (lf 122887) (lf 3359011) (lf 8191345269503022563398) (lf 122887)) (node (lf 35736342749201) (lf 1144040758115811430) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356228145) (lf 1022405085738827788) (lf 35738356228145) (lf 35738356228145)) (node (lf 140202699579599) (lf 6493920524759159963662) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 43432789811215) (lf 3424597) (lf 43432789811215) (lf 43432789811215)) (node (lf 15637881001) (lf 9297996777246626889772) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 846759199962005526) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404901) (lf 8191029990041315360788) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 118208171532435) (lf 138547525812229) (lf 118208171532435) (lf 118208171532435)) (node (lf 11215908654132547092496) (lf 138546787123254) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14698602707) (lf 1044959919126413348) (lf 14698602707) (lf 14698602707)) (node (lf 2089199) (lf 8191201127926667378710) (lf 2089199) (lf 2089199))) (node (node (lf 12684894349) (lf 116557292929088) (lf 12684894349) (lf 12684894349)) (node (lf 12416622761) (lf 1080989262411497536) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 1130525565414785092) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 8560172043696106668064) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335897) (lf 3457325) (lf 335897) (lf 335897)) (node (lf 12013887651) (lf 86865714003998) (lf 12013887651) (lf 12013887651)) (node (lf 96716463925156082222497824) (lf 1130531059214909452) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 761945) (lf 5903651735997144842254) (lf 761945) (lf 761945))) (node (node (lf 3288604689) (lf 3244381) (lf 3288604689) (lf 3288604689)) (node (lf 33538393350157) (lf 9298140892434703007788) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663115) (lf 1022413882771505178) (lf 1663115) (lf 1663115)) (node (lf 811083) (lf 8191147083631627206676) (lf 811083) (lf 811083))) (node (node (lf 5973155865) (lf 837764097616855084) (lf 5973155865) (lf 5973155865)) (node (lf 3557187619) (lf 1144046255204073526) (lf 3557187619) (lf 3557187619)) (node (lf 102762974726248130400632900) (lf 1022420481317765168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974899) (lf 7010483408616565243930) (lf 974899) (lf 974899))) (node (node (lf 34636831121435) (lf 138547525812288) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015911211163) (lf 9298140911126400680014) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675210) (lf 1044959923018727518) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 8117396144929766834212) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548883) (lf 3326221) (lf 8191201142220318539824) (lf 548883)) (node (lf 88521357615255) (lf 1135023663256404052) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685107373) (lf 8855419057754612645974) (lf 12685107373) (lf 12685107373)) (node (lf 2072797) (lf 6493947545257412608012) (lf 2072797) (lf 2072797))) (node (node (lf 1138699) (lf 3391803) (lf 1138699) (lf 1138699)) (node (lf 10846928731713944436742) (lf 9298086841542593069086) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14295834821) (lf 1044959917650018318) (lf 14295834821) (lf 14295834821)) (node (lf 107598678076771388835266596) (lf 8191093037137563779086) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12013723795) (lf 3506539) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488437388) (lf 9371873829932193398836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920480632667160590) (lf 1022420480244023328) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194661) (lf 8559982887014198624278) (lf 7584194661) (lf 7584194661))) (node (node (lf 10671579283) (lf 1035926877187244037) (lf 10671579283) (lf 10671579283)) (node (lf 103915996995749) (lf 9371927876426256826426) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 855787289937690684) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 7969732118148251156512) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597603) (lf 3277079) (lf 8191210156016643063868) (lf 1597603)) (node (lf 105014031999119) (lf 1135026961925505114) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216672799) (lf 9298240002412830916708) (lf 69823216672799) (lf 69823216672799)) (node (lf 52232909873183) (lf 7969840193544191967244) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 1206973497100812292) (lf 3342661) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3825606697) (lf 9298239963929923944478) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 1022435872601735188) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1044962122311188646) (lf 8117459183229922230286) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 14295441557) (lf 3416479) (lf 14295441557) (lf 14295441557)) (node (lf 855780697633505422) (lf 9372026952319524274228) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 16174932113) (lf 1022418281489170468) (lf 16174932113) (lf 16174932113)) (node (lf 7584211023) (lf 6789194535126662774806) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805797005) (lf 927843786880041018) (lf 10805797005) (lf 10805797005)) (node (lf 34638307581975) (lf 1080980466318344256) (lf 34638307581975) (lf 34638307581975)) (node (lf 999917878962176150) (lf 1044959920737026108) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2056379) (lf 8191183119025716002848) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1171591) (lf 3227941) (lf 8560289170271767347292) (lf 1171591)) (node (lf 10625612834976808763408) (lf 1144046255808168048) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4362592305) (lf 1022413881831981068) (lf 4362592305) (lf 4362592305)) (node (lf 1144036915530088654) (lf 5682272792713718054926) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 9961593097067841052678) (lf 3408215) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11611234467) (lf 1026915279751872556) (lf 11611234467) (lf 11611234467)) (node (lf 1646789) (lf 1022424877619511318) (lf 1646789) (lf 1646789)) (node (lf 15638257833) (lf 6493974571253223391252) (lf 15638257833) (lf 15638257833))) (node (node (lf 963857191877664902) (lf 86865713807365) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 91882494649641645356941328) (lf 1135023662652096566) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14698569875) (lf 1022420480646676518) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510992432) (lf 8191237156723686408214) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14832279693) (lf 119852807749637) (lf 14832279693) (lf 14832279693)) (node (lf 34638710399003) (lf 1135033558256894016) (lf 34638710399003) (lf 34638710399003)) (node (lf 52233044189211) (lf 1022438074980466758) (lf 52233044189211) (lf 52233044189211)) (node (lf 140204511707358) (lf 8560181050895361425440) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1106053) (lf 3260721) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 837756396404949022) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 1130488178395004942) (lf 14161584323) (lf 14161584323)) (node (lf 1585318752055656480) (lf 7231817309306648477710) (lf 1585318752055656480) (lf 1585318752055656480))) (node (node (lf 1187983) (lf 3375461) (lf 1187983) (lf 1187983)) (node (lf 103915728511147) (lf 9298194935630231552044) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504331) (lf 1022424877887946778) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 8117414150532183326740) (lf 1958125) (lf 1958125))) (node (node (lf 14563877015) (lf 954857687928700972) (lf 14563877015) (lf 14563877015)) (node (lf 12148170899) (lf 963872580610555962) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 1022425978875985968) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056419) (lf 8117288053041151606810) (lf 2056419) (lf 2056419))) (node (node (lf 52229017165847) (lf 139647037456448) (lf 52229017165847) (lf 52229017165847)) (node (lf 9224218816401005428890) (lf 9372081009808703979598) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956382669815962) (lf 6493893502061884063756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293443) (lf 7969885242734605287460) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3260687) (lf 8560172052492199690288) (lf 1204357)) (node (lf 88521357582479) (lf 1144030862511161428) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091053) (lf 9298185951520720978006) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 6789122472035066576908) (lf 8523604059) (lf 8523604059))) (node (node (lf 9597722763) (lf 3522875) (lf 9597722763) (lf 9597722763)) (node (lf 11342766243) (lf 9371900839435329765406) (lf 11342766243) (lf 11342766243)) (node (lf 47834058006599) (lf 1022407285298987028) (lf 47834058006599) (lf 47834058006599)) (node (lf 1062977070778040484) (lf 7231916388498450808846) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243175) (lf 9371900851529957670964) (lf 12819243175) (lf 12819243175)) (node (lf 14966972615) (lf 1130511269347491872) (lf 14966972615) (lf 14966972615)) (node (lf 7315693613) (lf 6936696430122569564182) (lf 7315693613) (lf 7315693613))) (node (node (lf 12550627475) (lf 1144013270459334708) (lf 12550627475) (lf 12550627475)) (node (lf 103916265447573) (lf 8855473085556978401338) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215052822) (lf 1022424880169648188) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1900728) (lf 7305658338692754096160) (lf 1900728) (lf 1900728)))) (node (node (node (lf 172037) (lf 3195163) (lf 8191246185913173721150) (lf 172037)) (node (lf 7010483411371519295630) (lf 1035953267547095140) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 9372026979807314968678) (lf 17114325179) (lf 17114325179)) (node (lf 69825364418591) (lf 8560181039900245147660) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 11610988683) (lf 3260743) (lf 11610988683) (lf 11610988683)) (node (lf 11879653543) (lf 7822230229749414133804) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 1044959918052671508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498697) (lf 8191345238716696985614) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 47830836387863) (lf 3539325) (lf 47830836387863) (lf 47830836387863)) (node (lf 1071961176731336846) (lf 981886979388424246) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1728595) (lf 1022421580024102948) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 8191147084731138834454) (lf 16175194343) (lf 16175194343))) (node (node (lf 12684845205) (lf 1135009369605242938) (lf 12684845205) (lf 12684845205)) (node (lf 1515577) (lf 1080981565829988416) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1022435875420307518) (lf 1777753) (lf 1777753)) (node (lf 8389369917) (lf 8117414157129253093408) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 139271) (lf 3162407) (lf 139271) (lf 139271)) (node (lf 1335331) (lf 6862963501421172195358) (lf 1335331) (lf 1335331)) (node (lf 4362575929) (lf 1022421578413490188) (lf 4362575929) (lf 4362575929)) (node (lf 1144036915261587614) (lf 6936651389728249266190) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 13892837519) (lf 3211609) (lf 13892837519) (lf 13892837519)) (node (lf 1532075) (lf 1144008871808335916) (lf 1532075) (lf 1532075)) (node (lf 1908937) (lf 1022438071759241238) (lf 1908937) (lf 1908937)) (node (lf 16175145161) (lf 8560009907512451268628) (lf 16175145161) (lf 16175145161))) (node (node (lf 2214797335) (lf 954849991481524254) (lf 2214797335) (lf 2214797335)) (node (lf 16174686377) (lf 1135026961187029046) (lf 16174686377) (lf 16174686377)) (node (lf 51132995625029) (lf 1022425978204897318) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175177961) (lf 8117540252421261557782) (lf 16175177961) (lf 16175177961))) (node (node (lf 990879889287708812) (lf 125353251864640) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 94905178115550791936065562) (lf 1144052852273938496) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357895706) (lf 1130531063107223622) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1040509) (lf 8560289137286418513952) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1646727) (lf 3473717) (lf 1646727) (lf 1646727)) (node (lf 99517145063587) (lf 927828389891932190) (lf 99517145063587) (lf 99517145063587)) (node (lf 8338874188302428700867) (lf 1022408384407977998) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 8559982882616152113166) (lf 811075) (lf 811075))) (node (node (lf 11879587985) (lf 3539301) (lf 11879587985) (lf 11879587985)) (node (lf 103915728511141) (lf 1035926877187260468) (lf 103915728511141) (lf 103915728511141)) (node (lf 13624713357) (lf 1022438072027676698) (lf 13624713357) (lf 13624713357)) (node (lf 1941675) (lf 8560181044298291658772) (lf 1941675) (lf 1941675))) (node (node (lf 12416458905) (lf 1135001673023848492) (lf 12416458905) (lf 12416458905)) (node (lf 1482805) (lf 1080966172667019322) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 1022439173015715888) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 8191147086930162090010) (lf 1728691) (lf 1728691))) (node (node (lf 17044242358287) (lf 1026933973798649934) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738222026797) (lf 8412697198885266473044) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718605909) (lf 8559928838321111941132) (lf 68725718605909) (lf 68725718605909)) (node (lf 3383707) (lf 8560289139485441769508) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 6936804530807277813808) (lf 286725)) (node (lf 52231030431771) (lf 1144027563506122759) (lf 52231030431771) (lf 52231030431771)) (node (lf 35738221977645) (lf 9298185950421209350228) (lf 35738221977645) (lf 35738221977645)) (node (lf 14832853205) (lf 8559955859918876213260) (lf 14832853205) (lf 14832853205))) (node (node (lf 1253521) (lf 3506487) (lf 1253521) (lf 1253521)) (node (lf 125906229502117) (lf 1035914782559436830) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868501719538221060) (lf 1022420479036063758) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859747) (lf 7231844330904412749838) (lf 1859747) (lf 1859747))) (node (node (lf 1812111379) (lf 3178857) (lf 1812111379) (lf 1812111379)) (node (lf 103915460010125) (lf 9371783757939645825076) (lf 103915460010125) (lf 103915460010125)) (node (lf 1810573) (lf 1022407286104293408) (lf 1810573) (lf 1810573)) (node (lf 1859787) (lf 6493947550754970746902) (lf 1859787) (lf 1859787))) (node (node (lf 50029859659787) (lf 837768495797583924) (lf 50029859659787) (lf 50029859659787)) (node (lf 93089501971846011145191444) (lf 8043735281518988918842) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990910679573217428) (lf 1022421581366280248) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7852564565) (lf 8560289133987883630618) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1335431) (lf 3227925) (lf 7010609525898806263864) (lf 1335431)) (node (lf 122608365609119) (lf 1135024762902249558) (lf 122608365609119) (lf 122608365609119)) (node (lf 69823350956091) (lf 9298185953719744233562) (lf 69823350956091) (lf 69823350956091)) (node (lf 8523604047) (lf 6936768482219049484300) (lf 8523604047) (lf 8523604047))) (node (node (lf 11476787339) (lf 3440961) (lf 11476787339) (lf 11476787339)) (node (lf 2751782949) (lf 9298140884738121613342) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 1130504671472320532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 6936804512115580141582) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10182981044251920580612) (lf 3506547) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16040468623) (lf 9298140896832749518900) (lf 16040468623) (lf 16040468623)) (node (lf 16040714383) (lf 1022438072430329888) (lf 16040714383) (lf 16040714383)) (node (lf 16175177901) (lf 8117288050842128351254) (lf 16175177901) (lf 16175177901))) (node (node (lf 102815008776339) (lf 116557158711350) (lf 102815008776339) (lf 102815008776339)) (node (lf 828761849185206420) (lf 963883575726948416) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110881991) (lf 1022435875286089788) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024123) (lf 7231916398394055458848) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1351813) (lf 3211553) (lf 8191345268403510935620) (lf 1351813)) (node (lf 8191210140077751713934) (lf 1135033558256893957) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356260913) (lf 1022398488668962828) (lf 35738356260913) (lf 35738356260913)) (node (lf 140202699612367) (lf 5534689832924518449166) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 11611021453) (lf 3490127) (lf 11611021453) (lf 11611021453)) (node (lf 15637749925) (lf 837764092986343468) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 1022408384944848918) (lf 5973286981) (lf 5973286981)) (node (lf 13282128667113555558440) (lf 6789077440436839301140) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84023517546404981246148614) (lf 3539327) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 62126769446957) (lf 119852807749686) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698586323) (lf 1022438072698765348) (lf 14698586323) (lf 14698586323)) (node (lf 16040911055) (lf 7305757412386998288406) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805747853) (lf 113258757996608) (lf 10805747853) (lf 10805747853)) (node (lf 11511025036863824265240) (lf 1135026961187029056) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441764505) (lf 1022435875822960708) (lf 119311441764505) (lf 119311441764505)) (node (lf 139104999932092) (lf 8560145022098342395936) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 204817) (lf 3326247) (lf 204817) (lf 204817)) (node (lf 12013838499) (lf 9297969747952281223198) (lf 12013838499) (lf 12013838499)) (node (lf 4362543153) (lf 1022439170599796748) (lf 4362543153) (lf 4362543153)) (node (lf 778329) (lf 8117243010447808053262) (lf 778329) (lf 778329))) (node (node (lf 3288473615) (lf 3473755) (lf 3288473615) (lf 3288473615)) (node (lf 33538124898341) (lf 8043744281021662281772) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695947) (lf 1130491477735243802) (lf 1695947) (lf 1695947)) (node (lf 892971) (lf 7231916391796985692180) (lf 892971) (lf 892971))) (node (node (lf 5972893717) (lf 1144001175697211422) (lf 5972893717) (lf 5972893717)) (node (lf 1466419) (lf 1135033558256894006) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1130531060959739942) (lf 48933972254741) (lf 48933972254741)) (node (lf 958547) (lf 6493974574551758274586) (lf 958547) (lf 958547))) (node (node (lf 1302559) (lf 131950455947328) (lf 1302559) (lf 1302559)) (node (lf 103916399648923) (lf 9298122896727891165262) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066955) (lf 1022439175968505948) (lf 122610245066955) (lf 122610245066955)) (node (lf 8389533761) (lf 8117360116132747804708) (lf 8389533761) (lf 8389533761))))) (node (node (node (node (lf 286731) (lf 3244301) (lf 7305757426680649449520) (lf 286731)) (node (lf 52231030431759) (lf 1026937272333533268) (lf 52231030431759) (lf 52231030431759)) (node (lf 11658900736126696718380) (lf 9372026969911710318676) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 16980353237) (lf 6936651388628737638412) (lf 16980353237) (lf 16980353237))) (node (node (lf 1646745) (lf 3277113) (lf 1646745) (lf 1646745)) (node (lf 8412526040113556504708) (lf 7896134291938117009438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910847266820) (lf 1022438071222370318) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 107598678076773038304280644) (lf 8191075022739054264334) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12013707411) (lf 3342697) (lf 12013707411) (lf 12013707411)) (node (lf 8707655931444491223180) (lf 1135006070465888308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1022418281220735008) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 7305604289999667413014) (lf 1663147) (lf 1663147))) (node (node (lf 10404368998033136959498) (lf 954862086109429812) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 103916265447603) (lf 9371900854828492554298) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 1022439173552586808) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 6936714450018637217824) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597579) (lf 3162391) (lf 8191210153817619808312) (lf 1597579)) (node (lf 105014032031887) (lf 1035947770123173978) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148511) (lf 9372026973210245202010) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364451415) (lf 8191147079233580695564) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 7453250302387237781643) (lf 3227973) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288670245) (lf 9371972897029367824414) (lf 3288670245) (lf 3288670245)) (node (lf 118211393151171) (lf 1130507970007253012) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 8191210130727875624974) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12147925139) (lf 3219847) (lf 12147925139) (lf 12147925139)) (node (lf 12819161231) (lf 9298194940028278063156) (lf 12819161231) (lf 12819161231)) (node (lf 1695945) (lf 1044959918857977888) (lf 1695945) (lf 1695945)) (node (lf 2072813) (lf 8191093041535610290198) (lf 2072813) (lf 2072813))) (node (node (lf 120409073868939) (lf 102258876825605) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638441930775) (lf 1144027563506122816) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 1022439173821022268) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 8560081971703559094304) (lf 2072827) (lf 2072827)))) (node (node (node (lf 188423) (lf 3424547) (lf 8560289158177139441734) (lf 188423)) (node (lf 2214846481) (lf 1144040758250029158) (lf 2214846481) (lf 2214846481)) (node (lf 35738356228129) (lf 1130491476795719692) (lf 35738356228129) (lf 35738356228129)) (node (lf 122609976598687) (lf 6789068429939049660430) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 9961376916589078724614) (lf 3473749) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1400875) (lf 9371783753541599313964) (lf 1400875) (lf 1400875)) (node (lf 1646791) (lf 1022420479572934678) (lf 1646791) (lf 1646791)) (node (lf 15638257893) (lf 8559964871516177481748) (lf 15638257893) (lf 15638257893))) (node (node (lf 711652314142883974) (lf 138547391594503) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11216124835161333661736) (lf 139646432968758) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430134467) (lf 1130531060825522212) (lf 14430134467) (lf 14430134467)) (node (lf 1958095) (lf 8560136009401529499670) (lf 1958095) (lf 1958095))) (node (node (lf 14832377997) (lf 117653516058629) (lf 14832377997) (lf 14832377997)) (node (lf 12416622745) (lf 1135032458745249856) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 1044959921273897028) (lf 14564368537) (lf 14564368537)) (node (lf 8523604031) (lf 7969885240535582031904) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 598041) (lf 3178801) (lf 598041) (lf 598041)) (node (lf 1351717) (lf 1026907583170396190) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1022398488803180558) (lf 1597507) (lf 1597507)) (node (lf 6241853473) (lf 6493947546356924235790) (lf 6241853473) (lf 6241853473))) (node (node (lf 9731956877) (lf 3318163) (lf 9731956877) (lf 9731956877)) (node (lf 33538124849165) (lf 9371927868729675431980) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698537163) (lf 1130500273828397082) (lf 14698537163) (lf 14698537163)) (node (lf 811051) (lf 8117396136133673811988) (lf 811051) (lf 811051))) (node (node (lf 10268893333) (lf 837764097751072812) (lf 10268893333) (lf 10268893333)) (node (lf 3959873587) (lf 1144052852273938486) (lf 3959873587) (lf 3959873587)) (node (lf 102762089264516544363790356) (lf 1022421580829409328) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 811059) (lf 7231844337501482516506) (lf 811059) (lf 811059))) (node (node (lf 52229017165851) (lf 139646432968709) (lf 52229017165851) (lf 52229017165851)) (node (lf 102816351084699) (lf 9371927887421373104206) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675162) (lf 1130531064717836382) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195139) (lf 7305757420083579682852) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548899) (lf 3162383) (lf 7305766433879904206896) (lf 548899)) (node (lf 88521357615247) (lf 1135023662652096519) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980091067) (lf 9298140915524447191126) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 8559982881516640485388) (lf 1826911) (lf 1826911))) (node (node (lf 1006739467) (lf 3440955) (lf 1006739467) (lf 1006739467)) (node (lf 10847144904496058220550) (lf 9371873817837565493278) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15369674949) (lf 1022399588717477908) (lf 15369674949) (lf 15369674949)) (node (lf 130307766132901) (lf 8560027918612425900046) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 11879669927) (lf 8043735278220454035508) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644899552838074382) (lf 1022421579755667488) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389533805) (lf 6051252714582900473878) (lf 8389533805) (lf 8389533805))) (node (node (lf 10671579275) (lf 1135006071070359604) (lf 10671579275) (lf 10671579275)) (node (lf 103915996995733) (lf 8486529196882861523002) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232641372183) (lf 1022421581634715708) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 8191093047033168429088) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7158066364012550996100) (lf 3293463) (lf 8117540273311982485564) (lf 7158066364012550996100)) (node (lf 122606218043535) (lf 1144034161046044762) (lf 122606218043535) (lf 122606218043535)) (node (lf 11732417495893935570974) (lf 9372026978707803340900) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 69825364451359) (lf 8560145011103226118156) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1206988890263601156) (lf 3162439) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 7046832169) (lf 9372080983420424912926) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 1022438071625023508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071983720075411622) (lf 8560181040999756775438) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14295670933) (lf 3441021) (lf 14295670933) (lf 14295670933)) (node (lf 1071961176731369638) (lf 9372080995515052818484) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1974473) (lf 846766896543399972) (lf 1974473) (lf 1974473)) (node (lf 8523735143) (lf 6936768487716607623190) (lf 8523735143) (lf 8523735143))) (node (node (lf 12684894363) (lf 954865384510095418) (lf 12684894363) (lf 12684894363)) (node (lf 93696104730989123407855654) (lf 1135023662652096576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 972895731106496662) (lf 1130531062436134972) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2072701) (lf 8560118000500578123808) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1237127) (lf 3260709) (lf 1237127) (lf 1237127)) (node (lf 10805829785) (lf 1144052852743716988) (lf 10805829785) (lf 10805829785)) (node (lf 4362592289) (lf 1022418279878557708) (lf 4362592289) (lf 4362592289)) (node (lf 1004422578034032798) (lf 5903633721598635327502) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 9961593097067773902854) (lf 3424599) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12550774955) (lf 1035922479140831276) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 1022425977131155478) (lf 14564270277) (lf 14564270277)) (node (lf 16175145189) (lf 6789122476433113088020) (lf 16175145189) (lf 16175145189))) (node (node (lf 963857191810515078) (lf 86870344597534) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11879686313) (lf 1144030862041055286) (lf 11879686313) (lf 11879686313)) (node (lf 8043744303020015894674) (lf 1130506871703568422) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194345) (lf 7969885235038023893014) (lf 16175194345) (lf 16175194345))) (node (node (lf 14832607381) (lf 119855693643840) (lf 14832607381) (lf 14832607381)) (node (lf 94905178124558541550665770) (lf 1144040757645852736) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909905995) (lf 1022439174492110918) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204511707326) (lf 8117540257918819696672) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1187975) (lf 3309873) (lf 1187975) (lf 1187975)) (node (lf 88253503491431971867082756) (lf 8855274911780210950174) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 1022405085873045518) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 7305604285601620901902) (lf 1859683) (lf 1859683))) (node (node (lf 10805715085) (lf 3424613) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 9298239971626505338924) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663173) (lf 1130511268944838682) (lf 1663173) (lf 1663173)) (node (lf 1941731) (lf 8191201126827155750932) (lf 1941731) (lf 1941731))) (node (node (lf 10805780629) (lf 963864887317676076) (lf 10805780629) (lf 10805780629)) (node (lf 12550824099) (lf 981886979388473402) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237843) (lf 1130512369932877872) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056403) (lf 8191075029336124031002) (lf 2056403) (lf 2056403))) (node (node (lf 34636831121423) (lf 954876379760590926) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227823600260169882) (lf 8043744303011894837332) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 6789041407241773760524) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 8117540260117842952228) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 8191246178216592326704) (lf 1335429)) (node (lf 105014166282391) (lf 1144030862041055239) (lf 105014166282391) (lf 105014166282391)) (node (lf 1135011022429913260) (lf 9371972927815693402198) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6376087583) (lf 7231844329804901122060) (lf 6376087583) (lf 6376087583))) (node (node (lf 10403029131) (lf 3244349) (lf 10403029131) (lf 10403029131)) (node (lf 15503532199) (lf 8043744273325080887326) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 1022408384810631188) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062975421309026468) (lf 7305703364793423233038) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (node (lf 11879637135) (lf 8043744285419708792884) (lf 11879637135) (lf 11879637135)) (node (lf 16040714439) (lf 1022425977802244128) (lf 16040714439) (lf 16040714439)) (node (lf 8389500973) (lf 7010483406417541988374) (lf 8389500973) (lf 8389500973))) (node (node (lf 14698111123) (lf 102263507337270) (lf 14698111123) (lf 14698111123)) (node (lf 101716973625493) (lf 9298194943326812946490) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 891816086956720188) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1769656) (lf 8191102054232423186464) (lf 1769656) (lf 1769656)))) (node (node (node (lf 303109) (lf 3244315) (lf 8560181067388035842110) (lf 303109)) (node (lf 8191075032088930599054) (lf 1035953267681312868) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551866527) (lf 9372081023002843512934) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364353055) (lf 8191327223218675843084) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1155211) (lf 3293511) (lf 1155211) (lf 1155211)) (node (lf 12416524455) (lf 9297969755648862617644) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 1130531059751780372) (lf 1646665) (lf 1646665)) (node (lf 57731273498665) (lf 8560289127390813863950) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 30238650327059) (lf 3383707) (lf 30238650327059) (lf 30238650327059)) (node (lf 1071961176328683662) (lf 1135009369000722486) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5839167571) (lf 1130507971080994852) (lf 5839167571) (lf 5839167571)) (node (lf 17114734831) (lf 6936804516513626652694) (lf 17114734831) (lf 17114734831))) (node (node (lf 14832328853) (lf 1135009369739460666) (lf 14832328853) (lf 14832328853)) (node (lf 35737953558581) (lf 1135024762163740736) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401685) (lf 1022438074443595838) (lf 5973401685) (lf 5973401685)) (node (lf 114852565098911132447113276) (lf 8191201133424225517600) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 204807) (lf 3211559) (lf 204807) (lf 204807)) (node (lf 2617548835) (lf 774706001621647390) (lf 2617548835) (lf 2617548835)) (node (lf 35738221944865) (lf 1022424876948422668) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371950412022486253726) (lf 7010438366023221690382) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7600770206283894702214) (lf 3227993) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1400971) (lf 9371873825534146887724) (lf 1400971) (lf 1400971)) (node (lf 15638143177) (lf 1022439171270885398) (lf 15638143177) (lf 15638143177)) (node (lf 16175145129) (lf 8117306064141126238228) (lf 16175145129) (lf 16175145129))) (node (node (lf 3825410071) (lf 963857190602063902) (lf 3825410071) (lf 3825410071)) (node (lf 16174686353) (lf 1144034160575987766) (lf 16174686353) (lf 16174686353)) (node (lf 51132995624981) (lf 1022435873809694758) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507057856689) (lf 8191327228716233981974) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 990895282853200020) (lf 126450682822661) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 94905178124557991190806554) (lf 9298113889528636407886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584816600607743361050) (lf 1022438076188426328) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523849793) (lf 6789149506826970382372) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1187973) (lf 3506485) (lf 1187973) (lf 1187973)) (node (lf 99517413499043) (lf 954849988058808350) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 1022413881966198798) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 6493974567954688507918) (lf 811043) (lf 811043))) (node (node (lf 1319057) (lf 3408231) (lf 1319057) (lf 1319057)) (node (lf 97318390243469) (lf 1135006070465806388) (lf 97318390243469) (lf 97318390243469)) (node (lf 1810629) (lf 1022439171539320858) (lf 1810629) (lf 1810629)) (node (lf 1958115) (lf 8560262109091584475156) (lf 1958115) (lf 1958115))) (node (node (lf 14563942553) (lf 1135001673158066220) (lf 14563942553) (lf 14563942553)) (node (lf 33538930286629) (lf 1135009369000771642) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510599237829) (lf 1130525564072607792) (lf 121510599237829) (lf 121510599237829)) (node (lf 137454121795762) (lf 8191201130125690634266) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 34636696870935) (lf 1135020364721520718) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723839311931) (lf 8486484175180238897236) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369941) (lf 5903624713299868942348) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 6936804525309719674918) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90119) (lf 3326217) (lf 7010591507102250238000) (lf 90119)) (node (lf 34636696838159) (lf 1144027564110495822) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723839311925) (lf 9371972926716181774420) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980353243) (lf 5903633720499123699724) (lf 16980353243) (lf 16980353243))) (node (node (lf 1384593) (lf 3178809) (lf 1384593) (lf 1384593)) (node (lf 6641602578041397330052) (lf 1080950779504230430) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 1022424877082640398) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 7305631307199385174030) (lf 1876069) (lf 1876069))) (node (node (lf 1812127763) (lf 3211625) (lf 1812127763) (lf 1812127763)) (node (lf 130304812884133) (lf 954862082686713908) (lf 130304812884133) (lf 130304812884133)) (node (lf 1941645) (lf 1022408385615937568) (lf 1941645) (lf 1941645)) (node (lf 1859755) (lf 6936669408524805292054) (lf 1859755) (lf 1859755))) (node (node (lf 50031738740763) (lf 98960341893125) (lf 50031738740763) (lf 50031738740763)) (node (lf 93091568025198314593337380) (lf 8412670162993851039802) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 972894631594852500) (lf 1022424879901212728) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7852564533) (lf 6125057710773940551712) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597575) (lf 3277077) (lf 7969840217733447778360) (lf 1597575)) (node (lf 87421577519247) (lf 1144031962157006934) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356211743) (lf 9371972930014716657754) (lf 35738356211743) (lf 35738356211743)) (node (lf 6375989279) (lf 7231916387398939181068) (lf 6375989279) (lf 6375989279))) (node (node (lf 13624270987) (lf 3547567) (lf 13624270987) (lf 13624270987)) (node (lf 3288670247) (lf 9371927861033094037534) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 846758100450377748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798918) (lf 8191183109130111352846) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 83418980840614172431630340) (lf 3252619) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819194023) (lf 9371927873127721943092) (lf 12819194023) (lf 12819194023)) (node (lf 122609439694991) (lf 1130524463487221792) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484325) (lf 8191075027137100775446) (lf 16980484325) (lf 16980484325))) (node (node (lf 102815008776331) (lf 126450682740741) (lf 102815008776331) (lf 102815008776331)) (node (lf 846776247694688404) (lf 981897974504865856) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610110881943) (lf 990895278759051324) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040507) (lf 7305703374689027883040) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1613957) (lf 3244321) (lf 8560289157077627813956) (lf 1613957)) (node (lf 1318945) (lf 1135033558861054054) (lf 1318945) (lf 1318945)) (node (lf 35738356260897) (lf 1022399588180606988) (lf 35738356260897) (lf 35738356260897)) (node (lf 122610245034143) (lf 5682263785514463297550) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 1417357) (lf 3375445) (lf 1417357) (lf 1417357)) (node (lf 12416589993) (lf 7822257251347178405932) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 1022413882503069718) (lf 7047028805) (lf 7047028805)) (node (lf 13282160193960348811304) (lf 6936651393026784149524) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 118207768879251) (lf 9060220933) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672337) (lf 125351036977206) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916739) (lf 1022439172210409508) (lf 14295916739) (lf 14295916739)) (node (lf 1958119) (lf 7969840199041750106134) (lf 1958119) (lf 1958119))) (node (node (lf 12684894357) (lf 116553870213125) (lf 12684894357) (lf 12684894357)) (node (lf 11511056563710617518104) (lf 1144034160575987776) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14564384969) (lf 1022438074846249028) (lf 14564384969) (lf 14564384969)) (node (lf 1139548160517701820) (lf 7305793446681575456800) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 335889) (lf 3375405) (lf 335889) (lf 335889)) (node (lf 11476983971) (lf 9371756724247253647390) (lf 11476983971) (lf 11476983971)) (node (lf 4362543137) (lf 1130525561656688652) (lf 4362543137) (lf 4362543137)) (node (lf 6376071201) (lf 8191029986742780477454) (lf 6376071201) (lf 6376071201))) (node (node (lf 2214731789) (lf 3490139) (lf 2214731789) (lf 2214731789)) (node (lf 33538393350181) (lf 9298122878036193493036) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663171) (lf 1022407285701640218) (lf 1663171) (lf 1663171)) (node (lf 909387) (lf 7305703368091958116372) (lf 909387) (lf 909387))) (node (node (lf 3825475609) (lf 1144001175831429150) (lf 3825475609) (lf 3825475609)) (node (lf 3691421747) (lf 1144040757645852726) (lf 3691421747) (lf 3691421747)) (node (lf 51132995510293) (lf 1022418282294476848) (lf 51132995510293) (lf 51132995510293)) (node (lf 958515) (lf 6789122479731647971354) (lf 958515) (lf 958515))) (node (node (lf 18144022454295) (lf 138546787123205) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015911276715) (lf 9371909873022863589454) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 1130525567025397852) (lf 122610245066907) (lf 122610245066907)) (node (lf 1024065) (lf 6936804524210208047140) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 548875) (lf 3260685) (lf 7969840213335401267248) (lf 548875)) (node (lf 86441664369572614550798358) (lf 1035944469373550597) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685107381) (lf 9372081013107238862932) (lf 12685107381) (lf 12685107381)) (node (lf 1810645) (lf 8191029985643268849676) (lf 1810645) (lf 1810645))) (node (node (lf 1646761) (lf 3309881) (lf 1646761) (lf 1646761)) (node (lf 8412526040113757855876) (lf 8043708244528061857822) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14295802051) (lf 1022439170734014478) (lf 14295802051) (lf 14295802051)) (node (lf 107598678076773038304280612) (lf 8560009904213916385294) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161191059) (lf 3359083) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488486540) (lf 1144013269854847028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 1130504672277626912) (lf 52232104501263) (lf 52232104501263)) (node (lf 9224444023323630321834) (lf 8117261029244364079126) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10404369013426501148690) (lf 963869285364187188) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 101716973740197) (lf 9298122885732774887482) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 1130525564609478712) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 7010501426313609642016) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335443) (lf 3211543) (lf 8191345261806441168952) (lf 1335443)) (node (lf 122606218076303) (lf 1080983766396960858) (lf 122606218076303) (lf 122606218076303)) (node (lf 69823216705591) (lf 9372081016405773746266) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909938719) (lf 8560081960708442816524) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1155085) (lf 3260741) (lf 1155085) (lf 1155085)) (node (lf 3825541157) (lf 9298194927933650157598) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 1022424877485293588) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071984270166999238) (lf 8191237152325639897102) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 14295408787) (lf 3375485) (lf 14295408787) (lf 14295408787)) (node (lf 16040386703) (lf 9371981916323250487348) (lf 16040386703) (lf 16040386703)) (node (lf 1974479) (lf 1022408385884373028) (lf 1974479) (lf 1974479)) (node (lf 16980484269) (lf 8560027923010472411158) (lf 16980484269) (lf 16980484269))) (node (node (lf 8043618172539877081226) (lf 102263507386426) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 65425170178103) (lf 981901273039798336) (lf 65425170178103) (lf 65425170178103)) (node (lf 122609976533143) (lf 1130525564877914172) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 6936804522011184791584) (lf 2089211) (lf 2089211)))) (node (node (node (lf 319495) (lf 3178789) (lf 8191345279398627213400) (lf 319495)) (node (lf 4362346527) (lf 1135039056553410672) (lf 4362346527) (lf 4362346527)) (node (lf 4362592313) (lf 1022407284762116108) (lf 4362592313) (lf 4362592313)) (node (lf 140202699579551) (lf 8191020979543525720078) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 81605370651179753903570950) (lf 3490133) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959791659) (lf 954857684640202796) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 1130506870629826582) (lf 14564270279) (lf 14564270279)) (node (lf 16175145191) (lf 5903651739295679725588) (lf 16175145191) (lf 16175145191))) (node (node (lf 7895918115861830975622) (lf 774706006386376734) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124826914660876304) (lf 1135020364117164086) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134419) (lf 1022418281623388198) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 8191210135125922136086) (lf 1974385) (lf 1974385))) (node (node (lf 14832607393) (lf 117656670355520) (lf 14832607393) (lf 14832607393)) (node (lf 101716906541208) (lf 1144039658134208576) (lf 101716906541208) (lf 101716906541208)) (node (lf 977398781112287384) (lf 1130531062973005892) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 115457101795695841518534718) (lf 8117459193125526880288) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598057) (lf 3211569) (lf 598057) (lf 598057)) (node (lf 29140078338083) (lf 1134993975837900830) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 1022399588314824718) (lf 4765294659) (lf 4765294659)) (node (lf 761889) (lf 6936669404126758780942) (lf 761889) (lf 761889))) (node (node (lf 10805715087) (lf 3375457) (lf 10805715087) (lf 10805715087)) (node (lf 90673421238059478307651620) (lf 8855464070661142249516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893197963) (lf 846761398985261082) (lf 13893197963) (lf 13893197963)) (node (lf 614443) (lf 7305757411287486660628) (lf 614443) (lf 614443))) (node (node (lf 10805780631) (lf 94566925991980) (lf 10805780631) (lf 10805780631)) (node (lf 12550840499) (lf 927843783054721082) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400632852) (lf 1130507971886301232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 679987) (lf 7305631313796454940698) (lf 679987) (lf 679987))) (node (node (lf 18144022421519) (lf 139646903238720) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150620029098) (lf 9298239990318203011150) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 5534662810227242549260) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 7969840206738331500580) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 8191210149419573297200) (lf 77978150488493595035746308)) (node (lf 105014166282395) (lf 1135023663390621780) (lf 105014166282395) (lf 105014166282395)) (node (lf 12685058221) (lf 9371927891819419615318) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 6051252709085342334988) (lf 6376087639) (lf 6376087639))) (node (node (lf 1812045835) (lf 3473723) (lf 1812045835) (lf 1812045835)) (node (lf 88859811120682653817520134) (lf 8043735266125826129950) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 1022405086275698708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474179749) (lf 6789194530728616263694) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12013756563) (lf 3441009) (lf 12013756563) (lf 12013756563)) (node (lf 12819243179) (lf 8412670159695316156468) (lf 12819243179) (lf 12819243179)) (node (lf 13893198023) (lf 1130507970812559392) (lf 13893198023) (lf 13893198023)) (node (lf 7584194605) (lf 6493974572352735019030) (lf 7584194605) (lf 7584194605))) (node (node (lf 12550660251) (lf 1135006071204577332) (lf 12550660251) (lf 12550660251)) (node (lf 99517816152213) (lf 9298185936127558189114) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 1130507972691607612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15638143161) (lf 8560027928508030550048) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1089541) (lf 3326231) (lf 8191345264005464424508) (lf 1089541)) (node (lf 122608365592727) (lf 1144034161180262490) (lf 122608365592727) (lf 122608365592727)) (node (lf 11732696719620923899934) (lf 9372081021903331885156) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 69825364418639) (lf 8117450174931155845132) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1206988890464952324) (lf 3211591) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 7046897705) (lf 6862999537914772619308) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 1022439171136667668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 8191327224318187470862) (lf 1908841) (lf 1908841))) (node (node (lf 7822230218758660702340) (lf 3473789) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1071953479747289230) (lf 102258876825654) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1974417) (lf 1022420480512458788) (lf 1974417) (lf 1974417)) (node (lf 7449927759) (lf 7969786155846221561878) (lf 7449927759) (lf 7449927759))) (node (node (lf 14832378011) (lf 1026922978548154426) (lf 14832378011) (lf 14832378011)) (node (lf 93696104730989123407855638) (lf 1144030862041055296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917878962077846) (lf 1022424880303865918) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8389566557) (lf 7010609512704666730528) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1368199) (lf 3309861) (lf 1368199) (lf 1368199)) (node (lf 10805829777) (lf 1144052852273938439) (lf 10805829777) (lf 10805829777)) (node (lf 35738222010417) (lf 846753702403866636) (lf 35738222010417) (lf 35738222010417)) (node (lf 1144036915530088606) (lf 6493929531958414721038) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 10671480971) (lf 3473751) (lf 10671480971) (lf 10671480971)) (node (lf 11611234443) (lf 1080958476085624876) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 972859989528608790) (lf 15638012101) (lf 15638012101)) (node (lf 15638241481) (lf 7969714097152671875092) (lf 15638241481) (lf 15638241481))) (node (node (lf 1253401) (lf 86870478815262) (lf 1253401) (lf 1253401)) (node (lf 11879686289) (lf 1135024762163740726) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1022421580158320678) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 8117459187627968741398) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14832607373) (lf 119855827861568) (lf 14832607373) (lf 14832607373)) (node (lf 94905178124558541550665754) (lf 1135039055815114816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961290) (lf 1130525565549002822) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204511576254) (lf 8191327234213792120864) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 1253511) (lf 3375413) (lf 1253511) (lf 1253511)) (node (lf 88255274378863047984037892) (lf 9297996769550045495326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 1130491476929937422) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 8117261024846317568014) (lf 827491) (lf 827491))) (node (node (lf 11879456909) (lf 3457381) (lf 11879456909) (lf 11879456909)) (node (lf 103915460059301) (lf 9372026947921477763116) (lf 103915460059301) (lf 103915460059301)) (node (lf 1810635) (lf 1022425977399590938) (lf 1810635) (lf 1810635)) (node (lf 2056429) (lf 8117450179329202356244) (lf 2056429) (lf 2056429))) (node (node (lf 12416393365) (lf 981879285692973100) (lf 12416393365) (lf 12416393365)) (node (lf 12550824083) (lf 1026922976333267002) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530437) (lf 1022435874480783408) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 8560009910810986151962) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165839) (lf 963883579015348302) (lf 52229017165839) (lf 52229017165839)) (node (lf 1548349) (lf 8412679184486756958292) (lf 1548349) (lf 1548349)) (node (lf 6241869909) (lf 6936615359831718608908) (lf 6241869909) (lf 6241869909)) (node (lf 3416479) (lf 8191345250811324891172) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 8560181059691454447664) (lf 1597573)) (node (lf 122606352326807) (lf 981902375571374166) (lf 122606352326807) (lf 122606352326807)) (node (lf 1564735) (lf 9298239994716249522262) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 8191075021639542636556) (lf 6376054863) (lf 6376054863))) (node (node (lf 11476770955) (lf 3309887) (lf 11476770955) (lf 11476770955)) (node (lf 15503515811) (lf 9298122870339612098590) (lf 15503515811) (lf 15503515811)) (node (lf 56630687948871) (lf 1022413882368851988) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 8117360104038119899150) (lf 1892455) (lf 1892455))) (node (node (lf 46732801122323) (lf 3391859) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468647) (lf 9298122882434240004148) (lf 16040468647) (lf 16040468647)) (node (lf 13893165199) (lf 1130512368859136032) (lf 13893165199) (lf 13893165199)) (node (lf 16175177957) (lf 7231844335302459260950) (lf 16175177957) (lf 16175177957))) (node (node (lf 12550627467) (lf 8926003254) (lf 12550627467) (lf 12550627467)) (node (lf 103915996881045) (lf 9298239979323086733370) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110882003) (lf 1022425979681292348) (lf 122610110882003) (lf 122610110882003)) (node (lf 15571026104) (lf 8560036935707285307424) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 565253) (lf 3408159) (lf 8117540274411494113342) (lf 565253)) (node (lf 8191210140627843104918) (lf 1135032459349426276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 9372081028500401651824) (lf 17114325151) (lf 17114325151)) (node (lf 122610245099727) (lf 8560262104693537964044) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 11610988683) (lf 3342663) (lf 11610988683) (lf 11610988683)) (node (lf 15637749927) (lf 9371756731943835041836) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 1022401787874983958) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227529) (lf 5682272796012252938260) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 47832447049751) (lf 3408255) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 1144016568389681206) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1022424878559035428) (lf 6107603027) (lf 6107603027)) (node (lf 16175194319) (lf 8191183113528157863958) (lf 16175194319) (lf 16175194319))) (node (node (lf 12684845197) (lf 1144016568860000314) (lf 12684845197) (lf 12684845197)) (node (lf 31339772813353) (lf 1144031961552699456) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385241) (lf 1022439173955239998) (lf 5973385241) (lf 5973385241)) (node (lf 139104127525053) (lf 7969849211738563002400) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 598023) (lf 3227943) (lf 598023) (lf 598023)) (node (lf 87650737709102135901454371) (lf 9297933719155262193694) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4362575921) (lf 1022425976460066828) (lf 4362575921) (lf 4362575921)) (node (lf 6376104025) (lf 7231799294908138962958) (lf 6376104025) (lf 6376104025))) (node (node (lf 1187857) (lf 3359067) (lf 1187857) (lf 1187857)) (node (lf 12550758563) (lf 8043735273822407524396) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 1130525562327777302) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 8560027921910960783380) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5972893719) (lf 1080950781048127518) (lf 5972893719) (lf 5972893719)) (node (lf 132503030833321) (lf 1035953265466703926) (lf 132503030833321) (lf 132503030833321)) (node (lf 46734814781461) (lf 1022438072832983078) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177905) (lf 8560262110191096102934) (lf 16175177905) (lf 16175177905))) (node (node (lf 990895282853200012) (lf 126452763508800) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 105016045559987) (lf 8043744299713359953998) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825607806998102042) (lf 1022439175700070488) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1040497) (lf 6936723459416915230756) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1253509) (lf 3522869) (lf 1253509) (lf 1253509)) (node (lf 125905692565667) (lf 963857187447767070) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734143692867) (lf 1130500273023090702) (lf 46734143692867) (lf 46734143692867)) (node (lf 1876195) (lf 6789122473134578204686) (lf 1876195) (lf 1876195))) (node (node (lf 1450129) (lf 3424615) (lf 1450129) (lf 1450129)) (node (lf 103915728511117) (lf 837768491032854580) (lf 103915728511117) (lf 103915728511117)) (node (lf 1941701) (lf 1130525562596212762) (lf 1941701) (lf 1941701)) (node (lf 2056431) (lf 8560280123490093989908) (lf 2056431) (lf 2056431))) (node (node (lf 14564139161) (lf 1144008872278605868) (lf 14564139161) (lf 14564139161)) (node (lf 33538930286613) (lf 1144016568389730362) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510599237781) (lf 1044959919931719728) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389566565) (lf 8191210137324945391642) (lf 8389566565) (lf 8389566565))) (node (node (lf 52228882915351) (lf 1135020364855738446) (lf 52228882915351) (lf 52228882915351)) (node (lf 33539064504365) (lf 8855419056655101018196) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567320846287716436) (lf 6493920523659648335884) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3211529) (lf 7010609516003201613862) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155655) (lf 3178765) (lf 8117396151526836600880) (lf 155655)) (node (lf 52228882882575) (lf 981901275925528660) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311917) (lf 9298194957620464107604) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810651) (lf 6493929530858903093260) (lf 1810651) (lf 1810651))) (node (node (lf 1646737) (lf 3211577) (lf 1646737) (lf 1646737)) (node (lf 8412490009117514285188) (lf 1134993975837982750) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 1022425976594284558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139018789) (lf 7969714093854136991758) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10134659219) (lf 3228009) (lf 10134659219) (lf 10134659219)) (node (lf 6936768500368374268044) (lf 981883680853590068) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906414733) (lf 1022413883174158368) (lf 15906414733) (lf 15906414733)) (node (lf 2056395) (lf 7010456384819777716246) (lf 2056395) (lf 2056395))) (node (node (lf 50031738707979) (lf 98964972503092) (lf 50031738707979) (lf 50031738707979)) (node (lf 93091568025198314593337364) (lf 8855392020763685584954) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 1022435875017654328) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852433461) (lf 6493992592248802672672) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1204363) (lf 3293461) (lf 8117414170323392626744) (lf 1204363)) (node (lf 105014032031895) (lf 1026940570734198874) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823350956087) (lf 9298194960918998990938) (lf 69823350956087) (lf 69823350956087)) (node (lf 8523603999) (lf 7305703363693911605260) (lf 8523603999) (lf 8523603999))) (node (node (lf 11476885643) (lf 3178821) (lf 11476885643) (lf 11476885643)) (node (lf 3825541159) (lf 8486529181489698734110) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768159698950) (lf 1022420479438716948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777095) (lf 7010609502809062080526) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10182981059645083369476) (lf 3449251) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11476983951) (lf 8486529193584326639668) (lf 11476983951) (lf 11476983951)) (node (lf 122609439662223) (lf 1022439171941974048) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941733) (lf 8560009908611962896406) (lf 1941733) (lf 1941733))) (node (node (lf 120409073901723) (lf 138547391594550) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163456660) (lf 1080977167783411776) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311441649815) (lf 1022438074309378108) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 8117360113933724549152) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1105927) (lf 3277089) (lf 8117540278809540624454) (lf 1105927)) (node (lf 2214846489) (lf 1135033558995271782) (lf 2214846489) (lf 2214846489)) (node (lf 4362592317) (lf 1022401787203895308) (lf 4362592317) (lf 4362592317)) (node (lf 140202699612319) (lf 5903624714399380570126) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1171471) (lf 3391829) (lf 1171471) (lf 1171471)) (node (lf 15637815465) (lf 8043618180232095678508) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 1022418280549646358) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960214593576) (lf 7969669061156398088212) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 118208171548823) (lf 126452897726469) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446929) (lf 131948912050230) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916691) (lf 1130525563267301412) (lf 14295916691) (lf 14295916691)) (node (lf 17114718415) (lf 8117414151631694954518) (lf 17114718415) (lf 17114718415))) (node (node (lf 14832378005) (lf 116557158711360) (lf 14832378005) (lf 14832378005)) (node (lf 11511056563710483300376) (lf 1035953265466703936) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14564384921) (lf 1022439174357893188) (lf 14564384921) (lf 14564384921)) (node (lf 1139548160517701820) (lf 8191237162221244547104) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 598033) (lf 3440941) (lf 598033) (lf 598033)) (node (lf 12013854883) (lf 837756396002263070) (lf 12013854883) (lf 12013854883)) (node (lf 4362477601) (lf 1044959917515800588) (lf 4362477601) (lf 4362477601)) (node (lf 778273) (lf 8559964868217642598414) (lf 778273) (lf 778273))) (node (node (lf 3288473613) (lf 3539291) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 9371909854331165917228) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794251) (lf 1022408385213284378) (lf 1794251) (lf 1794251)) (node (lf 909355) (lf 8117360107336654782484) (lf 909355) (lf 909355))) (node (node (lf 5972959257) (lf 810742494416699399) (lf 5972959257) (lf 5972959257)) (node (lf 3959857203) (lf 1135039055815114806) (lf 3959857203) (lf 3959857203)) (node (lf 64327135043605) (lf 846773493613166640) (lf 64327135043605) (lf 64327135043605)) (node (lf 974931) (lf 6936696432321592819738) (lf 974931) (lf 974931))) (node (node (lf 18144022454287) (lf 138547391594560) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911276699) (lf 8855419053356566134862) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 1044959922884509788) (lf 122610245001371) (lf 122610245001371)) (node (lf 925761) (lf 7305739405685070168100) (lf 925761) (lf 925761))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 8117414165925346115632) (lf 286739)) (node (lf 86441664369572614550798350) (lf 1080980467727859796) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 139100906021045) (lf 8412697199984778100822) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353237) (lf 8559964867118130970636) (lf 16980353237) (lf 16980353237))) (node (node (lf 7379454317793767374980) (lf 3359035) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1368103) (lf 8486430102297896402974) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 1130525561790906382) (lf 15369543875) (lf 15369543875)) (node (lf 107598382910851810972958756) (lf 8117306060842591354894) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 10403111059) (lf 3457387) (lf 10403111059) (lf 10403111059)) (node (lf 8707709974640019669132) (lf 9298086853637220974644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879339946054) (lf 846764697520144416) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1941613) (lf 8191048005539336503318) (lf 1941613) (lf 1941613))) (node (node (lf 10404369013426501148682) (lf 981883683739484212) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 101716973740181) (lf 9298140900131284402234) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 1044959920468590648) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 7305649331493499338784) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597587) (lf 3227927) (lf 8117423179721670639676) (lf 1597587)) (node (lf 122608365592731) (lf 1135026961791287386) (lf 122608365592731) (lf 122608365592731)) (node (lf 69823216705567) (lf 9298194966416557129828) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451407) (lf 6936804511016068513804) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9887652990688889487364) (lf 3293509) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7046766629) (lf 9371981904228622581790) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 1022425976996937748) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071984270166999206) (lf 8560172033800502018062) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 12147957909) (lf 3391869) (lf 12147957909) (lf 12147957909)) (node (lf 16040583311) (lf 9298239976024551850036) (lf 16040583311) (lf 16040583311)) (node (lf 1695889) (lf 1022413883442593828) (lf 1695889) (lf 1695889)) (node (lf 1941677) (lf 6936723451720333836310) (lf 1941677) (lf 1941677))) (node (node (lf 10805797013) (lf 102263641604154) (lf 10805797013) (lf 10805797013)) (node (lf 31339772698647) (lf 1035944469373550656) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917878962176198) (lf 1044938474623098940) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2056411) (lf 8117396142730743578656) (lf 2056411) (lf 2056411)))) (node (node (node (lf 581639) (lf 3195173) (lf 8560280160873489334360) (lf 581639)) (node (lf 4362346513) (lf 1144046255673950320) (lf 4362346513) (lf 4362346513)) (node (lf 35738356162593) (lf 1022408384273760268) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699514015) (lf 8559955861018387841038) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 9961593089371192508422) (lf 3539285) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1417387) (lf 981879282807078956) (lf 1417387) (lf 1417387)) (node (lf 15638012103) (lf 1022421579084578838) (lf 15638012103) (lf 15638012103)) (node (lf 15638257865) (lf 6051252713483388846100) (lf 15638257865) (lf 15638257865))) (node (node (lf 963853893275631750) (lf 86870344515614) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11216124835161333628944) (lf 1144027563506122806) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 14698569923) (lf 846767996055027750) (lf 14698569923) (lf 14698569923)) (node (lf 7584161841) (lf 7969876227838769135638) (lf 7584161841) (lf 7584161841))) (node (node (lf 12684796045) (lf 117656804573248) (lf 12684796045) (lf 12684796045)) (node (lf 1531963) (lf 1080990361923141696) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1022435875957178438) (lf 1794139) (lf 1794139)) (node (lf 140203773386943) (lf 8191246169420499304480) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 79791760605869320014184452) (lf 3244337) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 55528357437477) (lf 1144001175226859550) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356277955) (lf 1022401787338113038) (lf 13356277955) (lf 13356277955)) (node (lf 729121) (lf 7010456380421731205134) (lf 729121) (lf 729121))) (node (node (lf 11879456911) (lf 3514795) (lf 11879456911) (lf 11879456911)) (node (lf 90673421238057828838834188) (lf 9298185928430976794668) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504387) (lf 1022420479841370138) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 7969840197942238478356) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12416393367) (lf 94567060209708) (lf 12416393367) (lf 12416393367)) (node (lf 12148170915) (lf 954865381221597242) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726246480931749908) (lf 1022424879364341808) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111830139851395718072385586) (lf 7969714100451206758426) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 34636831121431) (lf 139646432968711) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227824150619963546) (lf 9372026966613175435342) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224362949183415074970) (lf 5903597691702104670220) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 8117414159328276348964) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3244303) (lf 7305793455477668479024) (lf 1138821)) (node (lf 122606352326811) (lf 1144030862041055237) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980091061) (lf 8486529212276024311894) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 6493974566855176880140) (lf 6376087631) (lf 6376087631))) (node (node (lf 1812062219) (lf 3506491) (lf 1812062219) (lf 1812062219)) (node (lf 10847144912192706764806) (lf 9298113863140357341214) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1630279) (lf 1130491477332590612) (lf 1630279) (lf 1630279)) (node (lf 1062977070778040516) (lf 6936768483318561112078) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 14161240211) (lf 3457393) (lf 14161240211) (lf 14161240211)) (node (lf 11879669903) (lf 9298113875234985246772) (lf 11879669903) (lf 11879669903)) (node (lf 13893197967) (lf 1022424878290599968) (lf 13893197967) (lf 13893197967)) (node (lf 8389501029) (lf 6789122477532624715798) (lf 8389501029) (lf 8389501029))) (node (node (lf 14698143899) (lf 1144013270325116980) (lf 14698143899) (lf 14698143899)) (node (lf 103916265447589) (lf 9371972912422530613306) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 882808887701962812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1900760) (lf 6494001599448057430048) (lf 1900760) (lf 1900760)))) (node (node (node (lf 106501) (lf 3162395) (lf 8560172060188781084734) (lf 106501)) (node (lf 122608365592719) (lf 1035953265466703877) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 9298240003512342544486) (lf 12819325087) (lf 12819325087)) (node (lf 52232641437727) (lf 7969885229540465754124) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 9731940491) (lf 3227975) (lf 9731940491) (lf 9731940491)) (node (lf 11342766245) (lf 810742495222071340) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 1130525562193559572) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 8560262105793049591822) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 1071961176731369614) (lf 954865381221548086) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131955221397648) (lf 1130506871569350692) (lf 131955221397648) (lf 131955221397648)) (node (lf 8523735119) (lf 8117360108436166410262) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403094669) (lf 1080966174210916410) (lf 10403094669) (lf 10403094669)) (node (lf 93696104730988573316399126) (lf 981902372551442496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 1022425979815510078) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389566525) (lf 7969840204539308245024) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1630343) (lf 3326245) (lf 1630343) (lf 1630343)) (node (lf 88521290481808) (lf 1144052852877934716) (lf 88521290481808) (lf 88521290481808)) (node (lf 35738222010401) (lf 1022420478901846028) (lf 35738222010401) (lf 35738222010401)) (node (lf 1144036915530023070) (lf 6789077437138304417806) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 113810124955787) (lf 3490135) (lf 113810124955787) (lf 113810124955787)) (node (lf 1400995) (lf 1135001672419377196) (lf 1400995) (lf 1400995)) (node (lf 1777865) (lf 1022435872735952918) (lf 1777865) (lf 1777865)) (node (lf 15638241449) (lf 8191075026037589147668) (lf 15638241449) (lf 15638241449))) (node (node (lf 1677910037) (lf 954849991347306526) (lf 1677910037) (lf 1677910037)) (node (lf 16174686381) (lf 1144031961552699446) (lf 16174686381) (lf 16174686381)) (node (lf 48933972369477) (lf 1022424878693253158) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194289) (lf 8191246163922941165590) (lf 16175194289) (lf 16175194289))) (node (node (lf 846764701211852940) (lf 125351036977157) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 94905178124558541550600218) (lf 1144046255204073536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 1044959921408114758) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1148555359906676926) (lf 8191345248612301635616) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1384583) (lf 3424565) (lf 1384583) (lf 1384583)) (node (lf 88255274414891845003001860) (lf 9371783745845017919518) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161633475) (lf 1022407284896333838) (lf 14161633475) (lf 14161633475)) (node (lf 843875) (lf 8191048001141289992206) (lf 843875) (lf 843875))) (node (node (lf 1187981) (lf 3506533) (lf 1187981) (lf 1187981)) (node (lf 95119232770189) (lf 9372080991117006307372) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663117) (lf 1130512368456482842) (lf 1663117) (lf 1663117)) (node (lf 1941707) (lf 8560172037099036901396) (lf 1941707) (lf 1941707))) (node (node (lf 14563877013) (lf 1035922479140667397) (lf 14563877013) (lf 14563877013)) (node (lf 837768498751226002) (lf 1035930175722225722) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307530389) (lf 1022438073504071728) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859763) (lf 8560027925209495666714) (lf 1859763) (lf 1859763))) (node (node (lf 52231030448159) (lf 981897977524863054) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738222026805) (lf 9298122900026426048596) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389369947) (lf 8190993956846249820172) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 8560280132286187012132) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 8117540266714912718896) (lf 1138823)) (node (lf 105014166282383) (lf 1026938371845161046) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356244535) (lf 9372081014206750490710) (lf 35738356244535) (lf 35738356244535)) (node (lf 8523604055) (lf 8560009903114404757516) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624254603) (lf 3350935) (lf 13624254603) (lf 13624254603)) (node (lf 1035920284480454790) (lf 9371909846634584522782) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 1130500273425743892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427989127239) (lf 8191147080333092323342) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 46732801155093) (lf 3424627) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243151) (lf 9371909858729212428340) (lf 12819243151) (lf 12819243151)) (node (lf 16040845519) (lf 1022435873407041568) (lf 16040845519) (lf 16040845519)) (node (lf 16980517101) (lf 7305631311597431685142) (lf 16980517101) (lf 16980517101))) (node (node (lf 14698111115) (lf 9060220982) (lf 14698111115) (lf 14698111115)) (node (lf 846777897163571364) (lf 9372026955618059157562) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311441748167) (lf 1130512370738184252) (lf 119311441748167) (lf 119311441748167)) (node (lf 15571026104) (lf 6789194540624220913696) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 1155205) (lf 3490079) (lf 8191327250706466537534) (lf 1155205)) (node (lf 8191210140627843104910) (lf 1135032459483644004) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139650796044446) (lf 138001326563388) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202699612375) (lf 8560280119092047478796) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 11611021453) (lf 3440975) (lf 11611021453) (lf 11611021453)) (node (lf 11879653541) (lf 94562295398444) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 1022405086409916438) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227497) (lf 5903633724897170210836) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 84022336846697872777953286) (lf 3441023) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672361) (lf 116553870213174) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107619411) (lf 1022425978070679588) (lf 6107619411) (lf 6107619411)) (node (lf 1974511) (lf 7010609507207108591638) (lf 1974511) (lf 1974511))) (node (node (lf 14832328845) (lf 1144016568994218042) (lf 14832328845) (lf 14832328845)) (node (lf 31339772813337) (lf 1035947767908483136) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691760790363645214744) (lf 1044959920871243838) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 139105000063196) (lf 8117423164328507850784) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 204805) (lf 3260711) (lf 204805) (lf 204805)) (node (lf 11208532131) (lf 9371720695450234617886) (lf 11208532131) (lf 11208532131)) (node (lf 4362575905) (lf 1022435872064864268) (lf 4362575905) (lf 4362575905)) (node (lf 778333) (lf 7305586271203111387150) (lf 778333) (lf 778333))) (node (node (lf 1140973581) (lf 3391835) (lf 1140973581) (lf 1140973581)) (node (lf 12550758539) (lf 9298113870836938735660) (lf 12550758539) (lf 12550758539)) (node (lf 6107553867) (lf 1044959918186889238) (lf 6107553867) (lf 6107553867)) (node (lf 893027) (lf 8560036929110215540756) (lf 893027) (lf 893027))) (node (node (lf 2214797333) (lf 1134993976442454046) (lf 2214797333) (lf 2214797333)) (node (lf 132503030833297) (lf 1080989262411497526) (lf 132503030833297) (lf 132503030833297)) (node (lf 51133264076869) (lf 1022439172344627238) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175145137) (lf 8191345243114743496726) (lf 16175145137) (lf 16175145137))) (node (node (lf 990895282450497676) (lf 126452897726528) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105016045559979) (lf 8412679181188222074958) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350227) (lf 1130525566756962392) (lf 122610379350227) (lf 122610379350227)) (node (lf 1040449) (lf 6936768495413189017636) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1384581) (lf 3408183) (lf 1384581) (lf 1384581)) (node (lf 125906229436579) (lf 981871586225684510) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042021443) (lf 1022418280012775438) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892579) (lf 6936696425724523053070) (lf 1892579) (lf 1892579))) (node (node (lf 1204243) (lf 3457383) (lf 1204243) (lf 1204243)) (node (lf 130304812916909) (lf 7822257255745224917044) (lf 130304812916909) (lf 130304812916909)) (node (lf 1613965) (lf 1044959918455324698) (lf 1613965) (lf 1613965)) (node (lf 1958091) (lf 8560289130689348747284) (lf 1958091) (lf 1958091))) (node (node (lf 1269787) (lf 1144008872412823596) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 9298086856935755857978) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 846777891659677752) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566549) (lf 8191327230915257237530) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696870927) (lf 1144027563506122757) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860085) (lf 9298140914424935563348) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853205) (lf 6936642381429482881036) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 8191345251910836518950) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p33080 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f8c6ef8cdd1baa16445dd8d959b2a34a25f1c7af0f5a2f8c6168bf10c52307a5f1d15717c6304a8abc62b0c6a2fa26cac4671af534ee3d787ad17b22f0c5d48bbb0c5e455a69bc75f0ba5265669b899516f534de211842716752cae3d8841b15e22f445cd8d37165532ae68a8d3b1956365422f8381161543763c487330b6616c430984970f9a43743524b1d8f62106c5c68bbb163a2b9469bc3f704e234da8b4c78f0b2a2354352515d925620228abc49d1ba9454e3ef8b7a9b6705ec6a9c0f9011d26562168b488ba71f6c8b987ad0dfa1d843cc9169058a03f42e98995011e295c3ef89e8932b1eb452989838fbe279a2e9c7ad0ba61f944b5c7d913d9174e3be871701fa1e648b486750fca1bf43b890a90d5e0b1404787af0f5a1e843d889f1135e27544ef87330f120d5c8ae896f083a0b34200899f06d6436444a88931132246449388a5121e247c4a186ef0ede174c3e647dba2e61dc437e87b122a645ac8ab86d30ec21a5c3cc8699058a03f4022808f2152015c35789950fb626bc4ef8d5308020ffc4b7828313111f6e37e87710d5e015c3d687b112d6354c3ed8a4a92d7101c20283fb12d60a0c4c149958dfa1dc435780570f62291c4dd89e91aa60fe41fb897b050626526a9cdb31aa61a8c6cf51738db245c626b8796a2df014419a516d81f6023a8b5d1690da6455a8b4c79702fa1e628b3c809125620b28b2c04b105a0502607c619181d2f7e315862f17bd458e42787fca2a7454c8abd1570f5a45863ec87e51799457e1af808ea2bb1c2437e90a9011e456e028833a90a3249442851538ee21bf43d886d322a61d8434c82f908354566078808ea2af1eb461a87df179545560be808e97c718bc5f151538ee21b4c3cc83970d3145461ab914f8e7e0cda3e3c7ab0c1e1f1a8a6c3d7227a17728a5c54908ea12c28a4d11f0bde1c342a8854f05aa451e1688032a28b11d42378580a28703ec12b808b0a6d45061ba837321d524363d68749121944fe3d3836b030a41ac2eb913d9132229447350798f5a1d043e948dda0f223721dbc793076d18063d78600a2771eac30787bea27303e412b48d3924e234a461c8ef118544de0be82c5226b03f40475133914a2262898c91911fd43663d4842d21b144be3d4836b08560f4a896c4af0d5944ae83d892ca2531ea420f90d8a24f14fc30a85d4a24b1ea40c2861b0bb1448e874870ca24303bc06d511f8e061dd42f743b7827a0eda88ec49d0d49446e2468032a2331c7c3e0511789aa023a88ac4e70a8617fc2f750ef8f6241541f8905706e60dd48774837925220da889c8471003200403750558f621c2c16e82df20a922264928888911b23ac44651118a7e165a3fcc7f910c9443e48786eea21b1cec3e8510b8e7e0cca876c7b10ef20dcc1ba90ed0be124be3d885eb0ef20fca3fac7f5125d442616c870ca1ef43dc46951058e5e4412883c2d308224416062830ca20724ec46e47c38c1e1f0a880c4130f621cac30887c4a19b01bc86683c6a1ff043c0a950fd8b76165a87dc5450a8e00ca87cc7b108761f5a87bc927127d43d633f8743095e1aca872c4e321c9243621c87d291cb1fe448686ee8fef1fdc47250f3818a0c3a878c93111bd43be27890ed89de00ca875c4e909ca00ca83bd07711bd437686e893ea1d31a043418032a1cf152432085f0a1cb1cbc85750e38e4e1c32870c7b1032a0fca86fc0d905b210dc19b50dd924e23f246ac8ff1232235286dc6ef11c6246448750d986d60f4a86bc53b0b29180630087bea1ab2374869c93b125943463a2829ea19f1d1484650cd911620064898800a19711bc25950c980860adc12f8288a18f2084862c92b1085063e2a485ea831b063c004818c821b0394128410b821a042c3bd50c386da0fb2860c7790b5d42fe2ce877aa17b045c2ba85e50aa542ee0208175011d42e635484cf21391aae33f86ab0e1942de12f8286a16b015c23984e3096142ce857870d0f5e06b2858c2b9056e0c227e2cfc51fa212f47e44fc5898213147e250af8f620b4c38650ad82fa136c85450ab8e863e76271870c9f0b3e147ce82a31f293e1615482af1f09427602a909ca153015415d808ea14f1d2421f50a58bce1c32851c2cf0e5e4286273870ca13f24ac436509d853e00c425a509b8996146429b509980ae133c04742fd85fa0d8284bc7ad0ef542561d283cca1270e5c1e65091838607241d2484f9256213a00dc0550035423615b908ca11f05e412b508d80aa097c14f401b853e006c0474005801a0014000806f093e1fec459c9291165422e3d190890bb20f5446e87650ff224b43dd50898f46223c44b87f90fee24b447285d70bb21d8c37087baa10f1e943c684310f99421626c808e8dbf1b7c3dd892d0ff2223c48d83d30dd61dba36fc6df0dc61dbc1e99083923e249c44950818106173283fc53b0b76165283ec74b0a5141ee49d888ea0f324ec47650778fea24f282fc6750f0a1c6482f50758f561cb420c87c0987330e43ef8bcea0e719f434b50718f5e139c2f7506f8f561f0a836c4d30f2d41ae0c283daa0d304f41065067891e00ca832c7af0a9218f427585e8a0c719f4249869aa0c324f4448c9311121417e1388690a0bb1e9c29e85f90ba9416e3d3818507ad416609983a0a0af17bc3bc83f0a0ab17bc2a785510065414e041808906c1) (ReplayFast.packedGroup 6 0x10402185d3121e46244dc9083111e24ec478868d0f06284400e83a30ef2463200ec97913ce26e48418893124e22041b5841d148a1e440208071003a010c022808107721e541da858522c615047c88a21096a16447c7490f808a427c51e80350d6a252c4bc89e704de269c47a89930e321b3452286750ba6243c47fc04100860db420683a491eb1c6433a878508060d941dd868d11430e14344c8f5123221e2137c9e7129625e439f80350d9a291435a8045213e28f403e807b0082010c03f80810ba609c44c989a700361e444fd88a107460d8c3bc836d0f3645f44dc87a92106223c44988991276249c45288f111da247c4a1868904de119423390048d13269c3c88719007e01142ac86891f460b9c70d45598b7219d402080450d161dbc8c085f30ab2161c508426f84de23fc529426f887a09ba47fc7330cce1f32450c979134e1e444f386b50cea0ee43ca917d11420ccc3e982d914a626e43d2873306d6420c44a88931132246449388a511fe22044a18d53076a1f3424b81370c26164c2da8a2091430ee43c8897904e2264c4f387190cea010401f8045231226e43d483f906d6420c44788931276249c47888a1123e462c508858522c614e4234876f05ce1a2470d518b8cea1e0c345876f0a7215742ab877b07163bba8b1c9e7049a257c21e9162a31301ec00b807105b210dc19a870d0a2e036a4fdc75f0069243e4a5897913ce269c4dc9083112a246448782cd0f521cfc18a870d09ba1bbc39a84e313f545f620e84270fa6294a894c2d9081a430a841c2cd07f244a2789c40d1371252e01f804306ae0b3c185482191e6249c43346bba1061dba137c24d12bd00d6022909f147a010401f80431e261ddc382803513ce09bc1d2830f132625e420182711a6909be381803f008a073428440359e261e6433f8a45008a427c51e894b00fa010401f8035008601fc1378d491a06313464c86bb0d7203940af806f0ffa24ac41089e7231604a4409c379079909be78986fb0ec219fc5228775008a427c51e894b00fa01ec020807f01020d5c4f3897904de006c8c4917d10261a1c695918b142246363068586a3171e5c03e80810ba615543ef85cd14a609348b9895e902719fc020803f006a01c400e80450102316c68b8cad1b96355c049815f0d721a8c0378dc10ff612cc494850b1026033a8c4d1890d0e34ac6488453063e36fa8c4cd17190a114c8c3c31f1b6946161518d609b2b36540375183862e0c7c1f951818fbe19c45298613221945fe0378d95016945f601f804501c2037c70d86871c3d45ee39d87d2a2f31ce435751738c9a4432789c045213e28f403e807b003201c403f85d31306294c886873b0f2e1e6430987610fa610744f3843d12be095c12689a7079a052c789813d144218fc2e090bf145e28441b6853d0bea26e489f8357059a25e2789c043008a3c9c78e86871e25434e2a186030b0d427e33e909e91fb23f449388bea13f1b4c34b45d38ba6427c86987ad22c71f7c52950d38fca427a862c91911e9427e2e989e70f5a25aa84ec4311669354e39986a48fff24943ff806e97c701bc8b18272923b23cc4938932905705bc04747db9b661c1c3cd47a1925220aa383c1791aa51bf6498891d0edd174e3ed87070ba61b6c8b987090dfa1d7c5f185350f42367c3cd8773217637962c284fb0b0534966908ac307fe2ada690c40108122bf23d0cbe30ebe1b6c3d087090dfa367c3cd808f217605e46908de509f634926f2cc971a4234642b187e50f5a1f645da47a197c61e6c3af877d0e2e1b3436d86750f41375649588208f431ebc3d687a10e121bf43d88d9f011e0f2c33687e50fb22f4c5a58bb5161a2f145be879106d60ffc29e876f0f76434c48d48099012427c1a84dc9957a0ffc5654d95a2ba1ff25f1c5350f2a1d7c36686db17c536363ec8a4a97c71c2437e874d0a5a367c5f14d37820205025f1c7af0f5a023c0aa85c702f605c40bb8651096e34dc6ca8be29a6f1eb469b8d3b8c2a185c30c8be49a6f1ebc3d68cdd97ba32de60a861d17d52f7630f862317b92f8e6c68d7b1a52337465b8dd5056203a402580390cda379427d8dc9097a2c7603787ff124a21bc1a747078ba61b3436d91730f5e1eb438486fd1a6e2c743cd8d9f0e0e14d404785c702f614b432884b71b2a34ec5e847078f362f8c04780f10e0d2f8e2e390c48e0f184c3cd87090e0e1bf419a909d17c6171c29a808ea13b14c4294808f0b8e42728b7c171029545ae1a783c5111221ba862c52d17c5377e86288089b3f014402a83349a2b2dac20f8bd8963b2c743d687b1132a2f645d0841f16d532ae3c4879116d52cae4938880963b174c3ca8d370d9a1b6c3ed917322d614d48b78075079605e40ba816f0a5a377c14f80310f621a14146841b19560cac5958773096616cc58e8d150f62106c5bd8ad717522c2c24e83fd1b3d345668a87ad0ee61c2437e87b1087e0cd414f8031096645ec2d79178a2f71ebc3d68773046a16cc328517997c636528b5c5d30f2a34dc36686db22e61c248b5916f01ee0c34849830aa2df1c2437e808f215245ba8bbc78522eb249c48f876ea2d71c2403a817902de377c14f825f22af03141854d258cd2349246dc92511b535b649488129a2b35b42338d149bbf1eb43b987090dfa1ec419a8333087e08dc06c85b1096e)) (q (ReplayFast.packedGroup 6 0x122e01e848a852f013414b41278072049a091c0390245128602784a08947013c251449f809e127a253c04f094d129602784a4918f24c4463480592762012401c93b10051fbe48987ee915b244c456485f9226217a429c91310a52036489880c90e3244c43848199226206245cc91311711fb649287ec916f249448348ab924a22aa42ec92510b920be492882e9047249441148a5924a22da43ec8a510f9235e47788d6919b23bc466483f91de20fa475c919221d237e48c891684bb249c12e4877924e21da464c927119122c649388f2913f227c45848bd913e242a454c89f117922764758908913323ac44e487391d621ca430c8eb10c1215647588548fd724ac3f54859925622a241cc92b10711fa649487e8909724a442c476f92461dba424c9210edd201648d876e8ddf2444377425d90960972401c84904b901be402806e8ffb200c03747fb8ffa01ba3f9c7fb00dd00563f980148fdf1fbc00a47f18fe200523f6c7ed00291fae3f580148ed3226445289430f991b9e319842f030a0f543b687a507ae1bb43b486e70f9a24f449888df0bb90f4e3d483d287b71ea41ed43d58f520f521ecc7a907b11eee3d187ba8f9b1e943e645d98f4e17622eec7a70bb917563d385d48baf1e9c2eb45db8f4e176a346c6750d191a3e33a868e8d2319d4348447380ae11ca8c5c051231545be029916ea2f71eb48bd512180a244828bcc67f22f1441e39791068ba71eac2e9514b80ae452a8a8c2cf22a144663d59118a21b1eb488650d180aa43423e1c7ab0f85432e02b90caa1bf1d2c86f50ff80a643fa873c7af21cd063e3d7818ea1871ec486150b7856e42da85cc2bd21710a7e02a829e896b015c25a44b980ae12e2259c057096512c602b84b0896f015c25b47d58f5a1f523e9c7ad0fa51f463d687d08faf1eb43eb428780860a1a2f6c7af0bd917ae3d785ea87e71ec41f945f18f5e17c22f4c7af0bd117be3d785ee88f31a0423c46b38cfe1aca0a6c0530299053e029814e82a7014c0a9415180a6054206dc05101b504d602081348297014c0a546998cfa1a62358c67f0d611abe33f86ae8d5b19fc356428580860a12146c04305190a2602182888517010c1454495808a12521f6c7b107d90fbe3d883ee87e31ec41f8469b8cfa1a6a3e2c7ab0f891f063d587c08f7f1eac3df518f80a2463a8c4c7a3231144563d791149327010c4c9509f8e3a427a4a5c7231295447e3d7911ea33310048cbc1852112416a3f4c7e900290296052870ca32b12d434084750ef5464e3bd81191f59464638282df05ba1dec7f3c54b0a9a00ca7d6c7050e0602ac8744fa19fce3eb42318fa09fcf119423390029fb70eec2ac82711fce1a8c7ed518f81e2145c8c544738a2a11cc259518b814a036a8c4c7a70f522e3a8c0c67d0d321e641608e1aa2fb1b4c3cb51638e3209c4176512d8e7a19fc366912c9f1f3e3c02b85b4a2531a0c38282890615410e2328fa6a00b172c3cd4ff588c6119c7d84fdda0a23fd434390428d2f41b434b4f918b821e6a7c7c5b50b6211d425944ed89da035c0554f138a9a3c4a7c6c17102de1e6a789c5c70b65386e3cb879902fa0f32522c5c70b69279e2a1877a93bb2f4424e8bba93b33e4c76b837f1f61264e03b80230511261e7418f1d03f23daa4b6cf711e4607e4744496b8b921e5a447ce7b08c639f23fcc7f9111d247e33a88f110ea1a341c286b511ff0ee43cc45578efa1c5c33a87a311e221d44968691071215943dd401d8cfe279a00dc01d0ba6006c2ab8987133a23fc4d6891f22f625aa48fc36b129625b420082cd008a427c4ec877d0e2e1e8c20e83d3111e224c49d8927125a247c3dd85f3008a427c4ec877d0cea1e8c020807113ba1e443b785390b0e17ec4e340718cfe291200dc94b003a011484f85d306f2155c4ec896d081209c44c9841b12d6010c69a807d00f60064038807f010245ec522899d079a10f400d814b1c35264e2ab8993121a27b270dcfe51e520ebc7ee4d5390f221a648c8868948b1cfc36686af0632230251ec4df20b927ee0208043194e34d41bf8d8093cf1b348bc49938fb200724bcc2f10e19243e3f289ec91eb08bc0d648c18d9a1ce43b04881923223022aec041007e006400b81e103ae17840d645578fca007201ac59f0ef5007600e87750eee00d43668a450d6a011484f8a3d0082010c4f3894b12f2269c3c8855913260e941d187950b0a284478987830e3219d43d4908306d6223c449893b124e23c448f868b0ede15742ab8cb08ab309c447a401d808a427c51e894b006a156400e89e712f21ad447a89a68ab3252c4bc8045213e28f4138801d932600d43668a45134e1e444f38045213e28f44a589790e32007412286b50082010c2e988ff13721ea41b59083111e224c49d892711e223b448f8881074e0e8c3bc81cd0f36161c50887830ab122064f3894b12f2269c00e88ff1372420c4498927123e223c49d88f107f20dac3d480350d9a29143c88045213e28f438c86b50082010c2e98795231628442c285890ef207341d2426f86ee1dea00ec045213e28f44a589790e3200d435a80430ba6279c13789a711ea264c00e912913720b341fc841f21063e34447893b08ce2194176401d808a427c51e80350d6a252c4bc89e704de269c47a899300f601fc03e86cd0102006c38c873f0cea) (ReplayFast.packedGroup 6 0x4a862d3814ea53f162c2e6529d892a1a1413a8851101602d294dc1e303594a6623183c6a52f21544075295815e4924091529384c20a1a948c10302454a3e28c85ad09614a36488928b905a4a266ea8122a50f174441d5285801202c2941c84b10994a0642a8826a4ff0ebc12d8294a4fb11bc69286cb092949d60499274a4f7457440a52798242493c0a052778126033a93ac0cd24e6205241dc10503160504417883aa4e745740585271813203ac06d526f857e0a22936c13307420e94935c2c1050d49a61b283bb0709499e07c908ea22f011488b526596162b5c1fe8b7a95772c041fc8abaa4c7100c1fb8ac8a4c3036421f4bfb8bf617dc5fd525f820a04fa92ec0970199496e1528296a4b31ff444e86c6a0d704640194d25899241aa60dc25b04e5303e17d8286956b303c60d47679a4a24641fd840515690da63b3860906d2495e3ef87d917a90da63b38609121a4952136c36904da0e2292ad21117ad494e14f8334a4a314ec2b64c2b82da05423b3c767121a30ac5e0524f9baa20b2926c1f91d01492e1b2921298571f7c61551ad8efe46b2924c80d1049491e1b383f707a948fe16c83f28ecf18443b34b87821e05323b3d23f0be62e1c9239249173a061421091250bae1bb437284df0ece1db429f83db17da3074899864912861f3461e5249a47e491c48687df18792e1e91f87df0c1a2e1a911c13d07692e1e91f8b8724231f9461e4b87a47e24345c3818518631f945ce4b87a47e17cc8ce8425186230249118b86986348fc8ce842511ce44cc47190c511c21e9c2f9853d248e2e74841921106d624943a48af307aa0b2c3e980c50e5e0fd41fb8907061a2cbc1358283063230c43c1868d24261ad43578c36a48f1f9491f522387f6488a91fc61117aa48fc3ec8bd6a48b1d0c25786aca48709c43c2868ca4831bb41ed523f8c2224345bc81850be649042eb860d247d49068ce8bd5121a2de42f9842b06d6061490683ff16120fd44958ad511c6238447390c52266246c16586e30e921f4c3068bd50f4e2ec43bf853d0e5e03144839213061a09ac1418bcf06322f2435786b50d1948fe29e8bb0a47b0b3c186523b859e0cda91cc2cf0e1948de07280b4a46b06141ec523384e20e12918c53d0bad48be14183a4a3df10341b691eea45b0ee43cd522b86da46448615229827a093410643e387c61dea913c86f244b22241e3522386d64832910c6e90ba948563c0871b2429487e1f981c107d9487604c8032a4371cdc843521985060e9a2cdc13d093a166a90bc16b0295485620487baa42719dc3c89174a4231b84371842b06d606141ed913d224944be1668401225d444e8898250a3b31ffc40b43b786d60eda8e5c6770f22472a2cbd1d90b2d43f609e87930a7643f2907c70b0619444609e87932221483684483d4a41705c40a8520989c6194a903c6f10fa5448e3a487d28357029c1348032835306ac0d483e9224548160998582a40712342c0520186da0e828e0c411238147fe7ad81ed1d690c16182870ca3fb05b40a551fb8e521a6a8fcc2cd06ce0f628fbc72d08321f128fac3f9059a0f5a8f9c4e70c0e17ba8f8c36d0ef547be16c83f085bf0b7416f90faa3db05e404751eb8d96460a8f4c7410fa1479e3c39174a1ef43dc2cb51e58d6a1e5a8f1c02906ed47863fb85d6a1df068487751df84c60a128eec46f0961476e0f28596a23704cc1b7911b0b0d475e36791d70f2d476646b876ea3af1d0426684db0d5947562a08580a3a7120c44f806ea3a31c943df46978daa1a5a8e7c7270d2d4736304906ea3971fdc3b751c989b61e6a8e3c10f238b05bc0a551c385921b728e0c2d307e1240620683f091f7104c83748c3858a0f32289c4df0a7e23ec48090f11186235c2ee851303f2166a8dfc7fd237b218414851bb8b2a234c47051b985521ffa3b4c2d907d91b9e21787690dcd46de20b83cca36b1b743cb519da33a46ce8a68b66a3631504249860d0b0146be86a87baa35b1c6c3dd45ff8a8617fc2498580a3571fac40a51a98e561efa8d3c0a12241469605080daa34716e43cf51a18bfe467e2a185e8a33b1f945a3519b8e921f428ccc8cd11ed460e393849320e545fe39586050f7d45ce395913aa2d31844837514d8e56452630887bea27f0afc1465129858e1b72893c53d223b137c2ea510f8ad2232447050f3821e052a86ec5490bd142f638b87baa1271d1c3e848bf917e234c2ca506b88de12d282bc7f70ba93c4e35a87989a6f1fa43f9491f8f0a247a690c7a521b9279e01b917e92771ebc8a449318f52453236fc7a30dbd24ae1669198925319f489449278cee45a2492c42b227d1a5e33e869692471e3c88e49218f62415a48dc7a920d505160a28f129233101c69049178f5e279a489c7b1230524460258d3692171eb48b94707858a1c1a484c7a7224d241e39790f291e7167485e48ef8582424a17ec0f505f90f5e3d483d68d1719d4345412180720482352c6770d4909d601d827484ef00ec13b4273807609ca244c03d0911121601e8484890700f42414487807a121a059c037016502be01b80ae816300dc05840b5806e02d20a1c04b028505060258140827f012c09f412580720492065c0490195033e02480ce819b012406640d38092034a068c04901a10a4e0268292852b013414a4291809a0a42094c0390251))) (q (q (ReplayFast.packedGroup 6 0x149c1109270a86f22a40375435864a1c32a19c52101e2036aa18c12125b74b6c1e352ab86fe0f1a188c4db28550c1e18386f90621045e08b92aaa85f024c939c06724e550260138021003200b401792ad0d2a43eca048288a85b4ac4251542b82f64f72a14c4a327ae121aa13c6a9053d4df626a8494a5134df412848d98b7e4a2446c54258242431c128542382f603b41108256a843134c2e6541f812a02c2a0ec2c9011d506e30194198a8617baa0bc17b04ad4e8e0ad82b5027e0f144468832a517055c94593a2a82b0aec1e654138dee14a25c3c211170d504610b8256a81f024c06f80cca81b1b4c38e8760a8174fac70d540986e21deaa03c4cd096150161619098a807041c0a754018a8617aa4b2c96512c6023a9ffc82302514aee02792baa7fb0db485f53fb8032008404753f9802e007c04753eb871a1dea951c22927d520468ae92a280230044004881101614f1e08993c6a7ef135c28c85a30961474e027846d23a54fd603682e7252a09d4428885310162094057800902454fce1c68288871f04d41c7877aa7e307c49ba53ef88de349425893ed8e861aba04fc15f2521027604e809f0e194fae2d293dea7d3135c0b885a50b994ab626a92aca65f0adc99753e7908a09429f2c1f901954f8e0fc925ca5ab00e496a53e188da1a8c25053df82e22e1a9eec03f01e6023a9edc5170a461c329ecc4bd08da127c24193d790b222d29eac7470fad4f4e3249092a7a30c5c191870ca79f16440a053cd81664a5c60d53cb82060dfc09053c98106022c3908536a7430a9c9d053c782e216940a651bf84b601348df53c5821e45ba9e1c527096142060439080a7830a8c12d8276a77f15042e08584a77b055c08081fd25194eee29b93b98e421422842c0fd21094ede04b80caa76b326c3518caea7674ecc6b484611b014ece22b845b1ac94ec605090e8a7531c149d453af81aa02aa9d6c42b15114eae029810f21d2064c0a54ca1994e34c46c0838119414ea6187939306194e9e64a81631a3d42c6858829ea74b055c9d1c101027d4e861d483c0a71b04648745185a71a46146a4539f8702306a9cec16702be32c29cdc82502454e66021803f061d4e5e0729395812a02ba9c9c67d0d0649ba9c8c22106754e3e1c08b14994f4e3c653837b19314e3e1be837f1a694e3615782a91a594e2e01e803b1a792f8e12d8be2a7134e243fd52a39baa4a8a9c4cdd502514e1e01c803d19594e161cd934ea6bb13349ae53838ebe470a9c0ccaf0b22324a9bfcd6d01954df642087a1027d4d3e33e8683269d4dee83d8874a6f3147425953778d0e345a9bac15902814dce027804b19a54dc63ba867f0d0216cc2d8851909654dbe2b28b14a6db1bb42ed536b8cfa1a0c1618288a6d3345c2b18d1ea6cf14849385365992a19bc65853638c2a14fc2eb53618cfa1a048b98494a6bf19f4340857b09294d7633f86810b4612d29adc35d05921d829acc3af197d4d060209340a6af352465c837f1b1d4d5633e867f00f201dc36e53539a4636242308d76a6a305f404782c505820c2a9a7c2c105114d360af82a925ad4d2e6858d0306fe32529a4d3491a16118c683534988ca119c6b253479ba637742c88cdaa68b0d5c3b0534385920f329a0c109013643a299fc67d0cfe022c04486dca67b239c89983d4a67713643af933981fa14da99bc19f033600ca99ac26706ed4a860b892a0a66711bc24a45ab8b561dea998c2bb053d4cbe12f828487db0dcc16e83eca65b1a6c1619072a6571c9c247869aa6531cbc18747578eba1d5c386532780a6014412150ed8ef243b2992c4e70bd14c8e0168288a6431ad42ac531f881e1f02491c67712454c761028e7e8bbf1de42ef85e520aa0fca98dc13d1e494c660b78150a1db17c427890eca62f12bc2d750ab8cfe42aa98ac0e7069202bc8ae886ca6270d0c176531185860a32987c8810a1d4c3609b83b4924f1274493530b859a0f4a984c493213d4c1e24987270d360e742c3530582f64c0e07d8256a6030dc409583a08dab1c9c284907301ee1b5c36a808ea5ff0c44186827b05aa00ca97ec5430c06481297dc1a122294be62498586a5ef068497ac54923e548ae3d8922aa5e7044c8b752f1a5e22b742fb8adea5e317d42fd8ae8a5df1b6c00d808ea5db14dc36684b6a5d701ac03683c325b60492139c37f04e54ba60a78113822604443bd52e789c61d2c91c481d893e22a440e429d85ae0a743a28332a5cb00b410c91fca5c71acc36e52e186e60b741f852df82424b761e092db911a209a960c4bd08da048c960848290c71a8c14944a58d460a4c25288a910c53e7624a87271f394b664258290a5af039401b804b02024b5694487faa5a705e40769116a5a31d643a9870ca59f0e6c09a52b1915220d2426d2b110992046241889f102145c626c9170a59b03dc29b52cb827e003c14852c9a582048a963c4cf096d468627391a0a58b1d24961c43d0fad48e63979238a583227c41452bf811a021429b52bd8d6e121295dc4c10ffd4ae637b870b06114ade27b85050e194ad60b181010b22050a959c5750ef521268988848a563212c14952af9046205a956c69509294aae08a877aa553040409152a784c60a2294ec06700da12ec94e52a580d6019c036827310aa209c40792a382420024057529580d6019c005800f2529) (ReplayFast.packedGroup 6 0x518c058933b0a6e382c799874d07d53336406887103563d042618f4502f612f47a18057098a3d2c033806d0976147499d85371e661d34a0f8e0b07d74f741648f3b08c60d3a0d5c06b00ce06ac7a184bf1e8a0fac7828ccd0aaa15fc76281030246209440684ff283e382a666c4bb03563d0c2608f4b07d63c1425f8f4500d6019c0368ccd19964ccc78c817b01f61e5479d84ff1c1613ec04a80b1101622240ef810b026a0de494e839f078e1de4226857b04ae088c79f53f5804a1252999c4ff048a0fac27d81dca55b079c9db529d8afe4ab41ca84710ef54a6e378870106110fae27983ea8a2b01ac03393f487d70fac2aa81ab1e8612fc7a285750afe3b1428a8f2909823d2c035806d0b961e5479d837f0252209c44683c708c611342328f331e7e3c6407e821504ad49f63368f188a2b06ac7a184c11e9613fc34a8e0b09823d2c161806b00ce3334665877b04c64a9c143837905c204a4412880d01690fae0d58f4309823d2c25f8f4500ce13f41f584ff0d2a0b0c9568e0b004a00bc01884fb050e0b847ce80b51016222428a4f9d82f603ec88b459f8cce3d222bdc5b70b990fae79484bb09fe13ec1f58495004a00bc70581ab1e8613047a584bf1e8a0114035806700da12ec2bd880b111214540bd80fb035e023c7628795058e3cec799837f253114562608f4b097e3d14035806d1e3207840bb813506f21e5479d8465078d0fae0d58f4309f63d1c25f8f45091e0fac479865f1e910fae0d58f4309f613fc25f8f450976333466581170ef6145424781ab1e8613ec2608f4b097e3d1402284bb199a332c1f5859f2676147c7ce9065014e09a42e680750065167e24784ff1c163ca40228f3305ce4a7412c825b1e5e015499b43eb891e06ac7a184fb28aa3d1c27f8e0b1e5213047a583eb26763ccc18382e725e10fae27f8e0b00ce12ec6668ccb0a16147c2908f9d1cb2029c1f5929b24e915ee6668ccb016a511c1738e5927a23cca28ac5b70b9a05dc93e41ab8976333466585150af6155499984fb09e613f47a3946d1e0a518476285611e8a167c0d58698a4fb05ec0f041ab88de015c022946f0e1a1dec08b81aa8b3f4ccc2cf927d0d3151b625d80670af6155427f8e0b012a02c44038d6d28c6432c28a84fd266651ae36586988af711bc2bd8f4b098e3d149fb8f4909f61a7632f8f468af715ec27f8e0a8af712ec2bd8f050a2a3ca4033806d012a02c4405880710ba35b4a3190cb0d3a1aa4797825b0525518e28585190a3a3d24a358e58a10b0b1c842457b8af6518476240a98152029c3865461897611bc6658ccd0a2a51847a284c71e9613f4a37810900ae011427994728af315e43bd5461821211bc02b80450afe05dc99985cd026a13cc27e859f0d321deca37836f28c21c322bdc57b09f63d1a2bdc4ff1c1651b47a584c71e8a15ec28a8f2900ae0114035806700da12eca318f1902f651d442d94771016208c0918129001e0dfc79d870721523ccc79793f50d720a4aa3bd44701623964048851d0426036aa3ac06b00ce12ec8ae8dd5024604a4004837f015e3cec17387071e65518ea368f4b098e3d1423793f728c515ee23793f71e92145479480fd01f63ccc78c82e7252a4a742bd86611e8d51b6279846f00ae011425d8ccd199651bca3684fd28e71c34053947185ae00caa37c6a70a3612caa36cccd1996045aa31c6611e915026033806d0976025c14980cf0d3a142c25945c386de00ca28ac4ff08de015c02284bb199a332c27e84fb0a2a13cc9568f4b098e3d142e191dd2196167c3bd8263281200cc085811703bd502625d8ccd1996502472c80f101461c3439c8536a813332c66680c72812029c3a2870ca8130b6c05545c388de14549568f4b098e3d149fb8f49097613fc7058057008a019c6668ccb0a16146c28e8f9d1cb209842e1946f0065170e6668ccb022e51b228ac4bb08de13f427f8e0b008a333466585550b8651c428a84930a5a50247a584c71e8a15fca318ec4a8130b0ca0486dca8e312ec86585c308de13f402b8045199a332c279849328123d2c2638f452566098c019837121924a9c8bc92bea81311bc02b804505861a9c3868261281200ca2e1c4bb09fa13fc6668ccb005251c48ee90cb28e60b5418680fd057e4fe42e18f45098e3d2c27986a70e1951ce02284bb2196124c14390b7257e0b0c8bc547189fe382c0338ccd1996142c28d85190a3a14543868f491cb251be053946d9e0a080493a546b84020332a34c0fb03c1518e02b806b00ce3334665850b0a36147428a870d1cb209840499463103e519e6b680cea8cb02f40195463a522048c78280ff28c3029c019545f808613ec07d8f41098a12f47a594051e85517639e84e328b71c84386516d82da45b28f8c7b123e151663a4843d0fa542be8e090af28af06740cc90e88b5f1a0433f87750b5e0ce626584b286630ce43808330a8ab1c943e254538d0219f424a545181da4692a27c5490c7e17a2a26c5ef042e17a27efc2711fbd437632090dca517040494552a982ae4aa25fac68717e9512e95985cc894b036c28584a4a7db12c49f684b4a88f024ca234e2381be388a831c72720c5512615e8798a88f037c05851bda37a20caa22c8250241510e2628800a883096c148543f804200640bb943d89ae023aa1dc4cd011d4d9e1199366a873)) (q (ReplayFast.packedGroup 6 0x9ec8a34e9583da3a52a66c2cf120d1da621c8768a98b17d4a6254cb8e821ab28b2c7eb02ae4592a64c7492587193496154c7808a010c34d54c58c2e449aa61c073006548ee2a891f2a2df0b3c91d916f24e2530612f830aa3df06848f748eb8cee1cd426f88eaa97f1dcc3ba945c8b57015c7f385ab023152f6381877a8dbf0dac3bf86dea1c719f487154bb86da4644480476b8b861dea375c6eb0ed60f4a36fc53b0dbd52e63438484a96f00fc02081d8a96b17e4918547f8bf251fa480c36d1201488e3c9922287df10dc1f754b384d649a2a58c1f91d711b7e3c986dea95f015402b86b2a95b1c2c18554ab8c62449aa4cc53d293115be01c803d0add52a60c294888fe321843f85247a27a491a137c02f006209ba43dc8cd10f551c616d9470a333466434854a78f520dac84187930d75529633b873511d5528e2a4877aa9431bb41eb549f8dda0f62a4ec8930bb61ba48ba549b8f522384473917522661bac1ed4513893a144c491549989be176aa4bcfd91d1a081c7935495a4e20772a3ed47d0359524e021803f060d524601781aca91f045c0d650a194ea0fe452e4fa78e42428274ecfa71d3a07b479b548d9f523d8c0fe8f149e3b09ec1874e839d06081c78e4f3d9e42081c7434ea59cfe3c641038fba9d133a2479182071fad39f673e8f4903ea396273ec1f103da3aa272bce571f623c5c1038e7c9caf3a9479e81f51cad522e75f8ed7040e391a702ce1d1bde081c70254898a7a18c426f85dc8a0f07d472a44f989f2141c386523f887248faa43c80511e1419e393907320ce1a62a42c177026912b602b84ad00653f7e2018fdea8f70afca3d54839d42143480e5481858e0d82a3fc53d0bb509060298051048124be07e836088ef11dc2a945ed925e1c2c2f6516f8666448419d50c1a18245bc2db547d8056154aa3dc0ef06c1419e13f9066a8f30b6421b83f2966f2cdc211841f16a52cde5c58427166d51de083814c8d1b1c5c3be868ca8eb51cc99b85eb0bda15442788032a8e7153c27785e8a8df139c062946d8e5e1422a31d2e123820a1a3fcc3f70e2251843fc930aa8c309c41669312a8bf0b3c391870ca653133c258526f8e5e4ca4937830ca6170d9c1fe930aa5df1b6497754458cfe1dea0d4c7b10351348633b8d2091b3058c46c51d3897a474a9e6c2a327990e3e0ba838ea84f132c2e652df82c24b7a289c6310a2546463d89190a32b015c8ca529d882a4a729fec7b127f94f9604b93e4a5af056496b46e78c661b9a494c6f312514cae1b5932a9e8705747a141ab82c206aa8b6c05322d94f2e0b093caa7c313149f053ef89924fba9e7c15d279d4e7e151939ea6b71c8c9ad52d382be048a93ac0df24e949ce16492d290c70aa44314273855a09ca92bc7dd24ad0da6309836884bb19ec12e48038cf6200a07ac0f524e51a9e26786a6a813133ca3753f3882e1f029d4c2c127e54dfe15e942698370a8c60d52cf8de64ea2947c175259d248e39a8922a4ef132c947521b81be49da607c2bf181d18ee31d921a9223055c48848f388e223ca17ec2c505f94d7e071834f26fe21aa8eec4d326bd1bd626491dc88e7132c23945d38dea174a865c4c9219542de02190b6a6671d2c06c833aa6570b3421683d29d4b07b40f88ea48b870dc42e15147a1d645040cc83f09277031433e84e712761424386819b033e123c8a3523d86ae48f2976c25504a6023a94ec283120e4cac16a82d100660dc409583a4a52b139c30385eca4fb44f41ec5155858a4552939c2bf05f60d827a5c2bf05093d1e2658519096d3d0e2c8810502853d063a592709c1741cc1434ccd85521a1c12d82748d4f1aa4259469d81e2148411691a48b3f05a43ff447d8e021c2c2944311a52a4a920d5c37f0251017618881ab1e8213147a584c31e8a017478284bd1e8612ec23e81b51e32167c2d185e1096e194c32886a7045e1f4a23ec1ab1e8213147a584c31e8a0c4425e8f4309763d1c837847d0d3a03ec93e469da67614dc9dd8759118211ca23ec05701ee14dc97685050b8e4bba188c1ab1e8212f47a185191e920c443338f18862306ac7a084bd1e8614647a4805d1e0a197c0da8f4680bb06ac7a084c31e8a12f47a184c51e9612ec02e8ec506220fac7a4847d038e1a7223ecf19097606ac7a084c51e9612f47a184c31e8a0c442cf83eb8a32168c976405d80ba0c46035806701fa03ec07b80f11e663c647058e5903ce50bc421806188ce094202ec06706223c6402e8825101a507c3368e0b0a063d1a02ec3111e3206ac7a0809f0aca3d1c02e85031c1501760d58f41098a3d2c1888f1926663ca4161810300d604841bc809f08fa12f47a1806700c2017403684bb012a507c939880b102a21b43f6946304b24cec29b82851e661d34170835188ce0d42188c1ab1e82130c7a2817b07d63d1c1888e59199a2094a2f93331e510c460d58f4109863d140bd84bd1e86015c2628f4b00ce12ec04b929d011e0c440218e0b1e524ccc9eec825101a02c2999c1ab1e82130c7a284c51e9601ac9e587951e754a7608181ab1e8212f47a184c51e9601ac16182c9057a3ca479d8f2f06fe096ca22809700c2017442f88190fde11aca0443eb83563d042618f4502f6040c25e8f4300ae13147a5806b00ce01b425d85650246207c4128d6d10e220346668e59012e) (q (ReplayFast.packedGroup 6 0x48aea74922aabaf0394aeac15f04a1456626b9158aba7132c04755d18fb22f0aae7c7d9176557363f38c32ab971f9c61e546b8e5251aaae4c5c10f2d0e661cc83ccab8f1b6436d808ea8271bc4a0953258a924c92ae2c5492b65569627595a4ab871d1c2718528ab8318448e849b7936e26ecadfc7e5135d26deade89b70fce26baadec61129e556ee3a094aeab733f643518fceab6f1b34356540580865012092c125001e09daadac61f0c323042ad9c05300ae16da8d5d1ab019956c63f28b78ab5f2a143f28ab0938f271c4e4808eab5b16940a754a1875e0a5290bc107242d50ee02b943aa2d70ac48b5508ba942422a1dbc42b076d56ae78a84631e2d56a60f38eaaab4f150c301917cab4b1d1c29446018e3e1802a5ec4cb09691dae3d7870309e21daa2f8c7af297a17c2ad1c7890f9956862f287d0a3cf14f48f345d98c621762acfc0bb0a11567649a959ba18a490a377c6750f520b3437755498c7e5522accc2c3050d565e1b982dd07e53a9e7538fb503da3cfaacac09b0065564e970926ca9471ebca515591808601041d14cb79a7632da5f1c04d17c51db60c292350eda175a2eec53f030a1772ac7c40115b148f6391923ca8a3084ca284beb8c4a2faaac6c2ef01ce0bb2ac5c2ad0d1949462dd9250a1bb139c30390dcab1318c451eca3d0bf246baa8cc7932a31561e3c687ccab0b17d491850d9832e47ca35dc7a506d61aec86c45978a7616ec2cb55838c0e194a2cbc7a906d604f43c985968a271e3c289558186d6484aabfc15f284955f639f8fa6aaf71d6c3864b998e4244225bbcb770c222e643df55798e761a5aabbc60720c955d626684b4a2fb13ac32185e8a26f147c38646978e3a1b4ca06917d0d2e44dc3cc548f8152523aab9c0f906c155c6013814caadf02840d6556d82621622a0ec4d9283955ae323910c97331c7c5cc55698c9e424a5cdc19722292dde5cd87e516ed559e1348376aacb0d943c386fca87b05eca1e54d98a8217042d84b9997321f9c5bb4be385462f8a965c82f10ba4b2a8dbc0930195090612294d90482114c233901508ca40ac22f9031058a1f7c3f2866f207e05f426b80fd011e4b148db8a52a9b3114c233901508ca40ac16287df049a19bca6c903f09ae03f48cd8964aac7134c022805101de4552ab0c5a10ef553662298465205605f4337903e9243248430494d887df0b640ca83eeaabf1c84a3c877722824422aaec1330749547e90a840904e2547c499555b97a649145de5559881a04cc90055578a7e18a488e5555a18e04a2aa9c4170f85554608092d4aa7f0ffc1fd8b0ca6b70d749ad484d85462132884c7b1221152e626294b8a1471ebc8514fa78f5e3e9a9f2c0e327c9490e38c9242a4e7014493953a984c64ea2490c60908260684a9f8920894b0aa425251bf807646fa450c719248609c4450554f8e421d828fbc60f23ed55361508292aa9714f42fc936caa931524a8355478e32436aa90c71b2a4153f61fe8af6a14f1f4485387d4a98f10ac1ed47258e4a531aa49d4930f5e181ca7e554581b241f2aa1c1130295550688194c4a6db10ac9b65279820249e2a9fc6f70f8954f630c8c28a43304cc90c5241912243c4920539184464e429a2c7230e7e4d12a9dc73f0ec154e63019400a48349042ee55378dfe142283bd5270c5e41daa9ac47b0b0d54ae3a5952aaa5f54bc5855533a19616caa78c60329e154c6167873f06ae0ccaa97c41515ad54b639f8334909b096c4268276aa57036419a513b8e3e44eaa94c41716112ede25785b68c6b18d45db55278e6e18bc3e655258dee1bfc3b0551d8e8a1abaa75d4eb29ad06a62f381a8a93b0084a8e536d86d61e9c0c290c3293a4db2a91c7230ec144ae89583d2aa431004897912ba2561eeaa85c7392a1554663169518a9fb53f449d523b82a643fc91d551f90ee0e12a8ec075026912ae2558478a6b70b0494d935aa44324cc496917522064882a8dc11302a5542e38e950aa61b0ee4986536da6da0f6aa8cc42b06d61ea429e81852186177498fc6ed0dd21aec48d50c388560dac0c2949a881f103c86186f9263d1bbe38c86eeaa2f20848b1551586ce0e22a89c27124861a263448388a6f70d9c166827107b24dec1c451db8c72476a8e6c4132399544620b87c4aa1f41ec478550b8d921d8282dc73f0f5e1c84a384939830a17e482d889722661fdc49c950aaa1b1f4c3ea87470ca5542e3dd86e128fd5426380830caa0f181c99255058e3a41caa81c723061554062478478a9ff067c27885f0a9fb1c04882546f8c0e51baa7dd07b246953e607680daa9eb5164a7a54f1832e53c2a75c6ff29d553de31f910ca9eb538485394d6a9e71c7c3df54f18c82063aa77c609289d0e461c8877aa9db17a40e085f0a9d7152431f85f0a89f513c37f94d6a9d3010c02083a4a8ef05aca3b54e781b20cc2a72c62f224d1bae3d488910dd5538e3d7873f214541de83b911ca8bf14d485451098e7e44222dac73f28bd133e26785b4a9c318fc3ea54df8f5a1d2485154dd8c86424aa6dc72b27e553660d09054a9af18fc3e846eb8dd61bf287cc64d21f1535632394d3832e4a52a68c42107ad51c6273860723e6447c2a7855128e21c32a67d13d24611da61b6840d0ed124c61ab82cf2209241e26f8185084218c4498427b882a0db416990af120e) (ReplayFast.packedGroup 6 0x4d0462b82e701264c52857c09703f257dc9af49bf820e26fa653cc331b020efc1dd83790cfa1a0c1d78ccb215e26fc044816b0512329a857c3791866360433e8683020e329c9b582891b6202343518d9d2c461e724dfc14b03c6089c10d823119de344464180e1276e26666b6884104a11f1e0298055276902e6619867d0de602e4857802100ea264c4cc8ca1026a1f1c52b840907fe58fc4df50af817242ba9d7cdc9174253f459950afa15e41d49d789ed161a2b641fe963116f94ebe9d78997157a0fe4b188b02a75f100c1fb897d2c622b2a857d359215e294c59983f72c622e82857c405080e0fec4cb90aea6b358dc5ec40b998661c143bb867d0de619fc341839f074202e4525959920ea2f64a32830d247a57a2667ccc319be1a8c6694a4b98661e6205cc67f18661ddc1cf908d0df61c1433e8683017201e403b8051050e0cd41ab91290f3102e6619877707421c1452583f101720fecb24964b247a1f8c5cf40b98eee1c1452583f10cfe30cc1cf908d0df602e45d090752c9e4ecc19a8333043e10fa05cca4b18661ddc1d0839f0de60fe405c90750f8a593c0e393b2817330cc3bb9591260243a433f839f211a0e8438187050de62bdc05c8fad061a4ebc18f92171b0635541d78cce965b4d646824a4b98661ddcac883a1021243a433f839f211a028437d870528ae064c21f833a94931c1433f8a4b1492584c61d8bd3165a0fecb36840516ee42bca2b8900965b19fc5e98a49149630cc3bb867d0d0636046c983bb165a0e7c1d0908d1aa20ebc6659217020e089c10d82312766303c7d6566fa42e4ed2b36c67f1492292c1fc963116ed59ae1dd966984e234c2ae5c21f26914ed666583af1aa13c4e6198f12a0db022c04683cc996f4ed465c4c33ab9630cc9b08c33196e41b2b32c7770de6105cb329510acc7598c68d5667898212fc6f05665838e0e92b31cd050d4634aab30c22f0675572e65b92552b961e5ab2fc4c5098e370ab12cd3d2782355a1ccc1750731585633f86832661580e6e086871a7d573662d8c5f0ac6310a9f9c1a328f130ce65b8c330df61bcc3b082c51c364fcc61995cd2b97595cae555cd996e1e5aae5ccb70de61bec3b0917101fa006c8aa4c338d0619f461982c1050e41d492ad2552b96580a9b4c2c5125d48469b48c94986758546199211058a32dc37987e52b9a30f2b0acc330fce4842ae6d3f31c3548461628cb717ae386c37987e127e62f62619ccb70cfa1bcc33f8c33179a2f4c5eb86b71a9235f43f08bd920ea1efc56c85032c2930ce65b95cd08ce19f43f38c3326ee484437987c1039a1efaae6c67d1afa5894ae65377a6ee34aa0d2c45d08be341a0d1c1a30349597609580d521d106960d290e8ac7f1c143bb86f307e206dcb1f560bac1635d2af8cc332be22cc2b18c7050eee58c2b2cc41f13794e0e33e867f270532de33f868305920a7c37d87050cfa32dc199938389b24e0a65bc7950cfe1a0c164829f0df61dd438287772cb21b643af833501e2596cb2e952b046e08c41158f8f196d5976b2c86d90f2a0b2438286fb0cfe1a0c14f875f066a03c48e29371087e367c379965d07c21f0400d9456a38b05bc9fd91c4acbb596416487050df61d7c33f8683053e0cd407887952cb614b43ba87770cb232de2f88cb71a4e37763378ddcacb7087c84756598cfe19f48b891c2ac8b5914683565793e259563f28a56ab971f94ae556539ab619bc682550fa486543c9855647ac8e5902b28c97d12fe571ab27c67d0d0657cab26cd0705ca344291bd15d246d37266e4840908022c0aa32c9f100821c143bb86830d024d041f88b7d08022b640959464ac9700fc382877726820fc4b2480b9025643a2857c6fb0e061ddc3798b03133242bc55e564987f6101c565564788ce59163378d74ac87252c4be56419892341c1738d02a9871a0c340807b298558fe187897f12fa515ab1ec287072e0c32b1dccbd18de07b467056398eea1c143bb86f30d061a0418581cf017206f48355637961a27b437d87030eee1bcca9f840916fa42bc56c56358eee106c0e283a2ac672bdc5d083f917b158c6a2b83f0ac5f02140448256abdf05b4af7562d9aca34c41738c52ac570ab41588d2eac5311ec2c24ca99a72360c1bf8ca8ac4f543c34545d989be1762b12cd2f0d0e35ba8afc67d0d06010c15f915f050d588e33f86810b4e12d2b10c0f92bdd587e69686871aad5876a2b83f2ac3715fcafc56198fca27c29bbd3771a05585e0e181af1f5958561738c66ac271bcc3e0561184e22bda8dfc0e7237d567e38186f32b3d583e26d92e2abf71a0c34095faac1b0d9c1ff8384ac1732742b18d6eac131bcc0e481cb0f89581e4de897d132e0fe41a195ecac0b09c456c56038fc22f62b00c7750eee1dc410d8215232557fe33e867f2bfb021c04286dcabf74cdc88f55f989a6514aafbc67d0cfe2f3435b8bd2984b185461255f5837204b40e78faca7674ecc6888d0b08aa341a17cc67d0d060be4af9c2bf050d57c61388af4abdf086c12b55ed86ce1e14166827122c6354c1c255eb80124b4aaf4c79b09b644a29d8c10f2761579e33e867f057a4722af2c4db0db947268e486dcabc7360c6b584611a25578633e867f010a14c436e55df86fa0dfc7f755dd89ae14daaedc35b2a7557665da87e3181553a637c87010ec1))))) (q (q (q (ReplayFast.packedGroup 6 0x43328abc0e121c30c7c64250b18882119468b506b8976597c26096231b8111061dc8cc718660ebc6688cad1a7a0dfc12d8161270e0a9c147804d1e26006401080ff02da048440f8825104e212c429888d052658941e384411002421435c8dca998f1ddc17c83a1272530ce6568161054e34f412d837f0522212c44283c294cb0de49c98d3d06fe331a52fc1af020e2992220c2a7186634f412d84631ade11942208d171096297c1488cd1075205b4b108db48883119468b8441190a037c62d8459194d3c4e1d783a919a236d40b6821b0295331e1bd8cad038a3662220c4651a2e22146198d3d00c60a9c18f8db5075211041e18d9906fe07146564c33986635bc07480e708aa345c62d8ca783923662619c2f908b23662007c00f075e0a9c1e2400f875e22143d0884b14be003c09f8b9783e207b40f28dc7190a2cb634e8cf0959719fc341829f211a585433982a11a7a36146b782e7155711841a44a77a32a3702532c0531f59297e15383af0521292e0c990e8937f1f5c4ccc7cb017125fe07080e918f5258e02096168f8f585483543bdabce1e620d1cca703ca079c63640b9949602e420e81a3066e26643828777077a27b4544842b2c3a2df21dec0b9083a1bec38281a306760cdc4df899918661ddc212840f12c629941f983bb2762331c1d88d4c866f1bec38283bc834726fc05c841d0df61c1419b81a3077b014402a833a866f1bec382867f211a4e4c19941a3834626fc19b9359133202e4382867d0de619fc341897f07520ef469a8d5121621f1a1dec9bf161a29dc05c841d034630cc37d87050de6106c52f833306160ef40e78f1326ad25fe0d18337137e4d6453b8c331b02106c4bf835713f525fe38286f322ad0cde05c899914ee2aac20e89bf034630cc37d87050cfe107c5818ba1080a0eec6c0897f14be0ccc19b8d65211a113cb1c82191a152aaeb2c89ec94ef02e420e87050eee43824dfc0b9083a1bec382867f137e4234199964f14bf0d5c59649bf949630cc3bb83a32b22266405c841d0df61c14199833b00a24524489812b21d2035420793ad16f9103e212841f14ed068e4cc80b9083a30cc37d87050eee19f434190750346297c20f840f2b2227c43cc83bd2b320ccc19d83a3137e03bc8ad440f8d0641d433e828b017226640d18a5f083e2aaa0d1d075133202e420e8c330eee19f4341840f05162b2c21281a3241a0e745324acb8d0641d433e80b9083a103c1458999155730cc3e387990d6a489252fc0b914be11345be4a5f933202e420e8c330df61c145be842508a6114453b8d0b1aca19cc19d8d4d04320ec4663497f959619f45cb8c330d060a2cb348b0283471c143bb80b9083a0fcc4cc8c33084a2aacb35897f14be25f40d14aab8cfa29041ce8aaaa44b34c46a483a9077a34b28adc7990f3605dcae349999332456c5b540b9817248944cc8b6aa44b02e48adc7e51695364e37980fb25dd02e605c8b2d18661d7c3cc4b2d986627ee33e867f2bd21e62339c67f0d060ae414f439da44a01541ce455b965a342a1cec6fb0e0a10dc8ad9224817330cc37d87051e26364c339843f0172292c4fd40b98df61c1405c8a4b066902e605c86730eee30cc2ad920d161a0e747898d93087e1c1437d8d9f2cb919ce2ad80b90ce6103458646738fca19ca912c77727e54836ac88996873b30cc3bb839d074541ae1de8798994f32fc0fc8c7294970ef4525491f8afa17321cec7050df6367c3ba87770cfe1a0c340839c8ce726642ad8b3314a61c1437d8d9f01721dd43bb867f0d061a042068673073b42341ce8335066610fc06a8231045641aa339c0b91332156c599840d082a2f6452987050df6367c6198777074658d40e781b90256578c7d690e901aa10fa2adc999017230cc33e868306f2329c2ad8c3517b22e84208828b2cd62bda2adca4b194e02e435a8d930e0a1bec1de833506f24dac35a87810f460d941fa8c330ce619f433f879b241a10dc208922517a62f3456c87c70f221c5c92188a12a2634b448f88b1075e20144998cc10f7605c40a8855b0b822ed2912cc330f360de49b583bb26920724076817b0fc658b4b288af4a41b30cc21f95cb16f9452602086830d02028408480329b271bec3828333077a36fa654c1850c3617dc9064ca7879e0de438286fb1b3e266405c8c330de619fc20d8d93194e0eec5e989ed22920c2cb1c81cf26ae32a41de843f04620cd28a4c6fb0e0a19f433f86830d0242349b58289066a0ccc6b0808d24c210fc1d784b30462333a6c9c6b513321bec379876124a9329e38286fb1b3e30cc3798d831b1e10fc9b583bd06160cd401f82312c71320e166912a949341ec48f49fbab960cd24dfd5ff290126663799148877b19fc34182bd053d02e652480b9077a364a3e3cb0d2c0a2f321decc331b021f1c1de899913f658c24cccc33133236043e389972c6126663bb870507e236043e3867f2b220e7c1d081a3211a59ba1decc331b021f1c3bb89bf1996329c1de95910742485c08381e3043608c48748d11190602440b280e11332032a1dec3bd137e332c6538b0ca15f05849124ca79866360421f821b08ca34424dfcc331b0219fc34183af1aa2512414f43bd986636043e3867f0d060eec1de83bf194e354414f832b0632423404482bd190635a469a8ca11b6226fc66590af19de) (ReplayFast.packedGroup 6 0x2114423888910e2089469e8cc71ade0ac45328379078d29960098d850236331c6b782b10cfa1a0c24cc28b05c20d22112c8451112058415692aa813707dc0f98dc70d3a3212009c09b1ade089468b80e90932004c8ae84b5037e29dc62d44b58cda371224dc50b093d0bf6185841a844b126438186f30362084e0da8508813712640098dd50cfa1a0c1098c5b007e026c60781bd1a7a36641c081b11a2e057c09080ff020243a40298cd084271264009915d14ca084c6428093015e0b84b278d3d05d6366425a8a65002645741098c85012602bc170964f1a7a4e0c6e582af09362cb46ea80390df61c140af81210202334483587ff102e46dc7a182fd0675084e24d84990026375402880a10426345c0af812101fe04048748cd100fa08940a54a658932039406f8d17190a084e0bc8213227112d60d98d1689370de484a44998932004c8ae8cf10936316c0818dd50242018ca0f449980264574678849b18b6126425a8d6e8933039c24c9394896b12d468b837902f2230a25accf10936316c08180131baa45740af9397024212641bc90b0893733c40818b2d002637546538d1702be04841bc934f1a7a126c54782ab055e299224dc67f0d0212ec033849b0f2a372c83584c119a212d46e0883109662064285851d27c6321224dc0f7007e370cb2f849b097e372c0b78dc105924262596c04d1659329e8668d6f21c2329c08180131baa04841bc8381269e34f2870c17901ee00fc009884f02c6055c6e18cd109ae42a48b68d57058234f40e48d9905ca4e7a866c03f0206004c6ea82c5219a04840b181571b86334426b916ca19b1a0c33e8c0f1a7a0e046534a8f99e2040c0098dd51a2e057c0908379151e42c66b79095858a4e0c70d4a8f9a2e057c678803901d21ffc40b8a8f255a3212596d6151aad2a3e01c8d1702be03a4678803f02361dd43bb86830d02014404c803302324d9c6e381eb08ce444a53bc0b5093319f434182e105ce49ac69e42fd83c643340f38cd1238e33c2154c3810241004eb0a8d5705fa33440ab82a90072013441684b50ff6037424c8c5b105a0bf425a8cd11aae216c45a8a7709ae132c26c8dc31b82372c2c888630d46004c2514a77807e355c17e8cd102ae0aa401c804d105a12d43fd810102361dd43bb87710cfe29dc6e19371232a370495a93cf076236d48668d6f01d2038c68b8c8500a202640d8938c94ef355c17e8cd102ae0aa401c804d105a12d43fd811b0eea05f453b858b0b9a140c2c34a7782fa04040ab89110286078c1d88db5219a4d5c6b744b599a219fc34084bb09361e546e584c11b8212cc25a85190a3a162c6e38c85040e244224dc4bb0eee1dc433f8a771b8512666ab82fd19a2055c154804d00721ddc3b8867f09361264045817d02f2370c68b80e50ff629de25f937114ed126e40a80dd01e203ec6428d1703da46da24ccd5705fa33440ab82a90202013401c86fb0e0a42546b783332162321407387fb097620b43bb87710cfe2cb40a0858b22b646546e38dc1046e126c24c8521151d2cb6073886d165a371c0fe81f119e2345c0d98d9905d211741a450b181ce20548db8207165a371a84ac2fd19a2205484a8c8501be42c48db5095a30e355c17e8cd1105a0ec49d281fb041233c434e8dc685fb47646da92611ade0bf462d91c521c10bf640a91d91b6a49846b79157010203f4162816f00a6355c42d811b0eee19f43418c0f1a7a425412d82a305fa0a4cae38dcb0d46132c6e051c5902a47646da92611ade455c25d816f1aae013401c80df236e078c0a885c51b86058c906515781fa0b140b78053238a023c0f1821b046200fc68b8c8518b6455c8db52618df61c1419e833501e205bc8ec8db50e0a1bec19e833504624d646ab82a5009a21b401c935f1a2e057c93087faa6bf05bc8ec8db50e0a1bec19e83350462095a9acc0dd26af03a412b8d16a4c30cf40b780530cfa19fc25d906b1b960b248e18795238a023c3a6821b008600fc1a69647069d489637d87d0a3b3476437d8705083a0cca8ecc41d0df647643e980b8a3b31f2c8ec8dc6a41b0aa43fd51d982de0b149c1917101fa1e5c9fd95ac85530a941548a6594ca35ba596c1e3165a095c64281ed1a2d2cb60f182571a2e0794596515b8b1619fc340858f0b26370caba8dc0a19b4384858c1e303da499c68b4f43858a19fc341829e9e27013415487fa94cb4e0c6e5444187720f0e3cc82918cfa19fc26c90b080070a9c026867d0d06110402090cd1e26456c9068d1701f205cc53291d907863344442888b0f42212c148800304b6200469e82bf181e316c06f8c8500a245248ac808f19e2370c2658f431b8148362208f1322b64334153804d0cfa1a0c23283c5110a222c42582910006096c4008d3d01ca303c62d51d9888205ac0298f1322b6010415380f914ca0f0c84288851b96212c148829704b61a8c69e8dc1057e574a8adc041077205940ad8d1719a203e4029915b13f53c4e866844100820a9c02687030e0a19f434183af075233446da8053020e485c8748f1303c608c411380ab1a2e32146788c0f02ca455c9db938b23b143361dc8799097630ce33e867f216111061dc867d0cfe331c61983af19a2110425d906b1b9642c63af912888830ee46638c33075236d42208d1722ae42c46568d3d06fe05849c382a7009a)) (q (ReplayFast.packedGroup 6 0x1dc50e8a1f259e0a244c6861712e609c46a2483bac3619fc86587750b6613ec37d8703035e17bc32886530b7f088c3e944c98cfe142c8658d1b0a1a349c26884ff1892511c405882328a6155427d8775099232542c181d925524a8c65f44c991b613fc26894530aaa0114b0d8d1f097e132465f859102ba16fa264c12d0262031c02993ab1f590336001867f019a20ec68d90cb099213ec27f85191a4631246939275040e32fcb11865d1a3d20ee00184ff10762fec62e483b89a2514c27f84fb018e011433f8d251076015c3ba87770ee23eb409685832c46464a41dc775035e03462e08582819f064452540cd8006301c0688bfb09fe012463384c1019a314407182b3019e20ec108c16d021e08440a5483b89a2514c2aa84ff188a06bc621882f82ae5542067c0e309a2514c2aa84ff008a311c0678c4503f24f8c40b8823105e306a067cc47012e0acc07184c101f60124063805322da05b47d680ff020e310c96a816118a642a41608c4f189a096c06788630b3f218440d40cd89fe1344a298555018e01142cf8c47012e316c6428063019a205c411882f183631140298fad0e0e041c6298161188517462e885931075167e27f84fb092e1bec38187750b3e51341088217042a14a463187d71571321626894530aaa13fc0638045188e316c04b80d3102e208c4178c1b188a014c7d680ff020e048c6214c5b81f607fc0fc8c592bde31122cfc4fb09a2514c07d8c5a81a3135406880df01c613fc6198c5081a319f4340937d0b3e202c40b944709f603ec27f80cf01a2025c0f18c4718b71dd412b81af02f6160a2cfc04918b6078c93a81e3105e208c340867d26fa155437d87030eea13ec27f944d0b3e14b46428c471836311410d821d0fae31644cc8c6298374aa40828c43279e306a642c6fb0422085c63187d11571316e33e868126fa03ec847900504ad167e41186810cfa4df42aa84d50cfe1b748e182a10586314c626803b0356167c6218c1bac36317a2cfc4bf0b3d301e27f8c4917f7024c06f80b128ce201a5eec4010f752e5e14f918492c704b44b14b878b4a194a596c3ab27452b2e6f18dd10b26336255cc0b90eea19fc86585b71a762f724b3d34712ce16342c78cd292cf373c2c98cd690df05b45c3440b80a6043c0034337a42e16ca007d27b015d000e0018cad0816370c00781c70cde345a007c003195a0cdc083800f081629944b3433799a2102c6e1886f1b8a000c656889b066d29963ba84b580a6015c2d9440b94ca345c007840b0b4a334443784b494cb003c20585a519a221bc0018cad11371c0c379889a92cf0104acf90e88f8f2fec60385f5184d003e4b38003195a05dc00743378cd6345a007c003195a0cdca3b8cd110de01043e395fb223e01e40dc81b7035e17346cc8c5b1a2e04cc0078b97259e25323e3c40b26ba37043e38d57000632b419b947719a221bc6e286fb0e0a1bcc33f8a7714ca1efc51586a31b962a3e9aa875f1b3d28ae51585f7148d29de26b85cc94cb000c656812d000632b419b947719a221bc6e2840b0cda345ca11896292cf000c656833728ee334443787030de6259c44d8d1692cf000c656833728ee334443789671b8521be0018cad0376071c6788d17172e21ba19bc003195a0cdc444c16b28050cde6688337111233c24b3c66b1b890cde2058003195a01040848193045e0cdc8744889800632b438186f31112071c44dc1c30a112236028921c9113345c0f184b510df05640828003195a074c0e88d9918b60254072800f272e202c407880722ba214443988371086062412883f708ae2b2c6c28d57270a306c69e485f820e43a2422c3c5104f217c44544418de61efa205c7030de6102c2848dc7081637140018cad0386198468b440b9b8e000c65681c70cce345a1e0c0512291004e33f86812979003e17082eb05d234f4b278d6e800f1a0c340803f2b29000e009811b0eee003c1d18cc71ade3614231800319e2040c0098d85001e0de400381612861003e0098d85088235bc0018cf10206004c6c28161001e0484413888d000e004c6c281612531026e04a80e7015d003e0018cf1002636140038161023600e43ba87770ee219f433f86830d020dfc1be8d3d1b32010c663828926d6264c14590c9060635bc0468dcb05c2355c62d80e7009a4e5440587ff257641ac6e093792325000e0018d170e061bcc10980030362345a001c0131b0a058408d800301d203940708d6f18b63214663803f037a014434e93b11942371c668915b03e249e2001c0131b0a11940098d85000e058433e868300060de41bf837d1a7a366402189930516432418182e11aae316c04d80af012243a4087800f19a1026e407887314c9001e33e867f05420ad41588dcb1ade1d7c26c86dc8007004c6c28161108a094404d8db51112202c44d886f000e0f0418c80031aad0f06009811b0eee0e8c69e8d8502c21dd46b783c10932316c0df81bd1b8a161c6cc82e5081617ec55c449980720b9c057881112ce002c95287fa87831c14379830b037a0c22003c013023619f43418cc71ade1264009811b198e36140b080390eee19f434183a114ee0f0496f888b000e00240808801037a33448358c5b1b9602bc170959894ef010c37d87050cfe42346ab83af19a2014c9d883349113004c8578d84908b004c6c281610236) (ReplayFast.packedGroup 6 0x155433f84991866040495481ed104a4dd4406858b288e349462e4c338006035c2698c331ba6588c66d4c33a6ba334c9518cf4983733fc648869d1bd1301e4218bfb8006035cafc8555149602cc6ea809f17f64aa427f800301ae47740598c61188e311433092a318c52fee8ae8dd52bd602c25c3c2a10006035cafc82b1054a363c6a685af00aa172c88b449981ae000c33f8b9709322e1c67a4b97990e4d746464b878cfe126434e8dd294bf25cc00180d723ba57e42aa80b314962ae463080e5172e37445c38a5f19f12e5e00180d723ba25cc63084d30cfe432c24c935d2c46142c6458de319b2081c93a4b878166000c06b91dd12e62ae463080e509a630cc6f38a4b02be00e42608b871916511c405915d25763c4c15a8d5d2c2a36225c3c00301ae4774269897318662ae46f38c61149657e42aa80b3008a014418d93b11aba4d3466c4ab98cda02ca555c0e514bf027c924941e9497000c06b91dd2c3602cc3368cb292e713fc0014967898220024b1c7050cfa1bcc3418d2f2c7a4d3a06bc00309f6035a154d615055121ce08192d490bf377c05a45af8a6a57fa1dec2c9222d0d46029885e83571e14a8940d7800613fc0d5800309aa02cc61980d71aea19ac6bb40d78356000c33e86810eea4df42c1812d0262011406b8003008a06ac26a867d0d021dd49be8583026248149b589630b5e02cc6198a2b0cfe4dc42768d25077a350417380b5101e21cc1a88aab1b0d0d4633e867f23861d341a84963986619f433f82a12c560aac15286dd1a62517c69643bd877a0b9c3358d42877b4dcc4f384bf077916be4b380b28357000c022877509a213fca298583026204b406b81aa877b19ac6e840d78d021a0c02980332756052c0a78fad01ae08cc2d741ab80061344a2987750b06481433e84ff008a1c1434183bd018e06ac14589932bea49ba0d5c0b30cfe000c26893711a4a258c276937309fe259c00184ff035602cc070867f0d06511c40587ff05422e5a1dec00309a2514c3ba8583025a04c4059800309fe134433f93711a4a258c4b383bd0166039401b867f000613449b88d2526e61a0427f80450d0601440788033011e02441508972945703a40728c5092e713b43fd915d0162259e62f866b18c1258eb338dcf098e375a276c16702b2335a1decc890cd6322a154c04f009a35620d5c03b006e3132066cd131a060c6c682825b01fe32543ba8777197e04641d881bd25b2344440f82a88167033400181ab18e6014426884fb09fe03c469183bd016613b44b180450e0a1bcc9a8879892c719f4341828705821e62059c3bd09a213fc27d8d0312c602ccb2095630f3102ceb0d8c9528a61554624804512ce20944068853016a02cc073800b1a0e09ccab18d0a92cf325402892a9197e4ec40ec496389f624a62768d22877b13ec69183bd09db19a468f44c9859242ea1dec4ff09a230cc1de8c491a0e039ca2985552c361e5464a8d0b02c202d4405882302520de49b5934a877b19f434182e12b3259020d5c003008a1c0c3ba87050eee1bcc33f86830d02259cb0d84d323ba57e40bd9361035603ec27f85c10f323494494853704ae5134264808f26a2258c1e481df09da106c01983f3077a580224cc51d21950ef602887750eee095c4b18219023106ae3ca91dd2c36134c61984ff01f657e42aa936102f6126402287050eee19f4379867f0b8225cc9aa86dd077a57ec15082c307460c2c0d59423145608646154a2b9456336c32f8cd8945728ac5258d890cbe362a525c6fb0fa202e452587dd2b69292e1d7815b196a318c6bc8d4506fe040497591be9457357432f8d5e92e71bcc29692ef00a6014402a8c6d18fe31e41d789a092cf000c3cb84fb0f3649cc4b9449989321e5c27d849912ce25ce64486691915259e26880fb0a1614dca29877509f6160c0b993610de60144977449981f605ec4b38256835731ac6208c7f18f631dc0b081ab06fe039c924849892cf011433f850b2196134427d93612c3603ec29b89290f2a05eca29855503c6571c029805100aa31b46358c7f12e631e2494c17b01f61bec38187750de61d8412b944d099217a68aa8798899319fc0288055190e32446458c790d4628aa066c003019a132400185e90d0219f49be95f90f2d20ee111917a8bd3000c381877509f603ec2f4858302f620eca26825690771dd427d85831076134407d850b0a6e24a4309910d157124a62aa877509f6160c41d84d101f6142c0bd84ff0cfe432c02286fb12ce095c0f1892903be085410b819519b632d43eb8dbd136e4a2c50ec42d017124a603b867d0d0624a41448415050d24a63ba858301f605ec12b80550a1614dc2aa89290f2a461450e82230b8245ec3284a1d8092336c46d8dd3196a37a406f84c1105d24a607d817b04ae078c02a89290446336c65a8d8b1abe25ce1d7928a92531ddc1d181b300ee1c141f98973125230cc3cc498d82ae49e24b9d4f32c69259e3ba858302f6031c02287770ee2464c4b1c0cf04ad20ee07d817b09fe13ec02293ab00a605ec33f850b2196031c02287030eea17bc7d6883b11b6511c4038d6d12c6052412b496381be05ec0a881e3236d236e62e850d18c520ee10e8b868bd3000c27f80c7008a297c001961b0cfe142c86584ff09f620ec4b387030eea17a42d980c70cfa1a0c4b181c50266))) (q (q (ReplayFast.packedGroup 6 0x1ddc33f8c47031a315c1f88b7707a20c7c62c42318d0e31320c6c18d00820d4400380e501660384620831b189e0a44633805918ba1a8c001867d0cfe0be46268687049e08c45538249178d093e623867d0cfe31640f480d5154d06360728007188e02cc0708c410636313c1488c6700b2317435180030df61c143bb867d0cfe063417c8c4d0d0e0c7c62c83f303d22ddc55382330fae28745ae418d848a075a003c007016600361488796800f03840068007190e000c059829119221a0c33e8c0f18ee1a1c01f80dd0cfe135c0c68c6d0ce631e43518a3b22aa31fc1d78b5c831b135c00180e1001a001c643846d01660a4464886830cfa303c63b8687007e03740298171011e0ae463c86a301ae22bca5c40d780ce019444e86c28133018c03380d6800f000c059829101c2003464886830cfa303c63b868701ba015c00984cb0316146400380e1001a132c0c58519191a588c3328c88800f323401f82450eea19f463685b103e2455463f867318f20ebc535823b0322001a006c00d00b314740c5400d816600340de81bf000601449a087750d3a102c0bf803f013243a407f831b05221a0c33e8c0f01c2018c33f85b700b2142c0c6824f0672324c65a8c99193632bc34386a30b26305a127ccd91bc607c4127433980c6019c00185650246207c41288b3115a122c001847b2c064f84b0f418d99be352460d8cb91b62375c0f8859302930e0493c40598166014401f809921d20644890400d80a200fc04c90e901660c6c14886830cfa303c02c8777001a0634890831f122611140c5833926ce05249628d45133234e219cc0ff00061c0c3ba87770cfe32f408c8cc11986334c66781d104b611b44318b770bde10cc42d418b8cfe1a0419c4149800611143438099031a02cc8908051007e43a418d87750eee19f433f835126ce05242f892c5002602e40c58cb5193620e4657418b8132448496280b90eee1dd42f880030d0e078c028803f21d203fc18d867d0cfe062c1c088371b5635446ce883997be1a8c610483780061a1c028803f013243a407f831b00c6019c0ea8837115e227c4308829024615946ae8dd104b6218a41bc003091612142b2846d1ba1062e03180650cfa048440f8825106e214c9e0827719ce357c0058bdf031511160598099031a0c7c890800d0522337c6df9367258a26646f4418d801a014401f809921d203fc05982910d0619f460786fb0a16148428e818d088a0c7c3eb89991b7d111634180b30cfa303c148809900a200fc87480ff001a142c290851d031a20e40f5844490730c6c0018ce719ca33d49f0825b1176218443144458d0602cc33e8c0f05220264028803f21d203fc006850b0a4214740c687770eea17c418d8065000611ec37d87050cfe0c7c3eb83f301b202e4222961f0d0e580c9f08d390d4622ec5bb8861085a0a5a222c67d0c322a82219c003007a19f433f825b0d0e1fac0c38c20831b1ddc3ba85f101660c6c02c8003007a1c1433e867f1abe351467d8cdb1ba637a412d818d08da1a1c35193e1154e308445a82310fd60fcc0c38b92831b07a418f8dbc801b00340f181e503e249c42908cfa81af035c0a0418988da127a006c683016619f4607809900a200fc87480ff0eea1ddc09b811903a2258c18d8065063e0624419800d10c2339c67284452881062607f80b30636014403180dd26ea04fc2c5801303120ec41d78db71b064f3c162817522b236e20c4c0ff1aaa35641d593cf1a9a356c162943e801b02cc18f8099039e014401f90e901fe0c6c341867d181e019c0328003106620b4430883910b210cc2228d551aa20f440c681890bea003424144458d0619f4607803f00ca03741d883af1a72360c12d82c5270605d4149808f1b7e132c3518db6886722644308445086634e4a208d54888b3544a208d34886711141e8843292c702cc18d806300ca350c6ae8cf904b6079418f8dbb076212668de813e849f04dc03180670006142c290851d159637440a0846d01af20c445c849e816703a43ba877712fe28ac0288099007e43a4059813701ae35dc0df81d10231035e074897f01ae14843308d7881af03a400180d70abe35d426b8565193a05dc515897f00a203740598499007e026487480ff0df61c1493886611af208dc29b8d6b0666571cb0a8d7d1aca112c59640d7945625fc02885f3007e0264874800308f61dd406b812d0b0d035e0748a2b12fe02cc24c824f01ad12660f181f124e214846bc40d7816604dc028803f013243a437d87750e0a1ddc53d86611af21a7411b8ce902320fcc6b583330e0a19f437981cf025635a486483d11a5e0c2457f8b8504e22b12059ccc526ce199c6bc4003800602cc52f80d709fe28aa06bc0b31496057c52f800301ae47746038ab91aee018455c800301ae477405995f90aaa292c4b98c61155633e4022849919b2014c95193b11bc607d464544998006035c8ee8ab9170e379c4b1897318c2292cafc855501664b5c0f884c109312e1e55c800301ae477405995f90aaa292c4b98c61155633e4603815f14be09143ca9353021a199c6f1869d2546322c0f68cd892c7000c06b91dd14be2ae46bb897312c62e1c3ca8de692c70a8415982b5055e258c6b2449992e6292c00180d72bf2155405984991556318c9ae8c5c893302cc00180d712e62fec4168a4b2bf2) (ReplayFast.packedGroup 6 0xc64b314013800e018c009818b0a32162c9438d2680b31a0c33e8c0f000611ec0e1829126ee1ddc0db8705039e0fc468886f303a21f1433f831b04920164b31812b16ee2c9c1ff8c2e819f034c06681b7000e070c0e787750e0607442f78d0701c631cc124812d0256033c9c2936b0f31033e37987c51a461c141848d032c9a4bc2066c0d3007e001c0318067000611ec3ba80cd036206f40df8c951a46161c08085650246207c45981491a0e038c639805100b21a740678d1b1a4e49c42368593093505260038d11192a034c001847b0eee19f43418c0f1a060e9411840cd819a034c0038063000611ec3ba87770cfa1a0c08c8249029232546398ce10202038c0d18d0709ae303c14886731a064ddc682818d03aa34441c0812125024f020c6c0dd01a600fc3398007192a000c23d87750cfa348c2c3856514164a2c8aa855a82931dd43bb8119019a034c01f8063000611ec381867d0d0605ec0e581c92c12161c2f7818d01c6135c2e6858b043e303c14886732122093c6598cf91b4e350c0fc8148849f000c23d87750b0e19fc3e3959f21d2015c65b8057000604042b292c1131636741c08d3e843f000c6748d77193a04140fc8565251906363ba81cb000611ec2c3817b0492018c6358c8b18de04042b284d70b9a162c96093bd172d03363bb80d3031a033412782f903921dd40e586830cfa303c848800308f61614148821f1bc232c46a08da31bb61a1c1c0936e843f1a0c069867d181e1dd4001847b0b0a084c0098291043e32cc64c93811972157c5fa421f800611ec33e8563043e375c6ce8d3f2c064e3a10fc101043d0be600380630006347c64a8ce10ac604040d18123103e084c00987a1279e346a127c6830cfa303c3ba800308f616140038777036206f468f8c951a0634441d2856304630e0458a829126ed033634180d30cfa303c003806300ca1dd43bb8249023206c418f80cc831b001c0c68d071a3e3254071810118e6016468d821f8b2208c20c6c0d30e061dd43bb81cb036258242f78119049206341278c890b22087a127c58b01c635d400985911ae10636127821f01c6084c0c6421f843e321a127c775092e16cc0c680e318d604041188c88849300fc3418681111908c603380030ac623620c6c775000611ec2c2960b1aee2fdc2fb8bf281a7001c031800308f6034c07382310426004c1248d711a0e33140c681c7193a582c08092c0849308c400642138eea084c2d9423181a6039c06f80dd000611ec38184d70462092463d8059049e4eec0bd877504ae1834110857a849f000c12480d301ce037c63d80591ae23314118817b09ae1dd428585210b6e35e42e685930aaa4f62124c23109ae034c06f80dd0522092402b801300b231b43cc858b02f6018c06e82c52176095c63581e3102649e2124c24f078619cc0bd82570522135c17c82491922321c3518c78849f19cc1e1817b04ae0a4426b824f05f31bec38187050a6e4e44aa2424f82f6095c37d867f0492324412789df0fbe02e441d87d0849f000c33e867f22aa457c51c868718ed09260bd82c50de601448aa915f079a599400d423189ae034c07380df000e0374001847b0cfa19fc6398d0700a20164148831b2cc61e648aa804326ee28e2069c24918ba034c9ae821f8026084e265937081a7084c0f1824918ba31140038c490eea19fc34080130b1616c411884cd188612cc488850b1062206410f8c41049e0854623809701a5093e63186fb049d087e631800718921bec10f824f937e3162109c0071892000c23d8213038e226a109c24918ba004c001847b049231741278c6326ba57346218c450b1604040038c4900c6000c23d87030de64aa440f87a102820be41098c4685f307e402c8c40849f092462e8c45000e312403380dd0eea184c12794170b61093e6218101000611ec3bb87710cfe465426695cd18be163c46c4249988a000c3ba849708da08c462181010492184c2c985b7049e0be419c8c41040e143404c43398b26000c23680071892018c03380dd234a142c04c849f041222a462c88350656050c62783af211e314a17cc24f0b26184c001846d0eea1ddc62385f103fa026430b8a9a849f164c309800308da125c0038c490df6078c04c88db1882087c3eb86230171092663180071892092462082210462018c06e9417188a310c080800308f6573496042498462000c622847b0e061bcc1248509000e31240718c511886018c0da81cd188e315c62d927906f20e049c98c4c8493001c6248c430202000c031858b0b22317c0bd84d70b9a15549604231800e31240e3818d800611ec059c7030de61422003c06701ba000c07280e10166001c62082910636319c627805918ba11b4351818d188a093c623810503ca08c412484a325624dd2124c05918ba000c23d87030b16164c2c88c6318be148426b8177123e4eea118c00701ca0634622806701c23104059831b189e0a44633805918ba1a8c1278c4703ca08c4001846d00a203743bb867f188609242c88c5f09ae45546638c53074631341bf83af15f1093e001805918ba11b41e0869d1886318c0f88593049350b4488418d81ca001c059829118ce0384620831b189e016462e86a3046201449d8818c8463000c33e867f008608c451c418d800e039405980e118820c6c627829118ce016462e86a30e0a)) (q (ReplayFast.packedGroup 6 0x596a289c7350a25263e316911092d30ff44b4412182ae048240cc0f11031062625e818893170a8ca204087810e57824c1c6432b49260606f91b692ff18fcae2497d805245ba252c4c1094925d6393949292e71e9c91049718f16476a49cc77f127125a63c2937a92c71c5498943eb89b20faa4afc03d23a5256e00b84db058e36ca090c1010241255e4ab90a1150d255e4ab83fb080e29624abca710802296a4a9c953151218945d549538c4e188c53c40bd802e124c2a390fb21d602f4284494f8f1a2d1a4a5c2cd15aa1f6483a8bd4923f079c73148db8a82236a48ec91d0bee17d450a491d941217ec51840d18a820342487c7e114ad23f6039807711f623f452b94f30f7e1cb41b0805500a21bc437c833491fb586447dc7d90fba1f7c4f494f313c5236e02b80530b8216ca456c1f303de3992450c0170e7e423436693450d2e42da069c25b01a5226e2d2920a911b142426880f10a6d21ce390849b003a19fc2e988c10a660c4c85a875690a7463c06d853701461cfca2d483b8c46185c5524839802e507241bc1e5028108960b08225021920be23684bd090d20ae160839b26464a3a40cc51d01b51a9635288fd0a1d204e00b87970f360b248f6476d802e42143af9052888b0394a0f40ad807200dc6fd4011980a0d9c008876d176900461fe82cd180a09c438c86b500222ed4056887910d20bb4a30833d18161c7ca9d40ad976a30143c2926916a500461fe82cd06ce301413887850e32286c60680ad2c1a0e2440982b502c20f6444a90c510d2417cac682ef098a0042056c71914361fe490a85f30d6a0ff4166827110f24314434905f05da0bbc23d874f015a302c222852d0a661bfc29a93ba90271c646068a1b07fa0b341b382710f0a285cb068389056a05840818123104a204c44a90c510d2417cac6944290274c2c2268bb48ff30ff4166836704e21e1438c8935126624b4862886910ee41ec82f82ed2b1a58341c483d9098a0ac40b08872888b0ff416682710e3221e4434844505d91db63c283fd059a08c445084492a1d120e26184828e4b1cbc16a80bd061512ae00b87792b6612ac01946bb82de550a351c227238d15c60ae81408ad715c43b1856a8d330c1c1868261051117a600b85e88ce7005c07e85e9a10a17a22f8c71d0da61a622d8c01700a620aa2bdc3ab2749159e3bf85f9235e51fa2aed30b04e22922008c01125a9156e3c29232893f137c86d94c489371ce4adb440b86ca00621e8c6cd1c35005e8a6801680fb485448e905e802f005c3ec898280f7012c41740458d9a1e5a01fc78d0d75006e16683f907a5005e00d8017007e45cc52940418816142201fc01b002e243a00cc67522ed005ea2c801712a61f948b9895e802f0104022860d03c601f403d803f0032005c12b81d9121a06b42a18586843f4494376876c810308040fc8f2480ff3a2c0fe8e5280873da49268f1a803701f403d8019002e01fc040801b0e92516402189c712ae087c503890d0fa6268c0d689b3083a0dac1e88a0f129625c41fc8257296e32a43088a1087a3010c040807d00fe01ec3f389c68783188498d421f810201f403f807b0086271ca2c874904ae466ca6b83c10b9a0f443f28a108087516403e807b043e095c021890d233626b41e087e5093d0f06020803f0aba06840eb4043879e01f403d94590e92087c12b80812336535c3e9855d0b9a10741fa804307a201f400c814b0782257c4a7895b0bf61b7a1e0c7e507810f4603e807f082e0f343cd43c1934e0f44510421fa8b21d2403e807b0032005c486919b0fa606b4309841d04ae1574a5b83f50be6087c4a989d3133a26b429e836b030a093a10fc7e528b224348cd807d00f6095c2ae83f50e921f4c20e8019002e06b403f849f078228bc392821f082e289c4ba898f1c361ad4a8743c1a96e17cc3d683c10935127e03f89b913361c9410f8417136a25a470d932113010f0629e861300fa01040228081049a06147b58ce1049e0f041b190bf0b99126e308895e849f4cf42eb404380fa00640a789ad133a27341e889528037010c00d821f12fa093c30888fb1379093e1e787251482265c17095bd149e27b4127844d0ff1111619e954e8087286400d899714a6126c24f8a41088a28cc138871b081228643c3807d00f6010401f8043008a02042fd87bb126a431482f860709ce3b6c9dd85632aee17347f9444589361c6c20487870bf21eec4969103298a28042968444893f011484f84448937590c222ca4f0fc627b2219c72f0615006ea6d89ed14a61f8c52787210035102e271853687a304f402080450c4216ec66a8ec71e9e159c2cb43c19ede158c766433b8bea249219cc49d21ad0be63bf82738e36320a007c09301be003c8db424f9482293cb0389ec84930b9c71f4231a4860ff4a8b421f88320b3c3969398831b0154028870b0dfe0cea0a4c46d00de474c4548555253e127a069c273019f4a049e540cd83fe4eda02cc1e502b24a22009c007000611ec3ba87770cfa1a0c0698013197e072c0e181b10392336464985870232332c2b2824918da038c02c8cc519be303c66090910d0e4e3a02cc01301c60a446624013800e034c06681c30d0619f40678c0f036e33840e78d110de607443e28d23000611ec148937700b231cc0d1809700261ee467081a30cfa19fc5548c2f0472) (q (ReplayFast.packedGroup 6 0x13542388494919b0b14160830690f7037c9ca48798cfa1dea3e6c3d30c32478224cc2b52b15002e01c815f01d21fca004c2a52596205c0658009001612623dec1770afe50823d2c5a5043a51da396c1050b1e20da372c78d0b823e442a095c907721ad41da81371a411aae3c683d30fee18643d285f50a7a175437286e90f9a559449e43d38fb21aac92b87df0fba1f6435583d3112e1efc837872d15aa1ef498595288f7b104c5bc46ab8d5625043de878d2a4e1f7c2968ba88f7b1f7c5a446aba9e60f4e355887b0f7a21e41e9873911950f4e3ef86ab07a618644a0860b0c1e2eba465c6cd118252bc3cc8797118b135c0be867290f31aac1e9887890f71aac1e9911910f3183c3ee87f18fbe2ec2367c6cf12d51aae1e987dd0d561fc443c87d910f61b345a895c916a921ee3ec8b6690f31fc435585f30c3225043ee878b0a7e1f3437287d912122384469887916cd1fc635585f30c3225043c687cd2a4e1b943f8853f12122384469925710f3126c36684970f2e16e42ca47f18fb21f7c92b8bbb225a2ea2355c6191282182c3ef87d917a10f4e35587d907a645a43ef87dd17a90f4e4a087df0d560f4c3ee8b790c32182c3ee87c910f230e21e9c6ab0fbe1f7444b925707a60d9ca9446ab8a5a1aac3f843d387ea252c1e947f18fba14f42f987df0fe11aae30c89410c161f7c3ec86ab0c222f42355c7210ba61aaa43cc7b110f21c8435548798826495a3f8cba7129e41da355c49b003a230427a83130d55182e39995a28c1317e426f856729321b8c93e4605975615be3f28bf08ad701343f8898a870703f499d91cf0a6d0cde7aa866b1ea501661d7805883530e0c0d489cb066e15bc4f286110ad515be2b58607124227440d4856f139515ae0d489cb0ad627448d489e50fc227842b7c87b128a443459389d710f2184c47891030f5a1e9c4a28677007a000c390873b27a6242c59389c112a2275c39a84df223a449438b88e50a7226ac165877b144e1c322b5c1a9139615ac8bf89e48ad71f64a2789ea866f17cc2b589e50bee17ec4e889c50a9241942e080d129e2160486583368ad717cc8d441a9919e275c0d485f30ad621e42b789e529e627822b5c5f3128a00f400188f910fa46a44f2877d0bee17ec4e889c5222a150c97d819b033e26ac30489851472245a0d4c9d70ad606a48d489e48353251401e800300721df443c88f111ee1f643f0907b119a27ac4f092510e4244348bd873b138a107430289d1222a245c7d3817f03520d8c16583db1355181688195570a5a27022b5c0390ad627943be887911ee2334928860d138915ae01d803d0072181430589d1138a185429f85bb0f0615ac46588c5218a440c34886e10ba9233e46795c113c9233e467887a92431f844f048cf928a1f8459389e090f71f644f54879807600f438b8bdc8d130b041e6456f8e2215ba31cc639027a43dc34447c38f22268a347c10b29091a2631c90868c1300ec01c83ff2a2915be01d803d0d6e1a3a1c1c9db17be290c2b78a290c1241bc4a3856f14522f7c521892116ee182401d803d00720fd420b8419132225dc1b38689070621e4862905f0f851a261dd89a48adf15bc2f98bdf148641bc5ef8a430d12105c4c846898ade17cc5ef8a430d121e143e1468987ea2f7c521803b00721a241c4836708262dda344c56f0be62f7c5218879218a1a243e1d1d1146d1a265ef8a43007a417c20c89768adf2f7c521803b007a00e45fb8b7717ea26441b3887b146e1e142b78a0d23ee1f0c4bb83f50d12417a2b7cbf5132221ec51b878517be290c308872b17ee2ddc1b3803b007214f42b788cf10fa0e241fa87c490f72f7c521861117ee2ddc5fa899106ce00ec01c945507ea30142498a0d0a7a1e1c2b7887b0711301601b803d007238d40e78ef497f700ec01e87850d212fde5ef910114852fd65ef94db14852fce29e856e97c70e246a982ee97bf1f944ed4bdd8efa1a4227cc26109f1026e07382a51b2a026a45fc78f093a1cd431484df0a7e0d4645f850e802f005c1a84bc7802e45621cec01707392e5e00b94569727005cb184b87802e57ea5c2c0172b8d1dae00b876a96bb005c9764b47802e50ea596c01721dd2c9e00b95788d2f005c34b4aff802e557a57cc0172879248600b89208353005c0d44acb802e416a2d5c0170b552ae600b94709557005ca5d427b802e09ea256c01709592a9e00b90669543005ca3a4a6b802e45b252fc017228d296600b929c8b87005c2e14a53802e455249dc0171275293e00b93369497005c84245df802e177a524c01725fd0b7e00b82de8dab005c36a4a41802e43b251ec0171fcd28e600b911a9467005c8c84a2f802e464a515c0171f591f6e00b87da8e0f005c3834a27802e4502510c01720a9287600b90ea9437005c87d4a19802e43a250bc0172151284600b90ac8067005c019408f802e023a505c0fb042a282c84787989417005c50595c70796283e0bd879a94170854503c07504ad052625e814894031dd4a9a800293db1df485e49d38eea1dcca8d49cd802e135c89a45978c42165a4dfc7a723cd01660828058937b0db491549b98ef243024dac03b17c526ce3bf9588935b1e04a8f49a78efe28f24d1c77f2a9506ae38c81aa84630b34118499d87fa57b24cdc7812c19266638d8bdc881f109c207499781da) (ReplayFast.packedGroup 6 0x423c0bc8a170266073450081c907160cf495985090df254aa124cd0118d2352c6b1809505ce4f32093c47d00f606cc0e480fb039a1e640bc83970266155490285890a8e1504268814f142e4fbc3a780fb02f2134450b8379024e0c4412480e301ce37e2188c0fb02f201442694249849204a409081631eb9092640f88251ada203412480b50556322205ac2e7016909267498f2d27ca3dda093cecb1df6380c76e8edf1df2057407382e7097e26d203dc79908fa0e5c09983790aaa0924642851506221454099874d0f3211f420b807b0f2e0924642839706f2155443d874f024e1a8c95193d51f863f643e592548a2b04cc3cc847d0f2e05f426b8249072e15540ea80f709fe145450b85871f0a15142a093ed07923f14455874f18890926306837912be1e6423e8417072e1d3c23387e10cda54bc1248ff692bf1e6423e84170f2e05f426b80f70792023c233888d8fc227a243dc17d079222aa28ac05302fa135c07b84d38792023a093cf751f2a387c746810305ce049c43d433785ce28a2188c74f1c3e039c18842af81c6039c6f7407b8f3211f41c5839702660de42aa874d0c1a01ec26b853701ba03dc0ec8337055e32442aa837902be04a46ea8843104a203406e8a010e9e034448b8c930cce19b482842af89a60abc642433782fa0cda269c0d119190abe06e8a010aaa1d3c7658cbb1df23b7415781590556257c2698ef6866f034463042af98b63bf203dc74d0c1a1e6423e839702660de42aa92fd240a16242a3854109a213fc27984fd0dea14dc0ec888d010603740a782af00f63174188812918fe209203dc03902be04a44128dd5101a210c63982b312ce0cdc03d84c70d7a38dc28a8ff098e7324c6398251068602d471f86611c81324e32981e3045e09441a1844f016a38ca157c1330f3248142a385410106053c06e839719263b3c75f8ed51bf63b6415782e70096131c0ae89e6992704cc3a78efd0cd63bea648c74f06233e547938e1f05560b9c188807a98ff317401c82b312ce3f2c63f8f1e991b1bd4258847588ea161a644ce3d1c72383c25f807a88fb183423e4c87a4ae4952642c74f1db1320e22d911298ff131c03d4c7398f631cc75b4c7b83ea07b47b04c7983ea07b47644c7783da3832639c6651d7531760b181571e41311674680e3188911f63cc833d02661d3462e8c6f08fa1d3407d84d70a6e077c19e908f042a05e450b94e688fb04cc63781df01f605e497e92050b121de42a3854109a20e9450b8537230613f416093ef27f2023c0288023050e441c18681ad042e11f2637c13318de135c27f9183018a161c3bc83a524da0b04011942a98df04cc6374c5d8f3204cc0f080f718e6135c0be8c5d0ef2460c06283a524da0b04011808e98e704cc0f08c6f89fe1622636ce191be638240f68e191c12057c080942492cf013c4b34c6b826628043d681170a86245c0cf917d0a6e01cc51c4c61821e053a62fc3710266161c50084fd015228e262ec13303c213fc2c34c5b8cc23bfa62cc0a70669314e2d68152989f03ec099877904ae05ec6f24c4d82c24b6c09441279016208c0934c478892058496e8128988b3b6403d8f269537287436a4a8d95362a32621c04b007201ec3f985550f4217342c589109883244492792a89867174c3d687ab24aa1eac92b4c218fb22a1a5f5c61b17d5306e4908c2c907720ec54949d385563fa22d4c5a913a5026623680988c7314ec3c5863893730dd44dc47cd8a7a1f3260bc74f1e2130563a78e78982739fc7b381f91e31301e2318f64980b3c1c7b481ed1cdd2fde5fb81ff03d207ec7294bf78086079c0f28e5a810301fc04081e503d6399203fcbf7010201fa5fbce691e02081c7b94a0fa11e283c12b4bf582c24b522dfc5bf0fa12f9623c85c297bf205ca074aef8bea2bba5eec48d0065249e39a8926978f14fc8dd955696cf05e407d883896ab17e4a5a90d5235922ae0288bc689a7134c0be90bf2895128623688a511564af425042f785ee0a161308284824b05841bf812488e31a549d4877b0a8211c2594c10127e123662c8810111b12c960bd85cc963f10848928185248d02060f38080963739ac7b181ed1e05166e29d87930b351bf633b878f0b7614ec24e86fd11a2435a133c267053d04de09b896d03ca07b473a4aeb82c2059475f4ae7a0c24caa571cae70c32187c5714ae795d61854573478981de023a373c7890dcd2bbe30d8185299e48d2576c055057a023a568c263051515761b383fd0ab92a7e8f181ac9537186430f8b1a951b2c9430a8b1e95171e0c3c38b2894870dac166891a946f0bac514c6871321289e1738e3080232c6457080111715283650686270c42186c60a4a0d941a2a9430a8a9e941b187c30c8a9a899f1714267879693cb18943108be493c32784549861d153d278631386230c3e2a2a4edcd3b19b9275e31186190c4e2a324e8cf0f03da39da4e5c08d011217324e2c329231e1c324e0c4ef09e200ca4d5c36f050d26964df88e093232b443f387e515da56f4577498582fe50623b5c4ef0ed516063bd858108f6000a4bbc083079925ae35b924292a3381c0f68df0929f45ec83c91c90f31252e16182c90745251e3f28c2c928b427c5e649218fca2f1200cc367003123de30f861918251b26364950488ab0b9422a837b156d233e1cb828488e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f6e3ed887a899b133425b430585ea0c1264ccc99089211847e04c99a02a112c7d44c9584c20a2a533c40f14ce108c5374c93885e4272648d3fb27f206b2642c767190a2e545648fdf16f532263a48334990b1d9c1fb83fd15ad31fe79d902307623fea639c6f729591c4e3898711179511e60198a1b08f102fe0ec81db017e106a4eec9dd175131bea41902098db5754863809e98d718349668508943300a450c4c69807200f401b8e0090f721ec75f815b1da5317e95f892e8c9b193431f81ac98bb00aca484c5198a207940f58f6098a33c440f88f82816f000c1838c511ad235f451b8d2e808702dc0214a19805a06b2340c119143109be340826e98b739c40f68f0898b307d47284bf790860942021c04317ee39a41028f00989f3c0c0f58f38988b07940f781f11ef91f6e0af87da980b0aac1588f8895d72bac80c84bd20392bae26284c1202d02a6054803295a32b4414586830ef52a6e156837f189928a602a82b9011d259e29f936c92a331640d644f98df20b5c1678e0a869313e41a4488d80724e2243dc16102be055c78b478992a2385a2e8c0510f1101ee306807a8a2b51643a4948e89f313e40f381e51c8513e675f81f91c8d02de5fb8c0503e607bc728407b816e01ec20a84f90ba21e6446685148d474e4496244f980f6105409984f88ba30724351412783fa174203dc07b024e145628a80fb02f6135c04794db04fd204e1e4879c8d4731bc3cc40f581ea39ec06f8e16824f02dc093407b816e01ec093c3c90f3101ee05b813314021a8c0f081d9082e103403d80a10f961eb43cc81170716245c09381ad04561f52349c7e710f501ee09986a303c2105c28a80b714021d34497807b0f961eb43e887990de21bfc1c592b30a1101ee1bc813300f602dc0ec81e1102622343498e7b1c2e3c5406f809327ba0482349c5cb016e572426b840d082e04cc50083790aaa1d343e5827f0f5a31ac04781170f3203741c5877b0a8a4fdca65869303c606b43298029014e1d1c92946938fce1a4a446c13300f63b9c3368ed0902705c408795c9029d20360f681f11d3d1f6e0b281591d851a8e28a95530d4605f413f85c90182023a351c0b70f3103ae02880eb011d1a4e0af955504a1145605b879688fb29c42168a8886233ba4724850d1dc9092673d8f15040e3ea207ac0e501c237c205bc1330e9a03d420a80c503c202dc3ca84db24320e9c82c82c30ef21b742c386a31f3902de20a8133018a078490285890ef21354249894b20b2470c05b86a30fb503d609980d100f61d3407a82c907961e54aa992050b12151c26a814f049255cc13f8b5d0fc21f9c5a48bbb10f604f479a86691e6d097e5bb8b6d12462dc2124c13301ea1e5490287790ee6162497e955314021d3423e840d14521f2a07ac311082e03d412487cb28b2313a124c31101ea1e6c2e584db082e04cc500874d12960e8cab987cb04fe1eb4047877b01da15142a3825e81eb04cc07a894b0ef20c4420b879b0f961eb426d874d0e92092207ac74d0f36145418884170f9609fc07a877909b61b743a087ad049103d626d86dd0e8247a43d6955902660344500877b122e0e8c2a285472b3242dc01486b3191a4f0cab4825f035a03d40ec45158d960c4420b9559026628043a684930b0e1dcc3bc85450a8e150c1d186930f9651643a4908d291e076407a827f0a290c4609983a720b21de41b785870d2a566204ed5bb0e82027401940b7882a04cc90285890ef215142a384d5245e1b7406291050e5e1c04a578a4880f7183405b807b0f2a0c44164874d0266162426a84930dba1a8c07d881286231834099888d12ce103405b807b0f2a04cc2c4880d06221dd43b992fd145351643a484fd09fe523c0ec4967816e01ec3ca81330b120c443ba87790ee61d3423e488d882a13e606281e088fb135409981e1074a1a548e1926d0e8a13e2188c0b700f61e540998de4816f554c03d813306221dcc3bc87750a8a151c1d190591296105405b833d136a283c03980ed0f96097e3a4847d066a145494940b78f36172c188877920b2105403d813312960e8c2ba85730a86151c26d95592aa60cf43a68aeb04be076405b808f04ff1f9c446425f835a00a400f8a9b2b3102de03980b701d6286c130827f04be0cd43a295fc813b027405481d8862304cc1888967039a2804aa987cb0f5a5164627877a92cf1834406874906221d34099807b0f36554c6228a2909b609261b881330492259c0ec801f18bd31163d687ca95d7554c4da4a2989b6252ca2288790db9259e9838967147126d6a2c87ca84934c1c124896780ee1a8c36e4311901a1d3403d879b02660e9c26d82c306221b7434a918c862341643a487d128b23e44980879b0b96053c03d8133074e0b0c1b784db0d961a8c143808f05c202fc62780dd26025564aa9833d02660de42aa81e103ae180c0d6812701220c4422ec45d1f410c4643d831112be31b498a80af00d24ffc405495f9d863b4c0f68e4a90f71f84543431185620c440ad8aea901b554c3e5c74d190d1a8e3a294ae8a2b1a4c13f80a5006511f685b86cb21190d267228ecd03da3af2052c2db014a0cd2188d227069109261b88779017628e2093c22d2add01ee3a7879908fa01ec09384d701f605e450b81b303920e5c1bc82490e9a01ec07d812709ae14dc271879908fa) (ReplayFast.packedGroup 6 0xf8e63985c7260646a465b85c1193207641f183e10b3a1f543e54cb78b82326463985c7260607640bf91a907ea31ac3d68cb719ca1f4c3e8841d217e0d8c34987e719be0f543f0889717522f0c5d987f72951335689e91f4996f31cc2e3930303b2170464c87ad09fa1452657cc9d259932b62e39542993b4f4c3e54c5b88821eac62d43938ef60e4c3474c99abf202ca11cc2390b4a08fa639d4c918d746a43e54c5181e257721f1c7b107c5313e2fa8c2c984b1cbc63985088c47185c3118bc4982f23dc616490f8fba243a602c7e10fba2aca275c6550cb213aca0c4bf7980a3e1c1568f9e956b3264804902b089e3ec21aacab50c3e30921a9c35506a6023a54fc2e505d238524fdcef11dd60dec76d49c1938250624a8c9ab0519253e5388a5b14c2543c54048f38ece499237cc6f90d2515de3da87b90aee1a2a466c0fb2bb911763f39112822b117408a487ba5ce106a406cfd91d1a14347e846f984921d3c62794968de3314465b464f982e3c0a2bbc8f120f60f52283c53d049d0abe0be85cc84bf13ec0f0424984be092207ac2af01e9097e40685071e71045666a8fa0821344c412f40c190be523204ed19b018202740db809d02ee29dc3d680c1013a06ec2bf8577016633943bd87d307ce08bc08486430229042604e857f018206ec67287d3045e2fdc28486f90f5a02cc2bb877b07ce1a742e481090e9a4ce40998cd68ae706e4837448d8ef60f9ca474395872a0b0c9534397850a1c3204ec0c10f5a1d3426b809d259a140cab487470c861f4c246817d0b9a28041cb448d818202743a684d7259a55a432187470fa6141427f85030f5a12343cc869b072e19fc50089cb0db9123626b92cd0e8e1f4cab487ad0f3203141cb86830cfa56621cbc505256e0fa4a47409d8e9a135c04e85cd02fa15cc84095dd0e8e190cab48397121a14042464573a67e1e62246c0c10f5a523a1cbc74d013a420406095dd0c8655a4486914d09ae1a744e585cd02fa27ec3a387d3083a05fc3d6839707ea1e644a8933f051e045c680877b06c62a7a04ec09d121a01ec306839722e6106a1cbd469195d09868a6841a813b0e5c3ca84d701821d342b9809d01fa0b1c4fd409d8e9a030426b83970f2a15cc3d6864f0bca190c2f085e70b0e4afc8a18a0109fa124c2468117129e098436e87cf060a339c04e464f8e9a030426b83970f2a15cc3d686530e8e193c1838c9d0586243408b948f035a01ec3948cac8c9f1d3406084d7072e1e542b986530e8e54343d683e10382280443d45738c9e08bc95f87d3129e1cbc37f849318d50e5e3cc85cb09ae03043a683970ae603f499c82c527f24fec3218d048ae703042b98a01038232722b9c74d0182135c3cc83970f5a1bc418388cd1a1623cc2b985e50512194a685d40b0f311bc63a680c10f5a1bc42f28643257e333a378c74d09ae03043cc83970de20f843d687cf10f71cbca4746f18f5a54343e985e50c86178437887010df61dec2c393390616124c9d443978f32193c1179339257e1f4c397887b0e020c2c1cb8e1a9a0b24340d64d018bca51f254fc6930fce337c1ea889316561f845a483b71775045608a807b153d33d61c5841a869329ec53f8a87134e29e2060c74d0182272c84084d727d257742e68b252ad25374290817719ea140c28287bf0e9a13fc28180c506c21a4c1a48a49026e261c9788565068633fe5d985f7175933d6060874d21025774ab494dd2a1a135c2e68177164a075c3d68cb10a424fa451784e30e8e0764280870d07be0b2c27d85f3229a10740be909b1396184c973832508361e64b07869b072214e434987e719ea2afc5a48b4312562cd267accdf124a1f845e14bf789ce48224fdc7ad13f60d8497394df0ca5247e8a68692888b11148ae87e717ed0306a2c91152a1a247c06080c500f61834329874722e61eb4507852119ea076c2bb812d28ee33fc0d192b70ef609a41f2837699ff45cc3494cf5839e106c50083df256d247e03d860d222a516432991730f5a543467a857f0aee0a24059877b0a5e283c48f81dc99eb18340ec852f282d28be3bb8775145d068e0d1963a855f03a41574ce999d2076a678c72f061933a60ec80c50835339e39782d106153396378953699bf1f845bd456b84b615aa66ece8d1eea07e47934cd7a66a0cd266ac45f08b23e7a669d33506ee09a419a45258a4a4f42668c30523bd316e20b868e930f261c62d81e703ca3972667c77b0f320e2c70d4b1ba102505a524cb1b1492079c0f28e54949339ec0fc8f1492db03bc2f4491f87ba106a09bca49026e247c4b64c6d88ce31b2663c1ef03e63962662c77f2a41330e2fd85f5154531ee2fd85f51785313e63d8c4f1ccd00260ad800892a30cd44a88705022d2f965c385e717c902ae27480aa9983423413383a2935726ac1d04479943a2f7423c49ab93560e9a340c7770eea1a0265ec5c3074132de7938fd903fa3dd2658c07900ea1732004c3af00112f960cf85e517ca1dea657c1e103be05eca084c4f83e23aea524c1371e1925e60b88c60835306a4889485f989e07c40f28f7885ff0bfc4bc45d1858e1742086c85f02190a26271946c84c34afc29b92cd00e61cbc1838c9b061a142413092b3091a0a241b88a48995b00a41444ca78de61c141874c9d8de61c141864c9b8dee483a43dc6f12a11)) (q (ReplayFast.packedGroup 6 0x3ae20c4c74d000a135c64e9338829308047404005a29a0012089c4d70e0a14dc65794c2800b0e4c00281d30226070426b87050e9a09fc3e5868127a632ba089c0050df61f52002c393039a00141c98611136902b623684bd094502060c287cc80c322cc25140058726171c0e08611010222ac00285a50d2602b497940058b8e02044558061000a1d3426d86dd0726181c30881c109ea14040898693008601fc2d186570f5a1d04a1a960e81030e4c27d874d000a136c28181d318d218440e085010f2a171c15082c3257e142c9e980810b4a169c656870906161a4c0c48d09192e34746258d191a1a039c0b08148831331a40c4815f02ca328a0c4c18903d633ac6798cf701d205220c4cc651af6351c1738c5a810300143a692bf27a6142c150839309f6136c28181d318d218440e085010f2a171c3ed818901ea30144c3814900fe168c0408e851e3e07e47b64081810239cc0f68f0a8103079c0f28e5e80ff020403f89d103e231620c4d2bf00ee330c28e85b70ee61de49ed894b146621ea0a0d0b7082a4322030cc3300c102b60568d2919c6080463a40ad815a33f40fa8c70815b079c0f58c8e80c30e4c303861103821c9c00286d70b8e136c27a84fb11561a6c05680430226275c2ce86570f9e1eb4030909682274f4c297890f011d02b61c986110d2502660c2850680c30e446684005872607342e385c50726162c03085a10b4a169c00281d30a06140427a84fb20e63f1404c80ad1c2e3eac7d48fa51f4639ec28684a10183202ca2340ad888a1d3c7e88fc91d1a20340c488a5102e486a04cc74d18a222ac291850b013234247d58fa51f464f6c2368189116a2164a5c8f8707220c1464a4099854202b422280e70e9e3b647e88fc90312052445a816122ba3ecc05a82c11f2900161c9850300c216940e9850109f602640f180c1000a1be465640058b4e2bac2e388ab05421d34628850b0b4a169c08985c50b16091c125804f18d200143fd814922ba02c4712411383c635cc80d81f503ee3a6c0a090128183078c63490730b4e16942d085c70b8a1d342c580e90e9e0304188811308ba12ac32786f1054a0aac3128ff9200237ac1c890c88de312ac25e804f01d21ffc40594470c4a3aea327c0e910bd12ae72081f51bf1117682281f51d5d044e62888ab0a46142c150814902250c460af8cbb1959044e0f18dcd208a27140fb90368183078c6ec904b03ea07dc7598141207502663a683930a0601842d385a503a6026432780c11c5a03942558c6f24ea3a82060c39303a601842d285a70a06026432784fb15d6140427a858b022603d4060815f1bfa3b8c1888e4909422f7a060c6f11a02210442188b322ba2164a2380c11d31044e2d38aeb18d216942e3874d18a222ac15086f108ba057c64f81128de3199c715445d809e039422e464f8cce406a04cc4fb0e9a171428185a70b4a171c2c580e90e9e193c255809900d6057c7018ef71c9e3bfc236850d103a503a04cc74f18d202643338e408133013c3a784670de222e425e80991c9e143477f4099abae026441b8842917341142868eae8de31d3c07486f110bf06240a488b5106f0cfc91b44ab89f613d428085c50a0616942e38c511156142c150883702be32ec089d3db2ac2028c0898269095520de63486f10293013c0a446f18cce4112327c667209505066288523138902660748098818311b495e84a28133444c1a189e680c30e4c0e0839303a61d342c5806101320504327874f1492330c060464f8de2330c66e41418e9a140c0a08e171ec63b44488882d1062457445c941f01ba03d4aee84fb0a1614747d181891f4905060a0874f1ee9050622280e7028111163a78e1e82831d3c70f8cd71db10266793874f1e2901861c9874d00c2078c0a0809903ca07c40f68c1518a2330c2918c4519fa14044e240998e9a050432781e70e9e02620a0ca491986217a04cc6f11986399a030c74d0726140c2c5806101ba039407480f52bba342c708850b0a3a13ec0828e2701323892030c39303a6140c2c58061088a0564680884110861e848ae928502810186685815900c23414708406180c21d3c709406182b2041441b87a110820182685ce070e9e383a222c64f1a161112689c7e70fba2a22685c15f1d821d3c7654d05820a05043d088411a031f9c1284cd79222459ca0f4ccf820a20da661c52118a132de2a49070986730cc9794caf98a24b340554c999cfa3a92649c429192502d607380b48f9b17d43e6408182fe0202475c7a711d5279631389e4948710ac52148cb8e3e232a396c1670e59228602a88a0906f056441b4ab9854649fa49dc4e52a01233e16088ce8b5700b42d5467389ae19ca394c729127528e63bc8a388d4b1cd4352421f8c36087a52fc7af157109ee397827a8e171c2c52f4c7da59a3262639ce951e6131ae7c482e71c31316e3f087dd15ed2fae0f881f51cc51be66848c7d03ea35ea1c9d1a90b8a1d3465785c1193231cc2e393030e9a31ac9e98c51257e31cc1c987ad195a46a43ca86f90f5a1e542ce8cce87c7330c54a85f7152d0e4e2e083e318b61d341c987992bfe3274aee439397d6466c1f185c10f5a16741c94beb8b820f8c62d87ca93af466c3e5483b9076275c5f5483b93ae20ea3eac5a50fa21f2a1f1c5c50e9a46a465791a9193a46a41f1944f0f95) (ReplayFast.packedGroup 6 0x69c17f917b017e171c88686130e764b0c20e94d70f5a17042e283f5217e0d8c1ac835b011e26dc48e835d05f228544ac8ca914110be617c80990fca28c217cc96105f225321aec9e912aa32a44ea42ffa29a069c37882ff034e170400283f50dce19c217fd4c9034f45340d342458fbe18220d3c709048a069c3ef87d906ba26545438b7b0c4e0bfa1aec5c101031f6404087df176502068a987df17862a1c3028080834f091438480bf0b8e17042e2835d0a62069c1ab94a319ea1f9452b864f0f310d761ab851f07ea0d743f2885f174230b457b8ab30a7a061430d842119aa175a1aeca8913e22f145ec8b7d0c360d740c28b5515b10c461ac835b011d09162e285c7017e1c2418882450fbe0d7a36bc08f0c131f644f4435f8e1217142e380bf062209142e285c70fb227a41af43118c8257141ae8310848b170428f8709017e171c2e282450b8e17143f28a5706bf0d6c2f4424593e22f145ec8b7d048a106c1aec35d06be023a1a4c7f118150c462a48311083502fe1a4890d017d0d268a683488b3b1074891448d9fea40242328fa8869302fc3d685c70b8200141fa86090dae0d24338873b22f64434390841d0b3a16943b087950db61dec98288ab091a0d8c387871f0fca29ec6548bac8e3f1f945b7470f97662a5c5ff8b89049a06146038a488daf1bc405f43498c1202fc3d685c707ea1c7c39d917b221a1074309859d06921c843f286d70ec21dec1b1870f1462193a387c5f50132258432746d7936e1b5a1a4c71f017e44342ce861322f6107439d940d27a618243d685c70b820fd463d87330efe1fe4406870f0e461eec1a4892d220641ec85f821f06c609cc567480d883a1d843bd8363101a2754327480d9952255432747f996e629c45b68b750e2e26ca399cc7b150e2f0c5bd809906d62d2238fc609017e00141fa86e78dce1f941fa80050f5a2ac45ce8c290c3610842fa809906c642fc8cd46e796f22a1463d8bd51782061430d877f0a7a175c3fb89370f761d2437187d3083a24e2338cc090c471f945d843118ed60c42304d4c9017d14c62e0851f981a10be3f28bb485ff0fd417f92f50b4605fc24d8bd10c1624f444883d7059655f205fc709017e1c8427385c70b82171430392f5037a142429a851f106d069e5448bd90bf61dfca718bd916fa2b64a908b4a817f02fc38485c1034e10bc4da81a70826170438480bf034e10bc298880c8adf1f6455145318b821c2405f81a7085e14c43ef87d90ce253143fb89410c762d22298c7df184110be46e83f50826306c2dc842f0c361824126856f10be14c2304c85f085e186c2dc8bd90c121dfc4d387f90e2e11ec4a2442f95121f9455941a7817e1c242e081a70c46261c217871f11820fd43ef8a7b16de2ebc39986e6885f1f7c38f88c114fe2dcc5df8627085e182c49e8891082e1064583930b159d188e38480bf034e56f4311880d8fbe5742311c7df0c4619c6296892e8c4753143fb83d30fb21f7c302ca87085e2dea0d3c7090b82069c5da87e52b7a30320d3c7092b7a02fc38485b9034e1812304c52d1755069e0d3885f128e185ca62910311da1f94559824d0ce1069e1fa8a8916fa2f645e28507082a061458683670c1102fe05f87b10c46152432081a72b8a29043bd4623817e203431189b58826261e2e0896d8fbe573a311c0bf082602fc40686230fbe437c497494b8fbe24be3ec8ba89227244cae846238e1202fc40686230fbe31ecae8840d1227539447087d916922f44585878d0cee0d944df480d817e170440688dd976a1f942098c0c901b02fc209880d0e1218162968604901b02fc209880c91731b4c8c0480d817e1c241fa84110a0e171c40688378e7e553a311c7211181090e1ee82428a0f2f645e286230a0e2b6205fc7092b7a20dc3ef80be90f7107c5ad485f8bf6313a2b7c52d0add20de38480bf0b8e171441b841b101a4d1241bd655101a1e6429a84d2901b595432747f98a7a443ca6247d58e6e531426f87f707a610b455f86ef16891f3e5c28760817f1c24ade80bf0e12170486e95cf0fb22f0c4ca83d30fee14b4a628ba8817f1c24ade90dd0b822ed45ec8b7d0e12171c2e283f5178a1f3c05f82458a7a1dfc2fd87a907ea105456c91ad126624b488194c5175644b45a5958117a502fe5e285d3176a2f642fd83f50b72106c3478723048a02fc3b0873d1756188c298d4c511ba19c205fcb7d161a0d9c5ec89f10db62e145ae80bf0a621f52122cb7d161a0d9c5ec82450a5a33a43eacbab02fe18223e7cbc517b22ed42968bab0c46269c38b916109f6427a3e6c4270d551eae3f28bc08e13453464346f98e2e269a378d44f038253aa36bd54f0c9f14d45c245d18e2e26422aec9350ff2566a291c7190ab9147e36993f51709141e38d89a6896729443ec8a4c895717d461444a18bee2ff20c4c68710990016002874d09ae4ce49e9874d000a062414887cb20ea4da43cc445da3164f42222d44724f626021c9c05112d900ae02880ef2242469c2e88a2900560d4ca8e84b3083626e4489439182f644e2188c54929d90bfe2a484e729d90626002874d09ae4ce427181890f561cac9e8874d000a135c99c84e303121eac188851f05fe24bc03b824a86231d3400284d72672138c125805720f90c1618a83210e19092e2e38672848f3a245f58f5f03da))) (q (q (ReplayFast.packedGroup 6 0x1b342a093bf0b8254ca519ca330f81243e9e98c8687570eac63f8f3f075e3ff2259c90f096528ce015879a875731fc1d583a91e5d289e13294c08b6715042d94a0981e2282250cc2e704e9282628e89d2940f171c2e2808e93e3012c0248e5893cf0aec86849d785a228f24e9c4cb0a6d2746777837f1fd925de0428976938f058c76246998e5e1a621cbd31105861c9c1cb48cb84e21c6417748538ca2214a19cc78f06710ece1b583b28e731ce446549a5934a449a4dfc4df2aae4c3c4714987899a261a4b9cbab093a2f4a31ac53f0c2a25ca317c7d90fba2cba315c6350c5e18ac5d146358c6a2e92229c4531f5126e69a18796936b1e3c3c98b6493231e4c2054987a28a12e2368c9951a290a6e14d86d10d5d25b6269879a884f2dcc2138b388847108c2168b4292cb132c25b439d8fc62df2141c28328d502f639780bc831b0e7421b8b99031a2bfa2a2c54524051bae29d86ea92b3127435248498a762122375c7870dd525463c9836b22e91b5624986d4929b118c821494b89ce4ee216fc77905bd0026071800890a7276c81a4475aaea349423a47cf8f9e214c7e0445788ae40a42309010928f217c7b482091e01251667d81e519b512ae3ba96290005128625085fb09550b7e16f83f2928304c409983cc8bbf177c2f7493d807200dc6ff49398eee593c1d2492f8116020c29b491380e6281a250c4a11811175e2eb8bb291ef296c543840914c107ee47b88dd03f6399247ec2c312a108e611c86cd232907a67ea81e9207d23de0ff88dc91db03ec84740ab85b602aa399d32f0e651f3e42987ce91bb3aac7be81f91e99135626a8aec88af116c22b900883cf3ad40f38f7e83e707cc0f495a883e73df40f98e7690a7214c6228f0f03ee3c1a42fc1fd04063c6a429c1e903ca3d3241bc1e703ca3962409cc791c99203670e8c771bed1fe67558f4d03da3f023f8c4fd226d1f562b2928a85d70bac7f68a2720191f3e7b981fb1e491c3e7488f2b03da3e4a142d32f050a4cca128c15904a10436072810c86bf1cbc64d91050a120b541688bdc86bb0d7c1ae465f8e1e197a3bec5430b051cce142833485d71ccc71482eb1fc11cce17482e51c411c3e38786650cba3efa387d03d0cc23ef22e8c77f0efa1e0458a427984f20e7a2c0c71b0ba1044e16b8112822b045405c86f30f8a1c3c3ef87750eee1dc42c0824b1a461c7e3378dda8e1f2e1c08a46f19e463f342c88fd28dd70d9c1fb86ea80331ea400c465f9f8240fc3359040822b41bc08a8c868c0b2b7c1fc8b888baf2b342008b6e8a63175c29845eb8996452a1c9c2d72af9045608a8b2d0725134e1e584d2888f0f2c1e48662822b18141ae85eb0c0a0e4c2238115087e065c0ee81db01ee197a2f5c60506ba181429883930bd623cc2968659032e07740ed80f7025e1b9e5c287968ce31b6c40946058c0a175a331c5350a66023a302c6050725197e3cb86d90991181629686050cb1182615992588c0b065c56545318a62198c3338fd28bd7538c1c9444788be111c7df45e985a200ca275c54309d617aa08ac1150ebe1e7a2ebc65f0bad0e4e64383930a5a276c3288531a09a19bc7eb439386be1ee42988bd924ae0e4c29686510baf19a43368fd48a6314c43ef92548a630e4c29686510cd2117c7ea452988062bda28fc7f707a50e4e47b8393183d141e3ef8c2c88831e0c4c843938c2a305a1afc6690cda3eda1aed0330cde3ee217fce8b040a3c9217cc00308f6031405942a381e2214a14cc2b113a5043e7af94b11f0102a650c8c5d021e02a2125cc7b19fd090659785f7164108e639e8528834f03a40728e2a82270a6419a40f98006131425e8dd6810301cc3ef82388057020401584410c220206089802b010253dc30388fd170d02060d3802b0eea0204208867d0ee2103456880030b8e17042e2824101f2014c028805500ae01cc48e949d0026505c6a18d5d1916348c66c8dd119660a8c0ac81ed097a310a07cc081034e090401581130b8a1704a298b97049644342d280f88497069c125424180561ddc0e0923f0495069e015839d01030904089802b010244342d281a700a2007c0108073035a505c0d182f912a90206120802b0b82020405c424b822600ac3ba81a70a5a195cad942418226242c01580b9048a069a11cc077138e27543ea89c2834f044c01586fb0de6171c29a824b0f9d04663038b86822717142e0802b190e069c2d2864918fa1dd43bb81d30382046408941a7990e489401540f98166567c0e78680817f09047e0402b8056104c0d3402b834e4bdc17f81a70f6200ac8bd910d07ba42fa015c2ff0a5a02fc17f802b0b8e17141ac835b11fa023a015c0bf034e10342e285c701f2195c01582ff0382195c1c887b106b20d6c04792f300fe25843ec896481f30bfc0d380f90e7643e207cc1a70b8e02fc17f840d1186065411c80f90a0e0d743259327170a1e621aec2ff034e104420680bf032a141cacb8f4b0b8a171c11c80f9145200742e088c30726168c29885f1003a103420883f506ba147c3f2835e872706542e285c701f24c9c2f44239834e065405f85c70b8a141c1c982388a6310344b6894b0fbe31ec4894507886e069a1afc50717550d7661d8b6b15ee2f645998fdb18690bfe0d38413034e243464341a7a29a0bfc05f8357034d0be63f28960834f) (ReplayFast.packedGroup 6 0x1bec382800d151e1e62009c40104e50036382800d000e010400b805500f21bec3ba87950026499c3068b25272256ca009c6f30f82005c03980070df61d840094041802e1e5c14887050df6367a00bc09b170e01640438007002e05ec07d84d7011e1bcc3e2800308f61ddc33987991b260af416195dd00820e7c0e181b11402328459293d3017202cc3ee82408167369c6bb8d891aba350c6598cf905ca034a04dc087000e071c02c86830eee0e8433e81cb259e0a2c650801702f603ec37987c10f32364caee82a927a618bc05c4087800e03ec02c86fb0de605e441c809b09ae1c1c3e08761010d026e003817901f620e43cb40878df62ebc12b4059800e005c0bd802b09ae173400681c51401011e0e28a011649005e3cb800716ce1e6a009c6fb175e423a006c1cd000f001c1e18016800f005c0438007000600f423d86f302fa1e5416287c101364e1400684d701fa58543398b470b62461402380f90f72004c05a8159100220c402c81331962162c66780b3036e447c48e8cf8816b19b466c40818fca2932006c09b270a021c37980070f82005c162817d0e0a1ddc33e857d03760fc426b80fd0ce622ac15785b1136e068c0e88ca726d2181c2968081001a02e448589548137021c00b87770cfa1a0c02c83a5181e078400b8683010e016433f93311272001c162879502fa03f4339860d0de6135c0be8b470f820abc04d827f268a278a04dc6f30f8219fc13f87e50fbe293452380b92cc6242c126896080b3005c003817d1185005e0438777016a026c00b839f0f3219f4341818a802f021c04d93b3000611ec05a80b301ee001c26b86f30f8a1c143bb879926d60c2405b8177036e2bb41f8959f11e6005c6888d8119de35440098059199502de5008ca113122c2c5c987670232092c6d3409b800e1bcc37d87950ec205f4001847b016a135c05980870f8a1a0c96680b72ad21f449e9809d26ba14841578a012b3e04b40db84790136257205bc6f30df61d8464340b5810e02d438286f30a060c3400384d70eee19f434187c10f3216bcacc839f016e05dc2be949d011e4bbc2e6890f257d02de3bb839f0de61f049d98705061a32844c48b0b156e2e4c306860703ae590448c8b05160e05fc3338b54816b001c3ca80870e0a1bcc37d87610f8205f4b0a80b50792321c4558c88816b001c2818795010e1c14379830d15d619f405b82fd0f821ddc05a81bb07e223ca05ac503000e1e5404387050de60c3457581a50cfa02dc23382fd2c2a1bec3b087c1016a1d3c4f18b9308bd02d66338cb91a92358405a82e9252e4e7a04dc1e3029a068a043c087000611ec04d81cf0165026e003808709ae00ac5008cb10b9a05c4001847b016606f4acf8680810f074c04d83c3000e00ac26b809b0df61c143bb86f30f324d2404387d10fa607045ee81d507460c2c109812b0c1e07540e086fb0fa61dc420d843b241628bc0d189548427148411b9582810f184404d8799000e00ac05c82a90db62f749a484d70e061ddc3b882250aaa172c30188ab010e08e43158212810f02e432880870dad08960ea81c10172135c38187750b9a04ac0b882f929da14b43158d451a4e362c65a8c63128a089217cc5210c0e1942154c67d0cfe579430689ca8427362c6a28a9b196906a6a2c865282571dc42e68cb102e228ba04dc00709ae00ac30682ae801b1f943ef896128b202e2003c79b035200340dd81a9001a07449c281d3194e1c143bb83f102ea1bcc3cb87c10522585400396450426594c5d2809b055204ac479409b809a000c01e805300a2015c27681a31576320c6708c49153e026a154c83901e228aa109c003007a368c6778bdf18ae34d46b48d5109860b9c026809a834b329c001867d146d003600681a883170be4acc400d801a1bcc154818b0f2e0a4433e867f22e2470c35a800d037e1c1437986830382344418681a52b32084a17ec0030cfa315c69a83371b61062e00686f303160aa60e087c0831719f43cb867f22e2470c14886b5001a06fc38286f30d06070418695992c8a062c22d82138eee0e94255867f119e06840ca8b9313aa23dc532852d139e270c28989de801b00340d4c9290cda1c7a006c611001a140c0eb418b8cde368a006c00d0315001e0038d0701ce31220c5c1d5177e000c3ba867d0cfe1e5c8b893652c8a0b245ee91c323e616bc29685b10316004c10981a919c22ec468d8103258106a60c58abb05521e5c16486fb0cfe1a0c60586530ca2078c3e9829f08762e9417e81a906f230144464c0b8df61f444ed8ddc980f194c21d8650980b000c23d87970522119cb054beb8b5a0542575c00308f61bcc34182c11c150bf638286f3269e0bf255dcaeb000523ce479876724c62aea22fc45f11e52f7e68881671b45233e3bb83a50e0a19f437983090ece23cc55d8605190a116c5d844ed89da233a5eec67d0d064dac20a9598977f4e749d34bb1800611ec9084baf8b7e321a3dcc00308f619f433f8d231a22598c9bb87b9185d28de6818d11189228dc69548cf9a3e057465f43038606233a5d2c2ab054a34b25d1c5bb117d1d563aa957a972f1c8427a870c96b7222c438834e9673286c2c14b218f5e429258ac657196e196257fcf0503da39b2575c4bd0986373a2bbc7170aed2b4615882ab1fc92b36002809c94a353a4a814a49ab92)) (q (ReplayFast.packedGroup 6 0xe368a69656847f13ec11f914d14ae586411fc07300f256ec8a6869b0b9e13d4280838d0a6e45ec3b3890b087608fc43c89590fca273c5d189c890f3291c50a8ba314451d9e8a6869b09ea14041c6914d00e601e429b917b087213d428087ad0e76084c165910d0c2645ec20e85f3111a1d9c50a853d12491d9eadf887907f61d9a492c961137624944d44879ab7e465c3f28954871b173cadd87ad0042009403b80790e8e4f4c29682131962154c1c691b48fa71f84516469b8c0e251a1c6c7ad0042008c43c87d307ca1e6c34d838d06ed259e4b389e30fca45345264967a29a09fa4aec6750cee28ea4acc7e513bd255e3f289c2928f28c43f289d48fa34f04941898a896b150425a4743834254e2382c6172239168674181f503e23972297c743295e491426d90f5057a16845db81710a5e023a2d0d24521ea0af43a185a10d9a1e543e888ab28261c122d0c5a114891c165198c868c6b138c31a428989c601ec14487049253170c0ff42798052170c2698278923b014402b95c28e0b460c1cb90628c6b1cbc10942d58e5e084c16a89d68a571e4c2fb8634810f1c1447983f5128e14ac4f48699190e190c043452b8e0a24744a387e71251021e303946f0d3214ac8d094730e8e021c24a494789da23ca4a2c73b07e124a659783f717a924763828b0116f624744944939835e1df2494c7df122d191632294d28eaf180c32387568e0b1f64382891d88ba23ca48cc2cf06ae48f4938914e922f1c145d083f717b1244e3828b3283a307440ed490f8c062612144c0c50c1a124c144457d8afa04c44dc879a9173443429686528e3b1c7445c45b58e4616d2467d14d161d1a66a3784d1018a4afc99c89750d31093e0c2853f06d610ac46787b7049d23de7e38ead03da3d42472c3f51262255a079c1db03be03cc12b40a5814a036a20fc8e5150a107c53948e5884a10ac5bc47bfa40e1efa115c5c1013902ae05d80aa829f041c115814e91ab088c48948218056420240ec04d237115be40e925c8ad70ebc0ac925e895b00ac4e54127812a049a14ec521054508ae2d082a88323136457640a18142147486588190dea08ac0c8829d09590e0e28c86f482eb05d4208838307da47dc20888e4844b15bc552417588220e0c97081950e5e00a446a856b05a6208411281750ad6441c062841109ea4cec0f09267260a1e7a472c4391262321a0bad107104204d40ba948526761e7a46cc0e501be3a2a00bc561002d23562088383220e0c841f6482186ea06648e04383818a1044169926f220e1ec4498845b070508fe11f89fc8eeb1e0c3ba423f938626844fb89b113e627d42fc823e88fb208482f443188fa10c42158b7c827f04141d8813e919f1e4c4b345b5a68a1b6c3668357059e1eb4a2c917b0e7616d4644829f018a289a446c7ad10bf13d41e1484981f6283a41cc1011063159409148138812156a3f8d2950c0e2c523e7c5490ed6439a142c285265e0afca7347c1882644623dcd18f0a25087e2fb821e8ef715040ff4777859a0d9c1fe8aee8eeb19dc3c7884912451dc61268f728b3f167c4c04767935e27a4200896e8eaf065ca0047558e6223922f4c2d50bd11ca627e84f304251c7e5b98401159d1aeeac78b7c8c731cdc31c423f883e1aea0a6c195047d03e63e7814d01f11c362038ac68e0b54fc5be84051605109e2168b3e8847108c21347038786463c8a846fb881a4802379c1850efe0d9c1ff87bb0ace24b437694fa8daf2b9c30546bb87f61b7a347c13d16911a0e3c789588d030cbc2da467f81e24692001c003164119f600192d08ce7000c3aa463780062e5a1cbc003072d00d600180348c5f000ca8d462b80061fc21c9c003072517b6001957c8153000c054430580060c12292c0030a49177e00192e88a2b000c28a40a5800602922dac003138911c600184708b5f000c34745ab80062e62151c0030545166e00194a28af3000ca47456b80064392289c003221113b600194e28957000c2d5445f8006428a22ec00329bd116e00192e687e3000c7d343c3800616d21cfc0030af10e3e001945c866f000c8f8430d80064ff2185c00327b50bf600193d085f3000c9e341178006045a156c00327d50aa6001838e8537000c3ab4291800648e2145c00325e509ce00192b68483000c48b410b8006042a11cc003217d089600190b28427000c38641ff80061dea023c04711aa248a0fdcbb329ca2ea20f9c46d094507ae0a98151004e020c06d41d1a8ee010a0e2c813291503be00180ef08b9069621290688347068c79e81f503e239820d1d1ff1fa9062e2148431169103e63e780f9128e3114783414d83ee251a0a4c149029a080c0fb820b1cd105360a481f31ee607fc7454149829a062c0a48f68831707ac0fa8e6e829b07cc7e0412b80061aea092c17f03f504662ef85ec810f1ebc04340618c1a018207cc1eb10bd034e1b594c68173188487e40b78f1626d205ac745053502ce3d78be481370ac462340878c0e1ca2030c371147101663148bc6808f18dc2cd4041855a049200bc4bf11b1003601d856a800f01843f94003801a000c23d87030de614240208007008e003437987bf002e014402980790cfa070c0d88a01223e2c9448e858b1b4e33e466c8c8b196607e44c683790702264c6a14047808200ac006801700f2011c003400d802e) (q (ReplayFast.packedGroup 6 0x13863f7939a870b176c60642ef856a0d9c3fd87f30fd6212c350880284bb0b341fe836704e21c6429e87850ffe1fcc405884b09c2047422382ef10ce21944588877003241ec1c283d92616061c1d686a10d22097423f87e88d431a8414b4447888e02c2270c2cd07fa0d9c13887190f0a25a45f181870161111e1fe809509c2111a23ec2710e321e145f182ef0ac611f22eec62d0bb91a962fa89088bb7051483a80108a8f567490a44478a7a0b341b3896907b2225444b90c50fee417c2b285da86b711ec82f43498a8e0dd40ff4145828a24343e08348828b1f743f3890d176901c65ce910d28b205143218071171d0516a2c8a75173a0f945ca917b0e761eb45bf872116f62cec0388b8f29ae139c22e8b8d10e60c145648b770a6a553c25986b5008e15645c48b01088e4012038cb9d221a20745bf84df0b9e194c1f28b950cea184c8bd873b0f5a1c8459d807116ee1e441ad954f0d6a1b6436d85350546198c35286b9092e1b9c0a28b0119a60d943bd8b890bea26921adcb3b16f60d5c1ac835b15921ae43cb86b50db215643738b00903b14b45ce47d38a9253fc00f47cf8f9e1f9c61847cf99be2de23d9c5bb16dd1db6373808b0d2d15f6099857c814f029c88a42d185a23c722b4c783233215a2085c10b022e075a3b5c1dd03be05cc98145a3a0ae0f4a22cc24d08b23ec2297c16d22710ce646983388a4705b4981441989361b3402287990b46272c84083cb168d105e20b876d17fd105e5d687b3175a1f3c5c1852f152a10843e9841915ba105c58985230fce2fe41f28bfc883310643e9452f8a5e1daa3e9cbad0fa6446440e48798dba53a240ec7e717f91f4e3f28bfe8f9f2eb448687b38fbe30023b6c7e517591dae5fe87e7175914be21e917a895f12bc29741a7834e3ea40738e1c8ecf05c42e1470b80e60a4200fc01f125109e600f827885ab007c16a4699803e1a62383c01f0f9d17a600f85e88de3007c46246e7803e25b236ec01f16cd1b5600f8b388d73007c503469b803e1b5216fc01f05bd046600f8118888f007c2234697803e1b9a269c01f09a5045600f81148cc7007c331435f803e0d7a054c01f01510c4600f83108c9f007c3274353803e0d4a326c01f138118ae00f8cbc8167007c0594479803e11e22fec01f0d2d0ef600f83bc817b007c05e45c3803e27322a9c01f12b5132600f876c896b007c26444b3803e2e1223bc01f0ed510ee00f8b5c87e3007c59643e5803e2c9a1edc01f15f10e6600f8aca871b007c52f438b803e2aaa13dc01f04f50dde00f8aa68553007c5504289803e1c2a122c01f14b108fe00f85c283b3007c52941a9803e293a09cc01f1495023e00f89bc8103007c5204079803e28f2030c01f00c101de00f870680eb007c5104073803e287202bc01f143500ce00f803280ab007c04740538e420fc423b821280a30814787402583e23a02010c73b0425007e010861111f6007a011d4f303824462010c245003f007c010802300ee45cc2594023804645cc01240238b72008c2e7852d221a12d40d4402380e644ec011860d128e44548d0875712fe19a433780510fca01e2028c5b900ae014c51189390de1008e89d823e8043007c03a8023010201cc89d8947003e01d4011808100e614b489d866d0aaa1d5c97d91a1004217f44fe8961137623a44bf8a232b76291c24e89490e760fc4165911502fe468402b805500a2014c8bd93090482107451f836307b6235444a8e851e3e3e6489880c90272248c35c881c804325fc33695bb0fca25644e787572276015c029917b11aa00844aa849d1e3e04f44cf4081ab7617dc8b98a4703b227f445f808083b345cc29680248047007c011801f00e628d446d852d04fd01d600f807500e644ec0ec965684ff2e6c32c91a083b301cc89d805700a2014cadd81d9148e28c44c1897f0eae180c4fe8a2312c212747aa813d13510766039913b03b108fead3894683b314b430687e5128e53548d0807992fe56ec02b805100a645ec46a802112b225544e7849d1d623d540f68fcc80e701cc03c853722e612ccad387d3146101de89d965680eb007c03a802300ee1eccadd80250a5a4c2451d89f9117e236c50f407780e601e48b98a3f092601dc84f853680ef1eb429687470512293203ac01f004601d4040858b2b761a1403b80790c1a45cc52388bf13fa14b436e8a4d013a1adc827408191b64534511407580ea236c3f289ce80eb1ecc012852d2b76255c45f89588047015c8b984b314ae14b446d849b1b1a281445f8a24803f008c11f914d2cae45343d695bb12ce1cec8bd910d213e14b4309801f04e6031416588d5004201d44a3897f0c8e32c4040895900ae1f944e789c9093a16ec2fd9046810332c402b8a47142a27a45118961093a16ec1268fca80eb25743d384df00ea291c50a8a3f12f61cd4aa394c480eb137c4ac858111d6238c82e87e51391007e4b3910d22f64ee44a58439003d00864ab89fc803f2354010801f00ea020447a81d881031eb4010801f00ee1e6c1548399010211da03ac0750042007c03c85cd0056020632681dc804b09fc04089e2804708fc03a807300ae0084011802500a201dc03c84ff092a13cc27e838d0f5a10ec29b891d2ad24f4c4c1862b2a1a32c42a9879b03fe0aa41f2837719220e2c0ef443b8f5a1cec8bd83052819) (ReplayFast.packedGroup 6 0x366c26084a280bf19e433a8488801f003c68781591992057c652810702ca35fc0b38da100d6055461f86790cee19d4444814f2542162c2aa857f1b3650a46cb400f801e08446648157035e3292007c06300d619e4676800f1afe05a40b0815b1b42329466487a5242e22246d481e30432162c2d38c811b36016e286856e801f33b40078ca502ae33240b18da10206017c02d806902aa19ec33c82811206212c3f480971902061c1188d4e85031e546d7806b00d219dc33a86c2801f018c02f805b02aa19ec33c81c318aa0254140800f199204143f488070161003e0e18c55242e078c10c8c8111861a246b38d3305ce003a140c06300d20974428880b0501097633d867506f20e6c12e42818386507c62a426d83863152135c1af19d9097613b8d32846319ec33b8292830f03b415d92e514222d1c99889e70d59060e6108a888303103c218414d91ba047608e820103fa396a08ece6f040e3c1a061c353059e1cbc678830901860a0402a40c7866e10fa03ed1d5219616ca011c561255100662a8803280231c842718512800b001429680052b7a008c00880050bea1a14545801900fa2c445f892150e2e1eec56d83ff02ea2e0203ec011000a17d401180190d0a2a2c03e87170f76031c08e8175051104761188abc818f48542038b0c80fb004400285f50a7a1a1454587a716661c1447088e710ee44cc03e8b6b08160634599836515ee4ebc5d0855b075a4c2a03ecb3302ea03141448bd9023e52cc5b540198a7a24b488180190e0a2fc200cc53d125a440c03e893310ee00640638adb018a0474135811f86ae0b3ca81411d82ea2e044cd8b4f07762eaa063d5411259006629e892d220601f4204801880fb1c145884019925a440ca6287170d0a2a2c49988c917e624b483d910310ee24d4434853d1622280c138854700fa120423f80c7023e04740c68b8100320b3498583851336232cac683ad012a0bba08fc87707120d945a740c7823e16f42b64023802217d429e86851516173c41d8023229a031c5888a03152627fc5f881850306060438b8b8102ea2b6c204921504e2151c03e8935126624b4240847f10d221dc88185d50dda232c8b1958d01620acc40587ff0fda047c13640c7a29a00442fa85cf1076031c8934023800a00440a680230b9e20ec91880c791c21fdc49b88770b9e20ec3428a8b04ba08c44f680c715662fc426f8b1f174205d40c3926916d508c61448175046214a45ec4231a42a08c212ecb330fca2c320a6c5cf0cae20ec00280111f02184412e8175029a0a2648b891284bb173c41d86571f0218440a683f5275e4b8414485aa8463101456c4187ac222cca0a6c5cf1076195c7c092310fee24dc7bd89ed018e07343b88ab2818f2f6437c8baa816b1e9c24f4005a29a001405a8ba1073a2e7a05ac175016a09740c38011018e08c40bf85f90e2e102490a8567126a1bb426f886922c62fbc1a18baa818f004405a85f90e2e09740c386851516031c3dd893310ee0534138828d169e49a45d5428d830e004412e80b5029a1a1454587170bf2031c4d982710e2e1eec4998877051a29bc9348a88851b151c35a947906c623fc4d6414d8d0a2a2c38b85f9018e1eec4969103298a2b6a063c40508122b6205ac25d030e30f45f88b6b002214f41468c3b02ea2bdca6280b50e8a1cc426f87a711c6238486288811322490c60f86b50d5a125c254850f0a22184c31880c7156610dc21d814c851b2dac1b2853d0d0a2a2c33a87a719561adc40288f1248605d457b425d8f62061c008853d0d0a2a2c33a87a708b6097461e8af716d60d941468c3b12d632aca43428d8f62116c57b828d0d6a15645ec428d8e9614f433a87a7248a1ab460f84970f265594468861520fd09763d3868500222a2c29e818704ba17e490a8933126a4314146892d220621dc43485470d6a102413882ed067e2d945a5924512c62d5c37686a4867f21dc4c892692ab50bb65b4926917ad0a364b5924b16d109763d8845b04631f8457a418796621f9c5864005851a001458640d98f4e137c3aa4005800a0a345eb4005851a176c1e780110d0a2a2c00293af01b21f8457b40d98bea0d9c29e86750f4e1ddc06c907b100a4c2c0c3886710d221dc49a855b235a0eb45b5418781b241ec985853d0cea0d9c3d38805059a09c438888cb2b1a111c4078899086a0eb44d68bd881b30b34138871106ce23c443288750aae2fec921958d0712295435e86bf023e0972002c0d900220a342fa85db079e1a1456c82710462267400286b50772468a06cc011051a17d4308871106ce176c29e868515160bb4881907b298a2b644f589ef175609c41fe82cd067e0d143bb930b07b22a2420e818701b20a14747844501962f8c23e8817023e15a424087fe85db23c456c874f24850a3600885db0fce0bb2002c61106c21cac3e28821083618441468361000a272a1b0d01f227e3fca146c28d06c23f8a176c2ed0893453461e42ed879e1a1454587170bf237243dd893510d21f8c5988af52be20d9c16689ad0026112417643858bf20e14a4c83671621176e83a8c86870b527c2b341458bf21bca008c685070a05145c5868500222c643c287172bb22ed406283ff059e0d5ca81826b16a649a443b89330bee1eea0c6c1950319051658c817516a605146068ae106ca17dc4d683bb1769))))) (q (q (q (ReplayFast.packedGroup 6 0x2602024c7a100023324025867b0cf2040402487e903c607b404888191901013e0008cc90cf619dc0bb84b515da35fca508d4e8093000466493a5024257541dd87951afd00de00a8d0f114e1e8444f803d0002332401b8da1009e017c652817700b603a403580491ace353c67686f10ad635fa02dc03d113e00dc6d080011992012c007806f00d2016c6b3406980023324025800f113e00f403782a1006e368402f8ca502ee170a02fc03d113e0054687804f006e368445387a100023324025800f00be01bc02d8d6700d21bc46bf406980023324153857b1a9e0c646c8405f802a343c44f88290002332400780e518aa20e42818da480b70ac41598d7f0f2a36ba027c0011992012c00781ed03de32046c8831f1ace03a403782a50656353a01bc0151a1e227c4148001199200dc65281010ac64b4a024c0e5036e315201bc03d114e227c00a8d0f006e33b400a8d0f037619ac6d240378f420004664804b001e19ec33c8ccf03ca0414396858b0b221fa46d48d9b012e02546408c550a4e49c411b8d91027e353c18d90b91ace36bc07482b300dd0056453803d002a00dc6d085630016329201bc17b115e218401d80150aaa229c459889d0002332433b867501f6135c02a8b250542162c36180ad1b5e366c36e8aed006d00ee0008cc90cee130c26284bd1b4236bc6cd817b01f6064436e8037a80a009e6a78d7f157234ca00ac89f1052000466480152552329200ac8a7007a002e0008cc9009619ec33c81c3035e31546768095020a1fa2000c00b004e36a400a8ca5020e00046cd92a11b4219740e38da48003002c00a8ca5242e086464088890b16078c0138da9042233b40008d970cf212f402d80df04d90056005821119da05b40008d97007a19ec33c8103006e08646408049012e1fa445381651b42017c2aa8a770002365c33c803d001608446768103006e086464080490cf6025c3f488a702ca368400a88a90cee162c2d380ad1b3500de005821119da040c0008d97001e19dc615858b006e22d40568d9b0b4e36842b192c902c900de005821119da040c0008d97007a19ec33c885902ca36842d3805f1b3615940278da50fd602540e58c54804f002c0b680011b2e19dc10e8beb242e30ac44d8d9b194a162c6d084bf03e64f5c0ac400b8002365c01e867b0cf2343c00581e3006e32940138da9046608a46408ced0092038404b81030fd620549db40378016078c68780011b2e19dc444858b004e36a42d28233045216b46d08c8119da366c26180e103e6229440b93b6804f199c687400b9a1e485c65280011b2e19dc0058da1098619942b181591b52229c44f88b31052027c9698ced01fe43fc629858b03e6366a005c89b000d000601d8d67187e13440008da10016343c5358211054233b414581e30432320407180970196205c452885110ba08c46a782bb056e0af46bf8d331b5e057c03488891949002e0008da1187e0a2c01d8d6701d200046d0817109a2078c005888918c217346528ced0aaa31b2005c0011b421694003c6671b510006268803b1ace003c0668d0f001600dc0009217194a033c0b78d7f004e0ac4074804f097e001c400858b104a16ec0a980ff25a5001e33c8677097e001a067d21700aa43cc07b81d6806f00e401b8ca518aa05ac026c0f700a900060008daf098e00ec6b382b3019a343c0a5802680030334687803b1ace30fc06780011a9e01346cd811102960ac41558d7f1a6605bc23885de8297013c0f180e9001e19e433b88010fe6211c45984a30b1616344448da9194a08d46c8844f2ba9044601b80d789fe3152026c46f281213f40264001854a0002067c0cd019e343a026d37f0d5209942398212801700ec6b380cd1a1e021404482a1001601346d781911a9e0004067c4bf004f366c2379277004d01360f182a101d2003c26380011a9e0aec6bf846102b622dc9f3400183c603a40078001190208cc013c6651b510006026867b0cee0a4c425885d0fe6205c00080ca80170a840448085019a343c268803b1ace19ec33c90f30296054490b8ced004e03fc088858b194a033c01c8d7f077a285c6d78d4f098e013406b800b1902025c3f440cd89a200ec6b3800f0cf619e40b68a6b042203ec1508ced019a30ac8fe92170b16009c07f8111194a00e40678d7f077a285c6d78d4f098e013406b8c8101c6025c69b40d78cf620642528d9a819f329433b8675019e36bc16181911a66035c6a740cf804e162c61f86790cee131c0ad89031166128c2558d9a819b084467682a102da00ec6b3867b0cee086c10c8d911902038c066881710ba22dc1498d4f057613546bf815b1b5d00ee33d867709a203f40a78d7f019e343c0b68a6b027228a415082bf1b5e353c699803b1b42056c48189051096213c14a815f075232946c8821b242d00ee53582bf1a6600ec905888904362c946528d910aaa113454d40cf829e35fc0b38889194a19bc6d0876712f20a8415f8ced019e34ca0b3c03b0cde368201dc1710ece04e415082bf1b5e00ec699414f858a059a067c0cf02bd035e1bf884c807700ec33b867500d2053c06b88ba82cf134407e85b082cb130c0ac415f8cf619d41bf827682b719dc33a82b5098e1b0a0acc6790cea158c243414f8b4e366c027800f00d21304a1b406b81d2359c15c85c280d319e433b858b0b4e) (ReplayFast.packedGroup 6 0x25e16684010c360614844821f07b21fdc3b2893713310256273869b0b9617fa013c50b0b16194c886809f07c6025404b80270936125c11285bb00b21e2c060409f8b16142c329910d0c3a027c29f80ad01622acc2fb80a12aae009c470849b11a6125c2ca80c18f2629ba058c0ad013e14fc26f858b0a16194c886861d0f161cdc45f80270936125c1a840ad8b16142c329910d0c3a02b4013849d0c1a25943349048815b16e402240a18bee1cd424e8048813f162c2858653221a089204bc78f093a0f8c04a85bb00b2089204aca970fb22a62048c6b326521aba037c06f01c6388a037ce9701ce37d2036c7a912a101ae3d787d280d30f3c368403b818a00ea02fc77305a9016e3d88348809f09ec0ba404b895e4c5a024c617137d00f64868514807718341af403993561b4c3cc4037986a0014616403198721f743f08c3a804f2ab43ec8aae80471ae42db85af0a9609e403c401587524e84413898a801f1cfc17e87608017132422d933a80131c9c249932d2306138c306850901ee136402a85cb2ad9001e26b8b248003001c652800b1b42016c01380091a1e00546d28561000231540d8803919d900060058da1000e329400a8da50ac2009c0048d0f01f600c402d800119920404024804b001e19ec33c86770046138440f8091012622cc64088190076036a00ac01509f6365a018c1e3004f00046648007194a04040058da100b615c441680011992001c6528dd50016368400a8d97004601aa005c007001601a400a825f1b2d002e01880271902002c6cd806918aa00546cb84d1000233240078c3f28a20a8c27d8ced044236940938da88063009c64080f10016366c0008cc9000e329400a8d9709a219ec33c86770a1614846d48593094e22ec4548861106a244459482091a1e36440bd832b00aa55346a74027800233240248007194a04040348c55009619e433d80930fda0302005c06918aa00046648007194a040402480151b2e012c33d867908de4fdc6d4800b280e162c0138c810126081c8b24027806200546cb846f00d231549fb8da90016501c2c584fb1b4a0004664802703c607f433f8cec806301a462a80151b2e11bc9fb8da9001630fc07280e701be343c6b38c8109e6233418b829a804f001c652800119922444416866122ba343ca0f945119d9002e0008cc9000e329408080490096142c28e8c8101be024c1038030800f00546cb80d7002a365c02f857f02ee13440008cc9001e19d4003800b1ace1bc407e81390b8628a415f80271afe36bc6a78d3310b6218426083af109e20cc6cd93c1284e0de42c5813501fe050a005c00700ce00546cb805f00920cf401b8daf0982366c27d846f1b4a4fdc6d4803d100e002c3308d0e807b00546cb80b1288e025464080a119d900de036805f02ee00546cb84d10cf619d401b881b007a015402782c310b634cc4278a18806f001c033806d002a365c02f857f009213440008cc9009619ec33c886110aa013c07d80f11a1e32040048093006e210401e88170fda03fca42825d1afe1184128403d81f6343c00480f11302320201bc0151b2e1344036805f10c2013c0788c8101f6343c0048d6d1301001e036805f009200546cb84d100023324025800f0cf219dc03788b31096009c6b380e70ffa227401b8daf009e03ec68780071b3600f4251403780da19dc33a8036804f017c0bb80151b2e13440008cc90cee1bc407e85c314520afc013406f80da017c02480011992012c00786770cea240c3f980e501ce343c6b385530d8636ba036c0151b2e017c2bf81770542170c6b382b105660aac6bf8daf1a661a54415405f802a365c6d0806918aa017c035c4fb1b4901a600a84ff1b2d017e3358d0f04d6016c02480151b2e13440008cc9009630fc33d8679020a02543f5882d0ae2078c0fe81f91b520a74640405b8b1600546cb80011992163c2c88da90706366a024c0150222365a01ec58b0f7900e60008cc90096003c33d8105007219e427080971902048c40f88b3012219dc62093bd03c636a4a7c94390077142c2538d9a806319ec33c91aa802b19e433a80150062368426184848063005433c8675090a135c01e8d0f02f603ec02a82a10062329426284bd007636bc6cd885b0dba50144278d7f02be34ca01ec03d001300040048cc8807b00f40008cc90096003c33a80491afe1bc46b3879501d236bc3a784c50c1101260188ca5002a000466486790cea01246d28565090e20bc9458c41098a366c1d7858b1b5e42e46a74049987e140427a804908c2112c6b383051b21012633c8675002a140c62a8485097a366c2628daf09ea03940188ca500023324080800f187e575cabf810d10860de41bf82e1285e34cc1cb8c810ea62822018c0150cf219d40188daf098a121201bc74f0d8100c600a86790cea12140bb867b0cea01b425e8d9b0272359c0038d0f007603ec42d9405109e34cc13a82e704d9001e0008cc9000e00260f281ed03e233b4640869d1b51001e0048c8101e20fac003400982ee04e46b384db0002332401884b515da35fc0048d4e806319ec33b80f718aa00c46a7859f052500c60188519000d00c6353803126fd005601e8001199222bc4538859113e21846b68843105200546878037097601b403384c3098a12f46d08daf1b360124652804f01e203dc6408c5503da)) (q (ReplayFast.packedGroup 6 0x38c7d4831d00c5019600a8f9b006234a40904063862609ca00ac09b1f6203740678e8b01c63ea40318065002a0c847e083a900ce0a5a00ac0cf1d16038c7d48d290062026c06e801501ca3f1c07582bf09f209ca075c031002a3f647c981110311039627f80308137033c74580e31f5200c4378809a81bb005406e95b901ca146c39f89d281cb033c74580e31f520054adc80311a52132c7ec80dd09fe09cc28285031f8e0b5c18a90731f82303c7c9868701ca1f4408881d90a6103961d4810d1f620b1402a40cf806234a40678fa9064603aa067c0cf002a56e4072873f1411039619e8031002a033cadc85050ec22822067c0cf006234a407280eb1f51039606780311a5209cc19e80e51f62018c03283291f822ad41d4884524b5039606780311a520394075c31704e503960728fc1006234a408e40e59f5200c41478015083a03943a681051f260b0488584ff09f103960678fa9083a0a3c018801506660b3c16b84ff1f8e03941a08347088603fc7dd83031f2503963578bcf068a2b4a067c3231f521cfc3a28749002a3f643a78c3880cf212c442844d078900c670e88d900ce069c694803121261cbc96280ee8063019c83a8067019e005470e88d9141203947cd95b90d6200c2072c1a71c3a0c6c46c40cf86ae069a033ce1d11b2069c00a80cf0dee1bfc18d8f9b063e3f04072874d06b2019c357847280cf069c00a8fd900ce01947e795b90d8a240c4258863052e096412d83a907623e4c7d88f25029e382a072ce1d11b2033c28b8c5f034d033e70e88d9034e34a418d8323062e0bf47cd829b1c3a23645048fcf034e00547ec8d290e5214043938fc71fae11b406784d71faa157c24188af10c2218c12c825b2be63e4a067ce1d11b228247e7846d002a069c7ec93390a164f8445a8859297251ec7c940159a52136400a8e1d034e23643af82c726760c6c19183171412145c87192e2802b34a400a8fc1019e3ea4071811d1d15033e27b85050609005669484ff1f8e13dc00a8139058e4cec281874b0a0a3f5c13982fd06263a2c7cd810d01361d9c0bb8f251dae08143ea409b8a0614c200acd2901ba039427b8fa901c63a2c28281230a063f5c20e84ff1f8e13640318065002a03ac0908f9b021a0b5c04d874d0142033c7c9898b10b6212c6ea886b06960b947dd81bd039e3dcc76b81031061033e3698286813713647d480e31d16018c072841d002a03ac69481211f36043406e84f70a0a048c38084ff1f8e019c5048fcf25c611b43428485115e21844c58f93019e026c2698fb08247136433e830b0a6d04861968120813703ac2818fd71f52107469484ff1f8e033c1bc812f1dae159404d83a91f36433c090c32704e5033e99782f7019e54ac885892e802b3f0415e82c905863e6c7d88ab51f26044400a411d865e0ca413941119f263ec41bd89d9039e3eea086c3b107523c940b78fb081cb0374694810d11b23a2c70e80e31f520bcc18082fb0ebe136429b84ff21560392086c10d018a069a086cd290e5e0b3c185933a820b04147e3833d09fe069a082cfd91f360cf40d3806300ce1a1c07f82e51f76073c0ea81bd1dae3f5c7b981030aca4b2424540ff9fb21a1c0338065199a215c45e86c681cf06e407340fd968a03f43f28b6081fb03f4ade8b5e81fb1f9c5a240e98d1e2eea073c1bb0229013e073834e8047008c1e5812f2401008e01186710cc500d63288c0722f5008e1b6802307420e940be86f1058222ac3ca94e9114254b2011c177009e135c1b687b10266485c16c8901033a29dc18680350a6a008a027c4d706da0654074804f01ee09540eb40e982ee04cc1c585cc809f134c1d0402782ee0452008c0ff151203a40278a85004e004403ec7ad0f3604ac02288b90c1a4f4c03e40e9802203a4027913b150903a60278a85004e004454387d90b8222e4544404f8022013c1158d12809f1a4c83a80110c1e01ec3ee8a8920de1e5c3df841323a21ad407440278022150c01380fd020a2a14086822b0b0615cc082804e821b44540084105802244540138011020a041e0cf82410e761c840308002820b443401340fd8c060042013c027002218040c14011820a00448e681830022139c082810d150e1f8454287210042181c0d08074809f1a4c5424011820a004408380fd14f604140838a7f0bea53143fb8937021a2a1c3f08a850e761da45309215009e296a086d1010209041e54487d922022a1a013cd131509004653d810500222a14689802714f2138c3a386930f621cac8b4950d07be084a013ca7d0b7629fc28587dd0ca622fc54491e91505004653d8a7d0b7629fc082801114f2009c39c88bf150504168a6810714fa041448f8a8514e229ec54385fb22f6107447286df14d1041e48f8a85020a1cec5388a7b020e2a1c9e994d7221a0f9453c8a7f0c262a0438b88e5134d041e39094ef22f629fc9e9841d14f2531447391330c2241d4a888a5b26162982082ca8901ff1f648a68a8681fb4f4c53c40f18e6202d2074c41d129d03968fd912881c30474104820b0406394206bce75040e3c32067c3311e820cca066d5df1fd20e0481340cb9ebe3ffc1d7902c8183522c63c8e4303e20712010c7ad004102c60588be70c2a2f82058c61d0c2e3042056c18114ce29a2001c19b0342559c00140a188a2114a04fc42d0dad) (ReplayFast.packedGroup 6 0x3ee29280ee80632044018404d93ca2782003c17b000e03ec26b86f1142e013443c910a80ef1f940b340558fb210ba026c7092246001e026817b01f60604af78257042a043c03b815b1e92135c003829300aa134ca9c910d0e3a4d6c1608355023a2a341388f2880ef05ec07d95ef0302133c03b8a17052621e4143415b821e05ec07d8257042a0604026899702b6072438486f1000e1554a9c826b20223aa47798f7b25524abc9f2426b8a5a276a0e4c0fb0302466a087c0fb0302043c8cd8708821f05ec47780fb039a07240158257042a06043ca899709ae1bc413b8007142e2944a92917904c209ac087857527750a4e384909311990a26144819c851b2ee43f2823484d709ac07d83da84d71cf40ad8997010a0b1425681810ec2073423a9412809b013407d826a85134674111831d043901364bb817b118605ec12b83f505120bbc344804d253616fc384428982f6095c1fa83ee850f442c4cb952c84ef1db43cc826b89ae134a07ac69d01e909968078463204d08164a68faf08ce401a0f7c3bf1639039e0d780e683a31b2c3cb4107820e247c12d4107820e22e48868649051a24341358107050e0f940e881ef040a0a241b580730f4e09dc20c853d298a1e0c8e5826483df4434324828d020e0a1c0398277298a238443b890d04d600441fb836707ca074414483bb0ab616d40f74107921a0a4c8d0810722290a4e008827729ee0a4c2dd826b09da07bc144887321064434a6e82651126184c19c828c80330b5c16d801880f30a44062872f09d213941688078851b0a343f280108487304c41b8afe823b2b8cab480b0821f1ec408e824303fd01f630184ea80e7170403e405f8a9a01cc02f41058bf617dc20b40db820a034206bd57101b50196087806501ad01b633a806c8117022c04185c70dcd0ad613888b110ee490c82f855b07120ad42628bf48637225c41f87f71126234c4c793630cd60c6a18ec53d0c360cea18dc13d0c42083211fc37106de08fc2378478862f44540cf806080471034011431380e61422186c0ad087e3ed2183c921043d02c64ed809d221a02c20adc0fb02b505660ac8258840f01a412741c387e2021a0adc15b040e0d640b984d700a9056e0e381c30f7a33940b9815b040f505c38495692bb9025e2fb8096809b4a6c183935b2a4613640264025840e0092185c4db02fa0152184c22306d646ca181c71f07f61c32051c0a328650c062d088f6803f16ac21f40198f5e006400f42fd8bc611da074d14d01d100de8a6803685f74534ad742f7a29a1f3a038d14d00e1021e8a68086831745340c541fba29a07ea034d14d00d10bce8a684a085df4534479424ba29a092a176d14d13b90b968a68c7a85ab453438942c7a29a1f2a161d14d2c650afe8a687c6857b4534a9e42b9a29a4bc215bd14d24ad0ace8a69188855745344ca42a7a29a2f2a152d14d18690a868a68a12853b453456b429ba29a2d8a14bd14d16910a568a68b588527453454e428da29a2a42144d14d14d90a1e8a68aa285034534613427ba29a2cba13cd14d181909de8a68a9684eb45345e84273a29a2d32136d14d16d509ae8a68a7484cb4534556425fa29a2dea12ed14d1751096e8a68ab084b3453460f4251a29a2eea127d14d174108de8a68c3a846b453460e4233a29a2fb2118d14d17b108b68a68bf0845345345ea4225a29a2bda111d14d173908868a68be8843f4534616421da29a30a210dd14d178508668a68c368427453457d4211a29a2cca102d14d14c5080e8a68b228403453458541fda29a2ba20f9d14d15c907be8a68a5c83db453457841e5a29a2bca0ecd14d184507468a68aa88397453460c41c5a29a2d420dbd14d180506768a68c08832745345d94191a29a2c5a0c4d14d15bd061e8a68b88830745345ed415d8f662dc208cc0752b2e04641f984ef09e20dd401941018f5e153c13740f383b605e4079400d820200320abc15d1e8a055c777415d82ba271a0c0c223211d009e0b9802681bf453406785fb0bea31ec8a692f107f22e3a057c09301be2024057416d8f260162066c0cd13f505ae8a68ac10fca2afa067d14d019d05a639f84b306221d820b3d14d0d7658ca067c0cf0bad0596116966082c3065c1c641138e7e0c44089415f838e06bc2f7415b8966553a0acd14d156604f45b5414fa29a1f94283414da29a1f943ef8ab28297050c2dd8b6f084e2ed20a1cbbd168210b45b8413f8a3e531203cc079003d015e16b80568143028405f4139857e4a9a09ac7470c6904ae0d080ac824f107c8ce412592e62ef2056c181015a324c59e84211695048e2318c6b069904865ad83c6823b05c42ef406d8a761e0c03640ed81da283a088c65710764102086c423172221ec5e241059f22572416489408207188491440e5849a039207fc61d0df903ae0cb941a816b19dc39a80b481ab09c438c8785112a224c434887722c656342ad838902c245aa002c005179902ae0c980d5015501260248669117d02563018094813718b43c987a3049e1ed404d40e586d6109429f862d030a490441e81a4805f00bc096849481c740c410a8fba81bb031421940cf8c0a0fec2038ac481370dac215853f263e177429f90c280cf52540e84051824a05340288e7680cb07f41008e6280c74c041bb4031910e0f1a00ac0151f3600c469480651d16))) (q (q (ReplayFast.packedGroup 6 0x4a4412887101262fdc1a78f9e812731cc3368299069d00363ed800d12be04a441288710126119c639409397ee048c7cf400d88ca56ac44784630f123e5c7688f8701260ebc00640a7847e029c1bb401986760d24247801880a3004407c80ed00a100960fb80251cb607d478d405181c201420d6c011141a195409cc1390ff106760ce837082eb080c0ec924303f905960f1804d0cb2042c09cc8ad05fd042e0f18659009a1fe201dc03b0c1a08ac2a287ad02ea031439787490216077c3be8579042a085c3eb410b818a1d2405e860d0e5e04b40d785e9061e4324351876a8077183411585450f5a05d405e80c50e5e07840ee810b007617a4187926f219204e40148241073e06b46728165258902f630680c50e5e02f48318493025a09f418942c781ca424c163423d9c7619bc70e40f981f208f4008421d9d4e331c98e8f188417087434041f7804a07dc1058e5286af06e40d78f8b037619b47f742bd858e10f400841078aaa1572008c107002101d60d087af0c0e1fc403a82bc829b1ebc1ab41078fca0044083814c87030a5c0c982512a32097a0e1c20304360eec14a418d87ea180c0e1405b831a016a039c07300b5059e0b3805a86ff246402d401f803e016a011c02300b50236046805a82d305a402d437d90f2016a01ac03500b50deeab5805a86ef251402d40218042016a1bad52d00b50dc63dc805a801f003c02d40398072016a1b7c76d00b50da62da805a86c3106402d411f823e016a029c05300b50d7e3a6869886b3217c02d43578e06016a1aad10b00b50d4e339805a86a318dc02d434d9492016a022c04500b50d2e1c9805a869317b402d43478d2e016a1a2c66300b50d0e38e805a86230c4402d43418c9e016a19fc5fd00b50cee364805a8673228402d433790e6016a199d52500b50cc62f8805a865b282c02d432787a2016a191d4e900b50c86aed805a856f1d3415b431f8966016a18bc49b00b50c2e91e805a8613553c02d42fd87ca016a17dd53100b50bde1cc805a85e713b402d42d7aa16016a164c93100b50b16a5f805a85830f0c02d42bd871e016a149d40d00b50a3684f805a851345ec02d42879182016a141c90b00b5007600e805a84f7174c02d425ba2a2016a12bd10d00b508d63a6914284671b4c02d42298d9a016a113c75d00b5088e3ad805a843b1d6402d42098ea6016a103c73f00b5079639d805a833b1c8c02d41358e42016a089c6d900b5040e1ab805a820314d402d40e58a5a016a05cc35900b5026e299805a800f001c3cb40798fc20a5a02dc0790172188c384890d05ee0a44072807900b6467404d828c8167061405940f3884a040a024c735009100961048024811b023408940ef8f5a04d2061c2c9061502ce84483d70dc6422a029c77300a5029607780a481031784059403d8f5a00f2025c64b0095016e079820701860404384805b048202041f3912281030dcc32683690101030e06181e50021049e0d0807c820301e4ad880b900f2188c10e807902021f945dc41018202081c18b8240820301e408087e5161104060f282fb0e12081c8ce81010f2608743d781e50c5e04f409383bb0c421d24ad38603174e067443f88d1076e0a3c04884b9179e12742cc86691ea9067603c8891225e117c0ce412780f21c24103919d06d6079409383b510fe2244897845d0339079605c80790c460794103421d840e03cc384863f0e861c2431f80f329b218fca7090a7044e53aa10cc60301b5081e3d5807883cb1d5c38440f38172188c03c40b98172039617d94590e11030e3f2807881731c24891843900f21f9405c828d0e12448c20e85fb0efe2de4a7a919d17820daca9080e5134632a40ce8b090f220fd40458bcf23ae030a05cc0790bf61dfc3f287092246107405c8bc1046a2de48ce85972a421b7c33a8677033a021c5e4828304ad02e638480790fca188429d81e30bf61dfc3d181e505ee467405c879311a243c446387f50e0a4d8c2ea9251174e05fc37086e90236424c3dd956506d20fd458480f30df5079603c877f2a3246720cec0790fca2b520a2d271048503960c2814507fe0d9c37186e107b244f4a3f40bda0c609f405e92f880f30adc22480e50f5a0a1c12d8207083a08d41118233043208743a4822906120a4c0ce82f30512026416683f507ee079403c827a85270394148c60d01b50a1e07294c90e1109de81881c1036600ac32f42358e1210e410342338432087411a825b057a185c2249569046508d610c821d01ca18c431982350891086610c8708846b4f4c1194219aa92039638480e528b2096a072c1e3056e112448680e4834b3c8c3348f2081cb08d412d8223233a0694a6e821d01ca08a20d2c7ad0432096c11a8621233a1e4c111842b0f5a1d048f48653045209340d2819d0172234444886eb210609ec0f282fd052106963a086cf04ee1acc14783b7110620fc0d284e7121d09de30184b1191a04cc08042198452096c1268233233a08d409e8219093a18bc4b291431e3d018e03189aa84d7326472b837d018101066ea884f0081095e13a87e1179d012624e8048840f448c38441c983921f7c891814d084a1f9413641c9a246081c3ef81c8840f063438441c98fca081a0c0c5010d01059e43984b6800b0014183415b8fbe1f9401b411d84020a7413882a6821f0a9411282710421) (ReplayFast.packedGroup 6 0x8040048193012a086c4868245054e1e0c1c0407983c6013a017c02f00120254125803b0402064c10d890d04be061430d923111ce44cc02f829d148601e202fc7ad018a1cbc20a82d10e925334385805f055a4c0201dc7ad0076116c03d803b121a097c1b3800903261e1ca64808d812a086c12e86170e62137c0048193298a238c440850f092e239c89988df04962434062853d04be00440c282cf0b3a026448d949b07ea1b8c678833d0ea21ad434f94cb04e901ee01d87ad08b60974128890d04be0d9c00481930f0e025410d87a9298a03fc470827503a20a9c0368078807700240c98379012a086c486825f053a09841778715059a00043bb80112ad203c412e402fa9920042004c90d04be01ec306822b04020d9c004809323620344153811b005e0a7417781aa805f08ac486800923620a9c04982d500f608043c2860d23aa11ec34588f910fa034408d825f06ce00ec1fa922d070d002603d8251001200ec046890d012a086c115807b04a2002405e82d5054e080429f860d0a8a097c3d4825d0e62137c314808f0d0609d43a08091219200bc19e8751122a264414b4009812a086c004825d0c52025a004c90d04be0a74166807b05de08041b3822b0c1a025410d9569001200441538185246a25a444a811b218a0d6c2c4409780f6243417782610002097c14e82cd0e2a080404a821b04ba023c26f80d90d0623c413a924323d60a9a04ac607289e027404b807b012a0904ad391150efa06343cb839503720d5c1af811c812f181ca278081013a535400894dd247603a47ac82350cda0692049c6b500f61eb4486860d23060a9c35b827501a21dec3a086af025a4cd2047c6b500f6162c15b8231013a18348c182a70d6e09d42a294cb0f3a41b4258408d959a03bc17a82f1005d004e2fb808305fa0cc45be8b0d15b24cbc3c083670e360b3404b9215003a004c008893517a6107447582851755020e17782070b9e020c12b828928b2184c20e801101662cd457e8b7515860d942a389ad01ca04d435a83b90ca60c24190879f01721ae2041cb7d13de2c3456c8bcd000a041c90a408184a216ec0c9403380660a5a039c439051101be08184110f620b0495c82d3033a0ce41ba40678fca0844201822480bb08cc47e404f857a448a023c429084a09b2021c01128ee06ec0e3807e807b103404740338fce0a2401987e5087201c2019c7e50086000c12b8653002209cc1268003008e01cc001829509be00440c282fd01fa095c30987ad06c200cc14d85f524621cd43fb81350dde00f4424816b06b23dc2023c003052a0044039821306d200cc3bb816a80871f9c072404188020da40b5402f8c1a151406280bd01ba1c946128ce70bd2124401786d4804b061418d80d2802f381440681f103ea37b2001c28900ce095c3238017004a179c00187ad24ce0c14111879e802f019c01282570366067c323962f035e179431f8041002e18ac04089ab00323d1c49d4017808e021c12b8647004a019c02080170366178400182650cd24094231900c808358bc0bc8289065a0f3200bc06704ae191c4768067004a095c0d881b30c8e010c02385e10c8618fc00180810512005c1968086802f1074a28886f2c5e06bc0bf801103ca0cb403789f1127a1ccc020801713a20bac55b4017802e0572020cea3200638bc7f28ad1009d005e0ab879f0d6a08a4963804120163b8480780171e6501065688b1d22d60d3c070805d098612fc1b5886d019a03a47f58eed0aee15840204019803226aa040c067004a06cc0d8830a80cf011c12b80250bce000c3d6808100ce0b041304081804a000c12b85e1008e019c043835c80cf0dbc3cb80830681011e0d08025804a000c3cd402586ee095c323804701460092023d26706f900ce0e287e5167d009612b86470022000c012860700cd009612b86470b5247ca006c0250271000e0f2828906ee000c18a83088007010c0f294d713960dec840941704ae1eb417c80c3063e05dca6e837b05fa0a240f287ad087211741a59599000607fc1d195a10119000e1448377062a0c9416d834b08ba10e419482cb026a1de48f9836305fa566411481e529ae537408984b70d6a0dec0088289083a095c3d6817f022e1784001803306f200e4040846b07ea06f423d80f5001a024c02385810efe17ec3dd912b021224d2023c29704ea0944023825c812708a435a801105fa0814049824d0bf656ac038813d0f5203f414d877504e5024e00885fb05fa01c40f981cb29a21e0c38c9626811b00440438261028a075a033c1370cda04dc33481a51d0e07e47b7404f85ce02ba021c257222a179c02187ad0581010e02180670c06023402784ff03c1013e027911503420982046c04321a5019e12b86470086180c982877c8087010c03381a9009e06842a187ad04dd019e027804300ce0684098812d03ca1eb4049824104d2334c04683531c35024e02187572b4e19fa033c5e704ad010e3ab8011025a180cad38093009e07943d6941b2a72193437b863f28ee0634021918f0486073c12083dd04c6047c130404380220464033804304c203ec4be409382e61d5c981404f8a8611dca0d8133009e150c2c385e104ad013e2a187ad014e07fa006c7db001a024c02780e10cda3a72070c2b10241013e5fb83c7189a222c6fd8ed110e2013a049c7db12be)) (q (ReplayFast.packedGroup 6 0x1f6419b80e905da261c7ab40418006002413d80270c5e0044020805f1ebe1bd44c380e9051a0074114916106723f72031c003004e0154031849700c2017c03287d9177a0c1c5d58b4b0b7605b2032c0030102094410d825d04621e2c02c405f8006017c008406180060154030824a80c7000c02a804105ca01862fa814e8083000c008804100bf09343ef87e51fae05642978f5e804f000c00494d300be018426b80630112094c0be817102ee171c4ed833702ce014c0138065091a040c1308cc100aa1f7c0a787e50bea032c136406380120d04031800900c2135c18840658006534c4ed805f04960102030c53100120182031c2070611017e004805f0a6201861298255068d017e00481350b96135c027c10102d1001e1298255063e001a020c00300120c5c8248033824a1f641764007800e1e62009c003001200cc204871b0f02078c3f287d91756004c03a830700de2d2c4d9921506ca14ac02a82911779004e00189eb13de002410384090e360b841bc8b7d00260d9c16683070fe205fc8fc8895112643144348877067e2f34138924320be458c409849901aa563426281ee806700cc010403b8076091c0e0807e807706cc0e680648067078c0198003001210fc081837f04b60bec938811f02820b5c846403380be008600187e50fb22b6200dc0ab00c1000e00180090c1a036c0314003810651640208033001201cc00480030566004402087ad05fa0a24031807b00e210741b5803b043607640fe822100361c641668895218a04d40278281294a137401083050136040419181690d6a022c0ba404f803a0c64143403b80820024038836b04ae184c17e80030566061402780df05de033c91883610a7a0c7447082cd007607b2027c18506d60024144841d04ae184c03d82fd0082000c1ea88951126225c3fb883f2b0a064c0c481b703060a841268719059a1764106820f120e23ac09d80c90ec60afc15a8361009d020e0048368808301ec0048003020a0bf412b82890c2610740318283002224341b485810fca0104041841716e62b3c6628b42810702cc5b689b316dd01060048003020a0a2420e80630506004404182fd121a0da43f2825706c2184c3d68303019e1edc042892b00821f0c56940858a7a16043d18b6d16ea2cd45bb8ac3295619d43c880b511c61fdc3b782e3218a0d8c346823923c9020e3f2800905fa17444868003020a0024031828300220bf400187c906d2020c0428acf2a422d0a042c00900061f945b94031802200349ef8148802f395c12482b1193201fc0df81bb034e005c13580c105d200c203dc00901c9015602a81930fbe09e2013c08f00ba021402e808f001204d403d843f040e0584013405d89ae0aba013c009011e01ec164843f083a04d402e82ef01220234013817b03b608bc07289db10a6038c6d6824b060a115a048c08f001201ec164805d05de138c272865113b6501c4299029062e041415f82b9038617d413c8187013e0712047c3f100a50216004805d011e0214046802702f6078406282ef0122024c07288528127043412585f5166d0246817866d1f69023e0428009010e0234013817b02e207840ed8197002208740729270810b0024031c07b051101764e58085074e02340bd81e1018a02ec02e8062811b272c1a24085939604bc1a2407b801203940048257000610f43294079801208a400e832705761e62028c00900be00541b6840d065a564a01ac4f5003e014200ac0790012095c00a80530f62081c16c8035022a1034394828d00f500d60048034802b002403c805304ae005408a80358f62081c16c8350802b01e401a824b0012095c506801100a60214046866f002a3f5c0e081d303aa3dcc76b8e1d02c6507c4058823252216ec3ec8bbc811b095c50680110f623f5482681c11efe079c0c081e8810b092c12882310436020429f8fd5209a07040c58f7f07a6235c4b8407b8012095c0ad803580f60024047803500a6095c00887b10c1a04541f0808500fe082c3cb4085a6321e6a03dc009011e00d412b801100a61ec403d82df0cfe025203dc03504ae024c37a83170022023400680f900f60b648d3808506aa0a7c07380910b05023600881eb0119025631781648127024c16f860d01ce1622049c585242e039c07c409185ba0dcc90f408f921a1954163408da1fe0522029c00901ca014a03cc90d0ca9014e03c930500be01e40298009006a02c4046808f0f62482c2e48011054601fa047c67f07d20f84004920b0b92172c0089305004632640478249040e0cd419c94150e1e115472b408f80120c42046c009006a01e49058011011a4c14006408d80f2482c00480350cfe0142029c0790022002402982890cb6420458d807b27be05c406b814880a701e49058079001200d458d90810f6202340cc83e907ce00243d8820700a607fa046c01100fe04d4197832b014901ee07c91a5035901e6004805a80df0c1c2fb823080bf002402d800900dd013e10181912912233a01dc441242500263f38008805f14f430c85f50b4500263f080090fba08c2004c7ad121a097c0048193005e027401d804f00be08043c3836708b60232027c02f2992027201dc04f121a097c14e82cd001202540c9803b043500be486825f005e0a741668095043601e40088009032600ee18e8296805f01e4008802f0076) (q (ReplayFast.packedGroup 6 0xc00a83d30bea00bc3fb84df03f6233c3e68272804b0024000858b01ca00b2006c00900b60032011c009004600543ef802900120054000821b0c32008c12f83d30fee01ec016825d0e6e531414b958703261e341b5893f02663e44595930d0699007e59586e4803b002400080e500c6001a00dc7df0029000600a87df000100663cb805d0f31000600082010032065c03d8007001601ca00cc00905ed000600c82e106f2006c043825f04c2000400e81930f0e0a5c1668015265600fc89985390a76250c86c950704a2004431e863b04b9007600d825f06f2021c00c80150c06036c128861f052e027c03c8274803700240d082f68033007414e401580120054103833e802b006400a801b006e007600482f28037002430680e501b602340164019802a105400482c8802b00c401e80710cea013c02180390772005401d8035009a14fc0208049001a0b34a53878300a604cc01280110032006c1d14019801201c4027803d0086005401d8031008201248418895059a1c6485b801d008e011200ac00900720ee40218031007a01c402787af00a200448f780150092007c8418893112e20fc02a85490b3611dc126879b00560a2c04283ab2c5e057c00c826680ab0044027804d00da014c03e817f01e501460218031007a01c402781970e0e01348f780492106224c036911500a500e6021803100e200f433a804f006a013401c80530f0614eca538049008300240114039806a00c4038803d0e3200e4024836d2ab210341e4955d24da518c1f681950342014201cc009009e01343c9804321060dac1668069112a224c595922307660044147801d008a00e40048543007623ac02080ab00ae0b1201cc009008a00e401d804791d60394020403988ee03aa01ac0310017022c004800a8063002401e8071009e00e404487850086156403383bb24d21ad443a887720f6228c10390830092016c008824d008e11a419e8308805b019400340278c8a17ac86c401f80ee01d200bc2510fbe0132007c0830435003615580690091001e004800d003e001c00b8147001745c40184007801a002402d800d000e534c03f4007800e007c013800b0a0608f4003801f006a00340f184448017002413d802d0016089c01384f5001d000e0018054811b000c13f40678006019a023c003008d0016001800480ef000c03b407d800601f2044c003021d0216001830c8107000c0a74037800600da040c003018d01a6001806880ff000c4ed407580060b0a039c0030cb101c600182a480df000c5e9406b80062d2a032c0030ca1018e001865680c3000c5be405f80062ef202cc0031755014e0018278809f000c136404d80060962024c003049d011600182368087000c1184041800608b201ec003044900ee001821e8073000c108403380062c32016c009040e001c00f800d03c6009c2f9827b005a08a49638503047a534c3068351088a00d419480a1000600cc0a5803a806b3ad43378e8a805b1e5c00fc0270c1a00b401a8007001a009c2f9800904f6272c02e8337040e00f401c84d705260d442e68329059e007a01cc009026a09ec27a8304803f05c40bb823b038200e400f403d8006001c01a802d13b6014c0048027066e13342dc85f30076072405f403b800600cc0868143016e00a40018bab024a0162019c003006640e201ac0090b8a171c018c135009d00b6a69800c80531f641554007801a0024003401f8006056c00287d905da019200ac003087d0036013801500524c140158503001a485c9e281d6801b000c004827b0052135c1518027260a004400f800c802f133c00b4029802a0024080809b002e3e341a34017808a3e3a00ac003004e002400a8017036a00d200fc4f5003d005e0148015002e009c004827b013613ec15180030022010c0d183010182158c02a40298c1a009a00ac0170012005408993190f3d00560018523002e0044013800904f60a8c0a8816f27921e7c30384f504120054054801f0291005e9058003260a002413d84d7054600c4013804d002217cc01d8c990052173402e81552792116427a8305002d00a600193050c06017a013c003001209ec0138011005200b429884d7054600f402680312416092402080490f2a0ccc8cf805f802a10fa024c0030022091c03f853100623fd421f81a100dd010600180270022002413d802d0a62135c151803d241601fc0148249048e013402e80611fea066c031403d801209ec01680270a62135c15180110b8200ac2e3803d242e078407b813502d100f6123932500c100b601388488053000c01380110052189431389530fca08b2014c027007a0aa4014802d224201040a9804900be018a024c0030022049c024843f015a042a020c003031e04ac020406380060154008815300c617ec3ec8f5f177a04f45a540638006094412e8231052e020431c405f80060aa40168011049a1f7c3f2826d008e01040a9805f02b209641e0866907223d6a020c00328e6063c03581a1010e10fc13b403d804e004402080db00c200f412680491fad00f6001800901b6018402a801100c61f640388111015a00f41a1800480e3000c004843f040e008c19f800480c7000c10d825d0462062c09f4049a4ce0e443cd40418006002413d802700c618bc008804100de1f7c0a787e504b208b419b8049046d01be001800900de) (ReplayFast.packedGroup 3 0x807b0fb21f9400580110006004c019400380120004002807b000e002c039821900061dfc2fd854900221f943ec91ef010201840359521029a0082005c00900021f9403d87d900b2001c30980050c82017c00580030b7614ec0138019062e1ad4493806e80172e6c002c00500f60a44016400580f600043ec800d005a0024103833f00160012006c7e50003007400b800f001a008c00080150036086c10082970c321aac1b281930a82012c13a860b003e24fa00bc025002d003e004800d00460004016800f0052036c7c895c90afa4d0c0b7834c8053)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33080 : (runProg 6 (evenMask 217) (s33080,get4 s33080 0) p33080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6024 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h91 h96 h102 h104 h112 h122 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33080 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,Z7630,(R u1 Z4 1)⟩,⟨Z720,Z4550,Z720,Z720⟩,⟨Z1509,Z5767,Z1509,Z1509⟩,⟨Z2380,Z6740,Z2380,Z2380⟩⟩,⟨⟨(R u68 Z167 68),Z3575,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z901,(R Z4985 u96 96),Z901,Z901⟩,⟨Z1726,Z6061,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6937,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3791,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1118,Z5338,Z1118,Z1118⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6288,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u117 Z2745 117),Z7173,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z612,Z4258,Z612,Z612⟩,⟨Z1305,Z5541,Z1305,Z1305⟩,⟨(R Z2183 u122 122),Z6494,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2953 57),Z7392,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3413,Z7685,(R u65 Z25 65)⟩,⟨Z740,Z4614,Z740,Z740⟩,⟨Z1556,Z5823,Z1556,Z1556⟩,⟨(R u48 Z2408 48),Z6801,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u65 Z212 65),Z3614,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z970,Z5030,Z970,Z970⟩,⟨Z1788,Z6126,Z1788,Z1788⟩,⟨Z2622,Z6980,Z2622,Z2622⟩⟩,⟨⟨(R Z461 u14 14),Z3839,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u87 Z1164 87),Z5393,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u104 Z2012 104),Z6332,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7197,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4328 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1337 u122 122),Z5586,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2219,Z6549,Z2219,Z2219⟩,⟨Z3105,Z7424,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3469,Z7791,(R u68 (R u65 Z63 65) 68)⟩,⟨Z756,Z4690,Z756,Z756⟩,⟨Z1607,Z5954,Z1607,Z1607⟩,⟨Z2440,Z6881,Z2440,Z2440⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3684,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u68 Z1010 68),(R Z5100 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z6178,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2689,Z7041,Z2689,Z2689⟩⟩,⟨⟨Z515,Z3885,Z515,Z515⟩,⟨Z1196,(R (R Z5434 u91 91) u96 96),Z1196,Z1196⟩,⟨(R u121 Z2112 121),Z6382,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2843 117),Z7249,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4425 u96 96),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1415,(R Z5628 u96 96),Z1415,Z1415⟩,⟨(R u124 Z2271 124),Z6602,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7458,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3505,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u65 Z843 65),(R Z4939 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1623,Z6014,Z1623,Z1623⟩,⟨(R u48 Z2458 48),Z6912,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u4 Z339 4),Z3737,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1076,Z5156,Z1076,Z1076⟩,⟨(R u53 Z1891 53),Z6234,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2724 53),Z7108,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4116,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1234 u96 96),(R Z5497 u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2149,Z6442,Z2149,Z2149⟩,⟨(R Z2907 u128 128),Z7290,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4453 u96 96),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1476,Z5721,Z1476,Z1476⟩,⟨Z2325,Z6682,Z2325,Z2325⟩,⟨(R u64 (R u48 Z3278 48) 64),Z7507,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3373,Z7640,(R u1 Z12 1)⟩,⟨Z724,Z4560,Z724,Z724⟩,⟨Z1518,Z5784,Z1518,Z1518⟩,⟨(R u78 Z2384 78),Z6753,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u68 Z171 68),Z3583,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z914,(R Z4990 u96 96),Z914,Z914⟩,⟨(R Z1737 u38 38),Z6082,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2580,Z6942,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z418 65),Z3799,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1124,(R Z5348 u96 96),Z1124,Z1124⟩,⟨(R u102 Z1975 102),Z6304,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u117 Z2750 117),Z7180,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4264 u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1313,Z5549,Z1313,Z1313⟩,⟨(R Z2188 u122 122),Z6518,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3010 57),Z7400,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,Z7694,(R u65 Z29 65)⟩,⟨Z744,Z4629,Z744,Z744⟩,⟨Z1563,Z5833,Z1563,Z1563⟩,⟨Z2412,Z6824,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z219 65),Z3633,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u4 Z980 4),Z5045,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1799,Z6134,Z1799,Z1799⟩,⟨Z2649,Z6998,Z2649,Z2649⟩⟩,⟨⟨(R Z466 u14 14),Z3866,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u87 Z1169 87),Z5407,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2029,Z6340,Z2029,Z2029⟩,⟨(R u117 Z2786 117),Z7205,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z644,(R Z4364 u91 91),Z644,Z644⟩,⟨Z1346,(R Z5606 u96 96),Z1346,Z1346⟩,⟨Z2228,Z6557,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7431,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3477,Z7827,(R u4 (R u1 Z89 1) 4)⟩,⟨Z766,Z4706,Z766,Z766⟩,⟨Z1611,Z5970,Z1611,Z1611⟩,⟨Z2444,Z6889,Z2444,Z2444⟩⟩,⟨⟨Z290,Z3710,Z290,Z290⟩,⟨(R u68 Z1016 68),Z5113,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),Z6193,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2693,Z7050,Z2693,Z2693⟩⟩,⟨⟨Z532,Z3966,Z532,Z532⟩,⟨(R Z1203 u23 23),(R (R Z5441 u91 91) u96 96),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u121 Z2121 121),Z6394,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7254,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4432 u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u124 Z1435 124),(R Z5639 u96 96),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2282 124),Z6620,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3211,Z7466,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3531,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u65 Z854 65),(R (R Z4953 u91 91) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1627,Z6024,Z1627,Z1627⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6917,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u4 Z351 4),Z3745,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1090,Z5170,Z1090,Z1090⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6246,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2731 53),Z7115,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4134,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u57 Z1244 57),(R Z5505 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2157,Z6454,Z2157,Z2157⟩,⟨(R u57 Z2922 57),Z7298,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z708,(R Z4464 u96 96),Z708,Z708⟩,⟨Z1487,Z5730,Z1487,Z1487⟩,⟨Z2342,Z6702,Z2342,Z2342⟩,⟨Z3317,Z7518,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3380,Z7649,(R u1 Z16 1)⟩,⟨Z732,Z4582,Z732,Z732⟩,⟨(R u78 Z1534 78),Z5792,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u102 (R u78 Z2394 78) 102),Z6767,(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩⟩,⟨⟨Z175,Z3591,Z175,Z175⟩,⟨(R Z938 u23 23),Z5010,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u102 Z1749 102),Z6094,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2585,Z6956,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z427 65),Z3808,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1128,Z5372,Z1128,Z1128⟩,⟨(R Z2000 u40 40),Z6310,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u53 Z2754 53),Z7186,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z626 78),Z4293,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1319,Z5565,Z1319,Z1319⟩,⟨Z2198,Z6533,Z2198,Z2198⟩,⟨(R u57 Z3014 57),Z7406,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3427,Z7738,(R u65 Z33 65)⟩,⟨Z748,Z4644,Z748,Z748⟩,⟨Z1572,Z5858,Z1572,Z1572⟩,⟨Z2416,Z6843,Z2416,Z2416⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3641,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u4 Z987 4),Z5052,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,Z6150,Z1813,Z1813⟩,⟨(R Z2663 u123 123),Z7018,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u78 Z479 78),Z3875,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u87 Z1176 87),Z5414,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u104 Z2066 104),Z6358,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u53 Z2809 53),Z7227,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z680 78),Z4380,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1358,(R Z5613 u96 96),Z1358,Z1358⟩,⟨(R Z2238 u123 123),Z6562,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7441,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3491,Z7849,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z779 u14 14),Z4720,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u64 Z1615 64),Z5982,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2448 u112 112),Z6901,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R Z306 u23 23),Z3718,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u117 Z1056 117),(R Z5121 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6202,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u124 Z2701 124),Z7070,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4069 u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1208,(R Z5471 u91 91),Z1208,Z1208⟩,⟨(R u121 Z2128 121),Z6410,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2882 u40 40),Z7269,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4437 u96 96),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1450,(R Z5645 u96 96),Z1450,Z1450⟩,⟨Z2299,Z6638,Z2299,Z2299⟩,⟨(R (R Z3258 u123 123) u128 128),Z7472,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3548,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z882,(R Z4966 u96 96),Z882,Z882⟩,⟨(R u65 Z1694 65),Z6040,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 (R Z2476 u40 40) 48),Z6924,(R u48 (R Z2476 u40 40) 48),(R u48 (R Z2476 u40 40) 48)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3775,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1104,Z5185,Z1104,Z1104⟩,⟨(R u117 Z1917 117),Z6262,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),Z7133,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4150,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1271 121),(R Z5512 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2162,Z6466,Z2162,Z2162⟩,⟨(R u121 Z2939 121),Z7303,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z712,(R Z4468 u96 96),Z712,Z712⟩,⟨Z1498,Z5752,Z1498,Z1498⟩,⟨Z2347,Z6719,Z2347,Z2347⟩,⟨Z3325,Z7547,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3386,Z7665,(R u65 Z21 65)⟩,⟨Z736,Z4586,Z736,Z736⟩,⟨(R u78 Z1546 78),Z5805,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u48 Z2404 48),Z6782,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u65 Z202 65),Z3596,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z944 87),Z5020,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1770,Z6114,Z1770,Z1770⟩,⟨(R Z2608 u122 122),Z6974,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z436,Z3830,Z436,Z436⟩,⟨(R u87 Z1160 87),Z5381,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u104 Z2008 104),Z6320,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u53 Z2760 53),Z7192,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z631 78),Z4312,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1326,Z5577,Z1326,Z1326⟩,⟨Z2214,Z6538,Z2214,Z2214⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z7416,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3443,Z7779,(R u4 (R u1 Z37 1) 4)⟩,⟨Z752,Z4674,Z752,Z752⟩,⟨(R u87 Z1594 87),Z5865,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2420,Z6867,Z2420,Z2420⟩⟩,⟨⟨(R u78 Z262 78),Z3647,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u68 Z1002 68),Z5078,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1817,Z6162,Z1817,Z1817⟩,⟨Z2669,Z7031,Z2669,Z2669⟩⟩,⟨⟨Z500,Z3879,Z500,Z500⟩,⟨(R u87 Z1180 87),(R Z5423 u91 91),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,⟨(R u117 Z2833 117),Z7235,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z684 78),Z4414,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1394,(R Z5621 u96 96),Z1394,Z1394⟩,⟨Z2242,Z6582,Z2242,Z2242⟩,⟨(R u64 Z3174 64),Z7449,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3498,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z811,Z4907,Z811,Z811⟩,⟨(R u64 Z1619 64),Z5994,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R Z2452 u112 112),Z6907,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u87 Z327 87),Z3726,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5126 u96 96),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6218,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u124 Z2709 124),Z7080,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4084,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u87 Z1215 87),(R Z5486 u91 91),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2141,Z6422,Z2141,Z2141⟩,⟨(R u104 Z2897 104),Z7283,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4446 u96 96),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1472,(R Z5652 u96 96),Z1472,Z1472⟩,⟨Z2319,Z6648,Z2319,Z2319⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7486,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3568,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z892,(R Z4980 u96 96),Z892,Z892⟩,⟨Z1706,Z6050,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6930,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z3783,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1113,(R Z5322 u91 91),Z1113,Z1113⟩,⟨(R u102 Z1957 102),Z6278,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2741 117),Z7156,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4182,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1288,(R Z5517 u96 96),Z1288,Z1288⟩,⟨Z2171,Z6482,Z2171,Z2171⟩,⟨(R u121 Z2944 121),Z7340,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z716,Z4532,Z716,Z716⟩,⟨Z1502,Z5762,Z1502,Z1502⟩,⟨Z2354,Z6729,Z2354,Z2354⟩,⟨Z3341,Z7564,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,Z7633,(R u1 Z6 1)⟩,⟨Z721,Z4551,Z721,Z721⟩,⟨Z1511,Z5777,Z1511,Z1511⟩,⟨(R u78 Z2381 78),Z6746,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u68 Z168 68),Z3578,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z908,(R Z4986 u96 96),Z908,Z908⟩,⟨(R Z1734 u38 38),Z6062,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6938,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3793,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1119,Z5339,Z1119,Z1119⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6294,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u117 Z2747 117),Z7176,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z614,Z4260,Z614,Z614⟩,⟨Z1309,Z5543,Z1309,Z1309⟩,⟨(R Z2185 u122 122),Z6498,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2954 57),Z7395,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3415,Z7688,(R u65 Z26 65)⟩,⟨Z741,Z4616,Z741,Z741⟩,⟨Z1557,Z5826,Z1557,Z1557⟩,⟨(R u48 Z2409 48),Z6819,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u65 Z213 65),Z3616,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u4 Z973 4),Z5034,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,Z6128,Z1789,Z1789⟩,⟨Z2623,Z6982,Z2623,Z2623⟩⟩,⟨⟨(R Z462 u14 14),Z3840,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u87 Z1165 87),Z5395,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u104 Z2013 104),Z6334,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2783 117),Z7198,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z637,(R Z4330 u91 91),Z637,Z637⟩,⟨(R Z1338 u122 122),(R Z5599 u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2220,Z6550,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7426,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3470,Z7812,(R u68 (R u65 Z64 65) 68)⟩,⟨Z757,Z4701,Z757,Z757⟩,⟨Z1608,Z5958,Z1608,Z1608⟩,⟨Z2441,Z6884,Z2441,Z2441⟩⟩,⟨⟨(R u102 Z270 102),Z3686,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u68 Z1012 68),(R Z5102 u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z6182,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2690 u60 60),Z7042,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z517,Z3886,Z517,Z517⟩,⟨Z1197,(R (R Z5435 u91 91) u96 96),Z1197,Z1197⟩,⟨(R u121 Z2115 121),Z6386,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2844 117),Z7250,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4428 u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1418 u60 60),(R Z5630 u96 96),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2272,Z6610,Z2272,Z2272⟩,⟨(R (R Z3207 u122 122) u128 128),Z7459,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3506,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u65 Z845 65),Z4950,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1624 64),Z6018,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6913,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u4 Z340 4),Z3738,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1081,Z5157,Z1081,Z1081⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6236,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u53 Z2725 53),Z7110,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4118,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1235,(R Z5501 u91 91),Z1235,Z1235⟩,⟨Z2151,Z6444,Z2151,Z2151⟩,⟨(R u57 Z2917 57),Z7295,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z705,(R Z4456 u96 96),Z705,Z705⟩,⟨Z1479,Z5723,Z1479,Z1479⟩,⟨Z2332,Z6690,Z2332,Z2332⟩,⟨(R u64 Z3279 64),Z7508,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3375,Z7645,(R u1 Z13 1)⟩,⟨Z725,Z4568,Z725,Z725⟩,⟨(R Z1526 u14 14),Z5785,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u102 Z2391 102),Z6754,(R u102 Z2391 102),(R u102 Z2391 102)⟩⟩,⟨⟨(R u68 Z172 68),Z3585,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z915,Z5003,Z915,Z915⟩,⟨(R Z1738 u38 38),Z6086,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2581,Z6943,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z421 65),Z3800,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1125,(R Z5350 u96 96),Z1125,Z1125⟩,⟨Z1977,Z6306,Z1977,Z1977⟩,⟨(R u117 Z2751 117),Z7181,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z621 u14 14),Z4276,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1315,Z5550,Z1315,Z1315⟩,⟨Z2189,Z6522,Z2189,Z2189⟩,⟨(R u57 Z3011 57),Z7401,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,Z7702,(R u65 Z30 65)⟩,⟨Z745,Z4632,Z745,Z745⟩,⟨Z1565,Z5834,Z1565,Z1565⟩,⟨Z2413,Z6826,Z2413,Z2413⟩⟩,⟨⟨Z225,Z3635,Z225,Z225⟩,⟨(R u4 Z982 4),Z5046,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1802,Z6136,Z1802,Z1802⟩,⟨Z2658,Z7006,Z2658,Z2658⟩⟩,⟨⟨(R u78 Z472 78),Z3868,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u87 Z1172 87),Z5410,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6342,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z7212,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨Z645,(R Z4369 u96 96),Z645,Z645⟩,⟨Z1347,(R Z5607 u96 96),Z1347,Z1347⟩,⟨Z2230,Z6558,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7432,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3481,Z7830,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u48 Z767 48),Z4708,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨Z1612,Z5972,Z1612,Z1612⟩,⟨Z2445,Z6890,Z2445,Z2445⟩⟩,⟨⟨(R Z302 u23 23),Z3712,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1023,Z5114,Z1023,Z1023⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6194,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u124 Z2694 124),Z7051,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z540 u91 91),Z3967,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1204 u23 23),(R (R Z5442 u91 91) u96 96),(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨(R u121 Z2123 121),Z6396,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7255,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4433 u96 96),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u124 Z1436 124),(R Z5641 u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2284 124),Z6622,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u64 Z3221 64),Z7469,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3545,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z864,(R Z4960 u91 91),Z864,Z864⟩,⟨Z1659,Z6030,Z1659,Z1659⟩,⟨(R u48 Z2467 48),Z6920,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u68 Z361 68),Z3756,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1093,Z5171,Z1093,Z1093⟩,⟨(R u117 Z1911 117),Z6248,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2732 53),Z7124,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4136,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u57 Z1248 57),(R Z5508 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2158,Z6458,Z2158,Z2158⟩,⟨(R u57 Z2927 57),Z7299,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z709,(R Z4465 u96 96),Z709,Z709⟩,⟨Z1490,Z5731,Z1490,Z1490⟩,⟨Z2344,Z6704,Z2344,Z2344⟩,⟨Z3319,Z7524,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3382,Z7653,(R u1 Z17 1)⟩,⟨Z733,Z4583,Z733,Z733⟩,⟨(R u78 Z1536 78),Z5794,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2401,Z6777,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z176 1),Z3593,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z940 u23 23),Z5011,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u102 Z1755 102),Z6102,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2599,Z6957,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z428 65),Z3823,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1156 87),Z5374,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2003,Z6314,Z2003,Z2003⟩,⟨(R u53 Z2755 53),Z7188,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z627 78),Z4306,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1320,Z5572,Z1320,Z1320⟩,⟨Z2207,Z6534,Z2207,Z2207⟩,⟨(R u57 Z3015 57),Z7408,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3428,Z7759,(R u65 Z34 65)⟩,⟨Z749,Z4646,Z749,Z749⟩,⟨(R Z1574 u23 23),Z5859,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2417,Z6854,Z2417,Z2417⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3642,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R u4 Z989 4),Z5056,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,Z6154,Z1814,Z1814⟩,⟨(R Z2665 u123 123),Z7020,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u78 Z485 78),Z3876,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u87 Z1177 87),Z5417,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6361,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u53 Z2817 53),Z7228,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z681 78),Z4382,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1363,(R Z5615 u96 96),Z1363,Z1363⟩,⟨(R Z2239 u123 123),Z6564,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3158,Z7442,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3493,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u78 Z785 78),Z4730,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u64 Z1616 64),Z5986,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2449 u112 112),Z6902,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R Z307 u23 23),Z3719,(R Z307 u23 23),(R Z307 u23 23)⟩,⟨(R u117 Z1058 117),(R Z5122 u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),Z6206,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2703 124),Z7071,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4070 u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u87 Z1209 87),(R Z5472 u91 91),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2131,Z6412,Z2131,Z2131⟩,⟨(R u104 Z2891 104),Z7273,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4438 u96 96),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1469,(R Z5646 u96 96),Z1469,Z1469⟩,⟨Z2306,Z6642,Z2306,Z2306⟩,⟨(R (R Z3259 u123 123) u128 128),Z7479,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3550,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z885,Z4975,Z885,Z885⟩,⟨(R u65 Z1698 65),Z6042,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z6925,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z371 68),Z3778,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1105,Z5188,Z1105,Z1105⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6264,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u117 Z2738 117),Z7134,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4156,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 Z1279 121),(R Z5513 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2163,Z6468,Z2163,Z2163⟩,⟨(R u121 Z2940 121),Z7304,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z713,Z4516,Z713,Z713⟩,⟨Z1499,Z5753,Z1499,Z1499⟩,⟨Z2348,Z6720,Z2348,Z2348⟩,⟨Z3327,Z7557,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,Z7670,(R u65 Z22 65)⟩,⟨Z737,Z4587,Z737,Z737⟩,⟨(R Z1548 u96 96),Z5806,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u48 Z2405 48),Z6785,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u65 Z206 65),Z3601,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z950 87),Z5021,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1773,Z6118,Z1773,Z1773⟩,⟨(R Z2611 u122 122),Z6975,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z440,Z3833,Z440,Z440⟩,⟨(R u87 Z1161 87),Z5382,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u104 Z2009 104),Z6322,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2762 53),Z7193,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4314 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1328,Z5579,Z1328,Z1328⟩,⟨Z2215,Z6541,Z2215,Z2215⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z7420,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3445,Z7780,(R u4 (R u1 Z38 1) 4)⟩,⟨Z753,Z4676,Z753,Z753⟩,⟨Z1595,Z5868,Z1595,Z1595⟩,⟨Z2421,Z6875,Z2421,Z2421⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3649,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u68 Z1004 68),Z5086,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,Z6164,Z1818,Z1818⟩,⟨Z2670,Z7034,Z2670,Z2670⟩⟩,⟨⟨Z505,Z3881,Z505,Z505⟩,⟨(R u87 Z1181 87),(R Z5429 u91 91),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u57 Z2086 57),Z6368,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2834 117),Z7238,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z685 78),Z4416,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1395,(R Z5623 u96 96),Z1395,Z1395⟩,⟨(R u48 Z2243 48),Z6586,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3183,Z7450,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3500,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u1 Z814 1),(R Z4908 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1620,Z5998,Z1620,Z1620⟩,⟨Z2453,Z6908,Z2453,Z2453⟩⟩,⟨⟨Z329,Z3727,Z329,Z329⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5147,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u68 Z1864 68),Z6222,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2710 124),Z7091,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4086,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u87 Z1218 87),(R Z5487 u91 91),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2143,Z6430,Z2143,Z2143⟩,⟨Z2898,Z7284,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z701 78),(R Z4449 u96 96),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1473,Z5715,Z1473,Z1473⟩,⟨Z2320,Z6674,Z2320,Z2320⟩,⟨(R u64 Z3268 64),Z7490,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3569,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z895,(R Z4981 u96 96),Z895,Z895⟩,⟨Z1712,Z6054,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6934,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3786,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1114,(R Z5325 u91 91),Z1114,Z1114⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6282,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u117 Z2742 117),Z7165,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4184,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1299,(R Z5519 u96 96),Z1299,Z1299⟩,⟨Z2173,Z6484,Z2173,Z2173⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7359,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z717,Z4546,Z717,Z717⟩,⟨Z1504,Z5763,Z1504,Z1504⟩,⟨(R u48 Z2360 48),Z6733,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3351,Z7578,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3359,Z7634,(R u1 Z8 1)⟩,⟨Z722,Z4552,Z722,Z722⟩,⟨Z1513,Z5778,Z1513,Z1513⟩,⟨(R u102 Z2382 102),Z6749,(R u102 Z2382 102),(R u102 Z2382 102)⟩⟩,⟨⟨(R u68 Z169 68),Z3581,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z911,(R Z4987 u96 96),Z911,Z911⟩,⟨(R Z1735 u38 38),Z6070,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2560,Z6939,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z398 1),Z3794,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1120,(R Z5342 u96 96),Z1120,Z1120⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6298,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u117 Z2748 117),Z7178,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z615,(R Z4261 u96 96),Z615,Z615⟩,⟨Z1310,Z5545,Z1310,Z1310⟩,⟨(R Z2186 u122 122),Z6502,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2955 57),Z7398,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,Z7692,(R u65 Z27 65)⟩,⟨Z742,Z4620,Z742,Z742⟩,⟨Z1559,Z5827,Z1559,Z1559⟩,⟨(R u48 Z2410 48),Z6821,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u65 Z214 65),Z3620,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u4 Z976 4),Z5035,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1790,Z6129,Z1790,Z1790⟩,⟨Z2634,Z6989,Z2634,Z2634⟩⟩,⟨⟨Z464,Z3854,Z464,Z464⟩,⟨(R u87 Z1166 87),Z5396,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2018,Z6336,Z2018,Z2018⟩,⟨(R u117 Z2784 117),Z7199,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z639,(R Z4349 u91 91),Z639,Z639⟩,⟨(R Z1339 u122 122),(R Z5600 u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2222,Z6553,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7427,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3471,Z7815,(R u68 (R u65 Z65 65) 68)⟩,⟨Z758,Z4702,Z758,Z758⟩,⟨Z1609,Z5962,Z1609,Z1609⟩,⟨Z2442,Z6885,Z2442,Z2442⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3707,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u68 Z1013 68),Z5105,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z6186,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2691 u60 60),Z7043,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z523,(R Z3922 u96 96),Z523,Z523⟩,⟨Z1198,(R (R Z5437 u91 91) u96 96),Z1198,Z1198⟩,⟨(R u121 Z2117 121),Z6390,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7252,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4429 u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1419 u60 60),(R Z5631 u96 96),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R u124 Z2276 124),Z6614,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3208 u128 128),Z7461,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3527,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u65 Z849 65),Z4951,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1625 64),Z6020,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u48 Z2461 48),Z6914,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u4 Z345 4),Z3739,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1087,Z5163,Z1087,Z1087⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6238,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2728 53),Z7111,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4120,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u57 Z1239 57),(R Z5502 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2154,Z6450,Z2154,Z2154⟩,⟨(R u57 Z2918 57),Z7296,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z706,(R Z4461 u96 96),Z706,Z706⟩,⟨Z1484,Z5724,Z1484,Z1484⟩,⟨Z2334,Z6692,Z2334,Z2334⟩,⟨(R u64 (R u48 Z3280 48) 64),Z7512,(R u64 (R u48 Z3280 48) 64),(R u64 (R u48 Z3280 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3376,Z7647,(R u1 Z14 1)⟩,⟨Z728,Z4569,Z728,Z728⟩,⟨(R u78 Z1532 78),Z5788,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u102 (R u78 Z2392 78) 102),Z6761,(R u102 (R u78 Z2392 78) 102),(R u102 (R u78 Z2392 78) 102)⟩⟩,⟨⟨(R u68 Z173 68),Z3586,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z916,Z5004,Z916,Z916⟩,⟨(R u102 Z1743 102),Z6090,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2582,Z6944,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z422 65),Z3801,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1126,(R Z5351 u96 96),Z1126,Z1126⟩,⟨Z1995,Z6308,Z1995,Z1995⟩,⟨(R u117 Z2752 117),Z7184,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z622 u14 14),Z4280,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1316,Z5557,Z1316,Z1316⟩,⟨Z2194,Z6524,Z2194,Z2194⟩,⟨(R u57 Z3012 57),Z7402,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3424,Z7727,(R u65 Z31 65)⟩,⟨Z746,Z4636,Z746,Z746⟩,⟨Z1566,Z5837,Z1566,Z1566⟩,⟨Z2414,Z6827,Z2414,Z2414⟩⟩,⟨⟨Z228,Z3637,Z228,Z228⟩,⟨(R u4 Z984 4),Z5049,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,Z6138,Z1805,Z1805⟩,⟨(R Z2660 u123 123),Z7013,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u78 Z473 78),Z3873,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u87 Z1174 87),Z5411,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6350,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u117 Z2788 117),Z7213,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z651,(R Z4370 u96 96),Z651,Z651⟩,⟨Z1348,(R Z5609 u96 96),Z1348,Z1348⟩,⟨Z2233,Z6560,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7434,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3488,Z7843,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u48 Z768 48),Z4716,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u64 Z1613 64),Z5974,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2446,Z6898,Z2446,Z2446⟩⟩,⟨⟨Z303,Z3713,Z303,Z303⟩,⟨(R u53 Z1032 53),(R Z5117 u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),Z6196,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2697 124),Z7053,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z541,Z4052,Z541,Z541⟩,⟨(R Z1205 u23 23),(R Z5462 u91 91),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u121 Z2125 121),Z6406,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,Z7262,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z694 78),(R Z4434 u96 96),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5642 u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2290 u112 112),Z6624,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3237,Z7470,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3546,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z869,(R Z4964 u91 91),Z869,Z869⟩,⟨(R u1 Z1663 1),Z6034,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6922,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u68 Z365 68),Z3758,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1098,Z5179,Z1098,Z1098⟩,⟨(R u117 Z1913 117),Z6253,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2735 53),Z7130,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4138 u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1268 121),(R Z5510 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2159,Z6460,Z2159,Z2159⟩,⟨(R u57 Z2928 57),Z7300,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z710,(R Z4466 u96 96),Z710,Z710⟩,⟨Z1495,Z5748,Z1495,Z1495⟩,⟨Z2345,Z6714,Z2345,Z2345⟩,⟨Z3321,Z7526,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,Z7657,(R u1 Z18 1)⟩,⟨Z734,Z4584,Z734,Z734⟩,⟨(R u78 Z1543 78),Z5795,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u48 Z2402 48),Z6779,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u1 Z180 1),Z3594,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z941,Z5013,Z941,Z941⟩,⟨Z1762,Z6110,Z1762,Z1762⟩,⟨Z2602,Z6971,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z430 65),Z3828,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u87 Z1157 87),Z5376,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u104 Z2004 104),Z6316,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2757 53),Z7190,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z628 78),Z4308,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1322,Z5575,Z1322,Z1322⟩,⟨Z2210,Z6536,Z2210,Z2210⟩,⟨(R u124 Z3098 124),Z7409,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨Z35,Z3430,Z7763,Z35⟩,⟨Z750,Z4648,Z750,Z750⟩,⟨(R Z1578 u23 23),Z5862,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2418,Z6859,Z2418,Z2418⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3644,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u4 Z990 4),Z5074,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,Z6158,Z1815,Z1815⟩,⟨Z2666,Z7028,Z2666,Z2666⟩⟩,⟨⟨Z490,Z3877,Z490,Z490⟩,⟨(R u87 Z1178 87),(R (R Z5418 u91 91) u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6362,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u53 Z2818 53),Z7233,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z682 78),Z4398,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1364,(R Z5616 u96 96),Z1364,Z1364⟩,⟨(R Z2240 u123 123),Z6570,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u64 Z3170 64),Z7444,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3495,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u78 Z786 78),Z4731,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1617,Z5989,Z1617,Z1617⟩,⟨(R Z2450 u112 112),Z6905,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u87 Z321 87),Z3721,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u117 Z1059 117),(R Z5123 u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),Z6213,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2706 124),Z7077,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z546,(R Z4072 u96 96),Z546,Z546⟩,⟨(R u87 Z1211 87),(R Z5479 u91 91),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2136,Z6414,Z2136,Z2136⟩,⟨Z2892,Z7274,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z698 78),(R Z4440 u96 96),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1470,(R Z5648 u96 96),Z1470,Z1470⟩,⟨Z2316,Z6644,Z2316,Z2316⟩,⟨(R (R Z3260 u123 123) u128 128),Z7480,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3563,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z887,Z4977,Z887,Z887⟩,⟨(R u65 Z1700 65),Z6044,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6928,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z3780,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1107,Z5189,Z1107,Z1107⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6266,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u117 Z2739 117),Z7148,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4158,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u121 Z1280 121),(R Z5515 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2164,Z6474,Z2164,Z2164⟩,⟨(R u121 Z2942 121),Z7305,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z714,Z4520,Z714,Z714⟩,⟨Z1500,Z5755,Z1500,Z1500⟩,⟨(R u48 Z2349 48),Z6721,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3331,Z7561,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,Z7671,(R u65 Z23 65)⟩,⟨Z738,Z4592,Z738,Z738⟩,⟨Z1553,Z5812,Z1553,Z1553⟩,⟨(R u48 Z2406 48),Z6790,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u65 Z207 65),Z3611,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z956 87),Z5027,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1782,Z6122,Z1782,Z1782⟩,⟨Z2613,Z6978,Z2613,Z2613⟩⟩,⟨⟨Z450,Z3835,Z450,Z450⟩,⟨(R u87 Z1162 87),Z5388,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u104 Z2010 104),Z6324,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2780 117),Z7194,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4318 u91 91) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1331,Z5582,Z1331,Z1331⟩,⟨Z2216,Z6542,Z2216,Z2216⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7421,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3462,Z7787,(R u4 (R u1 Z39 1) 4)⟩,⟨Z754,Z4686,Z754,Z754⟩,⟨(R u87 Z1599 87),Z5871,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2438,Z6876,Z2438,Z2438⟩⟩,⟨⟨(R u102 Z264 102),Z3651,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u68 Z1006 68),Z5087,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),Z6170,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2678,Z7037,Z2678,Z2678⟩⟩,⟨⟨Z512,Z3882,Z512,Z512⟩,⟨Z1182,(R Z5430 u91 91),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6370,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2835 117),Z7245,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z686 78),Z4418,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1396,(R Z5624 u96 96),Z1396,Z1396⟩,⟨(R u48 Z2255 48),Z6590,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3204,Z7456,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3501,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z833,Z4919,Z833,Z833⟩,⟨(R u64 Z1621 64),Z6002,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u48 Z2455 48),Z6909,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨Z334,Z3733,Z334,Z334⟩,⟨(R u117 Z1067 117),Z5149,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z6224,Z1871,Z1871⟩,⟨Z2715,Z7093,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z555 4),Z4108,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1221,(R Z5494 u91 91),Z1221,Z1221⟩,⟨Z2145,Z6434,Z2145,Z2145⟩,⟨(R u104 Z2901 104),Z7285,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4450 u96 96),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1474,Z5717,Z1474,Z1474⟩,⟨Z2321,Z6678,Z2321,Z2321⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7491,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3570,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z897,(R Z4982 u96 96),Z897,Z897⟩,⟨Z1714,Z6056,Z1714,Z1714⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6935,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3787,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1116,(R Z5327 u96 96),Z1116,Z1116⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6284,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u117 Z2743 117),Z7168,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4186,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1300,(R Z5520 u96 96),Z1300,Z1300⟩,⟨Z2175,Z6486,Z2175,Z2175⟩,⟨(R u57 Z2951 57),Z7367,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z718,Z4548,Z718,Z718⟩,⟨Z1505,Z5764,Z1505,Z1505⟩,⟨(R (R Z2373 u14 14) u38 38),Z6736,(R (R Z2373 u14 14) u38 38),(R (R Z2373 u14 14) u38 38)⟩,⟨Z3352,Z7588,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3372,Z7639,(R u1 Z9 1)⟩,⟨Z723,Z4558,Z723,Z723⟩,⟨Z1515,Z5781,Z1515,Z1515⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6752,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩⟩,⟨⟨(R u68 Z170 68),Z3582,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z913,(R Z4989 u96 96),Z913,Z913⟩,⟨Z1736,Z6074,Z1736,Z1736⟩,⟨Z2576,Z6941,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z415 65),Z3795,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1123,(R Z5344 u96 96),Z1123,Z1123⟩,⟨(R u102 Z1969 102),Z6302,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2749 117),Z7179,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z619,(R Z4262 u96 96),Z619,Z619⟩,⟨Z1311,Z5547,Z1311,Z1311⟩,⟨(R Z2187 u122 122),Z6514,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2956 57),Z7399,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3418,Z7693,(R u65 Z28 65)⟩,⟨Z743,Z4626,Z743,Z743⟩,⟨Z1560,Z5830,Z1560,Z1560⟩,⟨(R u48 Z2411 48),Z6822,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u65 Z218 65),Z3632,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u4 Z978 4),Z5042,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1791,Z6130,Z1791,Z1791⟩,⟨Z2645,Z6992,Z2645,Z2645⟩⟩,⟨⟨(R Z465 u14 14),Z3861,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u87 Z1167 87),Z5403,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2021,Z6338,Z2021,Z2021⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7200,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z641,(R Z4362 u91 91),Z641,Z641⟩,⟨(R Z1340 u122 122),(R Z5604 u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2224,Z6554,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7430,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3472,Z7823,Z88⟩,⟨(R u48 Z765 48),Z4704,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u64 Z1610 64),Z5966,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2443,Z6886,Z2443,Z2443⟩⟩,⟨⟨Z281,Z3708,Z281,Z281⟩,⟨(R u68 Z1015 68),Z5107,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z6190,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2692 u60 60),Z7048,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z526,Z3954,Z526,Z526⟩,⟨Z1202,(R (R Z5439 u91 91) u96 96),Z1202,Z1202⟩,⟨(R u121 Z2119 121),Z6392,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2846 117),Z7253,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4430 u96 96),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1420 u60 60),(R Z5638 u96 96),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u124 Z2278 124),Z6618,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3209 u122 122),Z7465,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3530,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u65 Z851 65),(R Z4952 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u64 Z1626 64),Z6022,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6915,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R u4 Z346 4),Z3741,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1088,Z5164,Z1088,Z1088⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6242,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2729 53),Z7114,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4127,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u57 Z1242 57),(R Z5504 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2156,Z6453,Z2156,Z2156⟩,⟨(R u57 Z2921 57),Z7297,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z707,(R Z4462 u96 96),Z707,Z707⟩,⟨Z1485,Z5728,Z1485,Z1485⟩,⟨Z2336,Z6694,Z2336,Z2336⟩,⟨(R u64 (R u48 Z3284 48) 64),Z7515,(R u64 (R u48 Z3284 48) 64),(R u64 (R u48 Z3284 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,Z7648,(R u1 Z15 1)⟩,⟨Z729,Z4574,Z729,Z729⟩,⟨Z1533,Z5790,Z1533,Z1533⟩,⟨(R u78 Z2393 78),Z6762,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u68 Z174 68),Z3589,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z917,Z5007,Z917,Z917⟩,⟨(R u102 Z1744 102),Z6092,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2583,Z6955,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z424 65),Z3806,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1127,Z5371,Z1127,Z1127⟩,⟨(R Z1998 u40 40),Z6309,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2753,Z7185,Z2753,Z2753⟩⟩,⟨⟨(R Z623 u14 14),Z4282,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1317,Z5564,Z1317,Z1317⟩,⟨Z2196,Z6526,Z2196,Z2196⟩,⟨(R u57 Z3013 57),Z7404,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3425,Z7737,(R u65 Z32 65)⟩,⟨Z747,Z4642,Z747,Z747⟩,⟨Z1569,Z5855,Z1569,Z1569⟩,⟨Z2415,Z6829,Z2415,Z2415⟩⟩,⟨⟨(R Z249 u14 14),Z3639,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u4 Z986 4),Z5050,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,Z6142,Z1808,Z1808⟩,⟨(R Z2661 u123 123),Z7014,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u78 Z478 78),Z3874,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u87 Z1175 87),Z5413,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6354,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7217,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4372 u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1349,(R Z5612 u96 96),Z1349,Z1349⟩,⟨(R Z2236 u123 123),Z6561,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7440,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3489,Z7844,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u48 Z778 48),Z4718,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1614,Z5978,Z1614,Z1614⟩,⟨Z2447,Z6899,Z2447,Z2447⟩⟩,⟨⟨(R Z304 u23 23),Z3715,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5119 u96 96),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u68 Z1854 68),Z6198,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2700 124),Z7068,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4062 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1207 u23 23),(R Z5463 u91 91),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R u121 Z2126 121),Z6409,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z2877 64),Z7267,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4436 u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1447,(R Z5643 u96 96),Z1447,Z1447⟩,⟨Z2295,Z6634,Z2295,Z2295⟩,⟨Z3257,Z7471,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3547,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z877,(R Z4965 u91 91),Z877,Z877⟩,⟨(R u65 Z1689 65),Z6038,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6923,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u68 Z366 68),Z3763,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1101,Z5181,Z1101,Z1101⟩,⟨(R u117 Z1914 117),Z6254,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),Z7132,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4140 u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 Z1270 121),(R Z5511 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2161,Z6462,Z2161,Z2161⟩,⟨(R u57 Z2929 57),Z7302,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z711,(R Z4467 u96 96),Z711,Z711⟩,⟨Z1497,Z5749,Z1497,Z1497⟩,⟨Z2346,Z6716,Z2346,Z2346⟩,⟨Z3323,Z7527,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3385,Z7660,(R u65 Z20 65)⟩,⟨Z735,Z4585,Z735,Z735⟩,⟨(R u78 Z1545 78),Z5802,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2403 48),Z6781,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3595,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z942 u23 23),Z5019,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1765,Z6112,Z1765,Z1765⟩,⟨(R Z2607 u122 122),Z6972,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z3829,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u87 Z1158 87),Z5380,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u104 Z2007 104),Z6318,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2758 53),Z7191,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z629 78),Z4310,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1325,Z5576,Z1325,Z1325⟩,⟨Z2212,Z6537,Z2212,Z2212⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z7411,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3441,Z7774,(R u4 (R u1 Z36 1) 4)⟩,⟨Z751,Z4673,Z751,Z751⟩,⟨(R u87 Z1593 87),Z5864,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2419,Z6864,Z2419,Z2419⟩⟩,⟨⟨(R u78 Z256 78),Z3645,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u68 Z999 68),(R Z5075 u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,Z6160,Z1816,Z1816⟩,⟨Z2667,Z7029,Z2667,Z2667⟩⟩,⟨⟨Z493,Z3878,Z493,Z493⟩,⟨(R u87 Z1179 87),(R Z5421 u91 91),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6364,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u53 Z2820 53),Z7234,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z683 78),Z4408,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1367,(R Z5617 u96 96),Z1367,Z1367⟩,⟨(R Z2241 u123 123),Z6574,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u64 Z3171 64),Z7448,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3496,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z809 u96 96) u112 112),Z4732,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1618,Z5990,Z1618,Z1618⟩,⟨(R Z2451 u112 112),Z6906,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z322,Z3722,Z322,Z322⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5125 u96 96),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6214,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u124 Z2707 124),Z7079,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4082,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u87 Z1212 87),(R Z5480 u91 91),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2138,Z6418,Z2138,Z2138⟩,⟨(R u104 Z2895 104),Z7275,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4445 u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1471,(R Z5649 u96 96),Z1471,Z1471⟩,⟨Z2318,Z6646,Z2318,Z2318⟩,⟨(R Z3263 u123 123),Z7483,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3566,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z888,Z4978,Z888,Z888⟩,⟨(R u65 Z1703 65),Z6046,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6929,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3782,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1108,Z5192,Z1108,Z1108⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6268,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u117 Z2740 117),Z7150,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4169,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1282 u91 91),(R Z5516 u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2166,Z6478,Z2166,Z2166⟩,⟨(R u121 Z2943 121),Z7318,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z715,Z4524,Z715,Z715⟩,⟨Z1501,Z5759,Z1501,Z1501⟩,⟨(R u48 Z2351 48),Z6728,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3337,Z7562,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,Z7678,(R u65 Z24 65)⟩,⟨Z739,Z4600,Z739,Z739⟩,⟨Z1554,Z5816,Z1554,Z1554⟩,⟨(R u48 Z2407 48),Z6791,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u65 Z208 65),Z3613,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z967 u91 91),Z5028,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,Z6124,Z1787,Z1787⟩,⟨Z2621,Z6979,Z2621,Z2621⟩⟩,⟨⟨Z456,Z3837,Z456,Z456⟩,⟨(R u87 Z1163 87),Z5389,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u104 Z2011 104),Z6330,(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨(R u117 Z2781 117),Z7195,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4320 u91 91) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1336 u122 122),Z5583,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2217,Z6544,Z2217,Z2217⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7423,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3465,Z7788,(R u68 (R u65 Z62 65) 68)⟩,⟨Z755,Z4688,Z755,Z755⟩,⟨(R (R Z1602 u91 91) u96 96),Z5914,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2439,Z6879,Z2439,Z2439⟩⟩,⟨⟨(R u78 Z268 78),Z3683,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u68 Z1008 68),(R (R Z5089 u91 91) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),Z6174,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2679,Z7038,Z2679,Z2679⟩⟩,⟨⟨Z514,Z3883,Z514,Z514⟩,⟨Z1195,(R (R Z5433 u91 91) u96 96),Z1195,Z1195⟩,⟨(R u57 Z2095 57),Z6374,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7248,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u78 Z687 78),Z4420,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1397,(R Z5627 u96 96),Z1397,Z1397⟩,⟨(R Z2266 u60 60),Z6594,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3205 u122 122) u128 128),Z7457,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3503,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u65 Z840 65),Z4920,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1622 64),Z6010,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6910,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u4 Z335 4),Z3735,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u117 Z1069 117),Z5155,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),Z6226,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),Z7105,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4114,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1224,(R Z5495 u91 91),Z1224,Z1224⟩,⟨Z2147,Z6438,Z2147,Z2147⟩,⟨(R u104 Z2904 104),Z7287,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4452 u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1475,Z5719,Z1475,Z1475⟩,⟨Z2322,Z6680,Z2322,Z2322⟩,⟨(R u64 (R u48 Z3274 48) 64),Z7502,(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3574,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z899,(R Z4983 u96 96),Z899,Z899⟩,⟨Z1720,Z6058,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6936,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z387,Z3789,Z387,Z387⟩,⟨Z1117,Z5330,Z1117,Z1117⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6286,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u117 Z2744 117),Z7170,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z599,Z4188,Z599,Z599⟩,⟨Z1302,Z5540,Z1302,Z1302⟩,⟨Z2177,Z6493,Z2177,Z2177⟩,⟨(R u57 Z2952 57),Z7389,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z719,Z4549,Z719,Z719⟩,⟨Z1507,Z5766,Z1507,Z1507⟩,⟨(R u102 Z2379 102),Z6738,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3353,Z7627,Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33080 ok33080)
