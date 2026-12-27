import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1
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
private def s24147 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16911810565) (lf 90117) (lf 90117)) (node (lf 12416524453) (lf 9371927876426256826426) (lf 12416524453) (lf 12416524453)) (node (lf 14161600707) (lf 1044959921273897028) (lf 14161600707) (lf 14161600707)) (node (lf 62129856913457) (lf 8560289137286418513952) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11610988683) (lf 139646903238740) (lf 11610988683) (lf 11610988683)) (node (lf 8855301943827363070096) (lf 1144039658134208596) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1071978771065159878) (lf 8117243010447808053262) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577781943) (lf 8191345265104976052286) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214797333) (lf 1135019267826745388) (lf 2214797333) (lf 2214797333)) (node (lf 9076626847213796245654) (lf 1022431474152505358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451415) (lf 8560117993903508357140) (lf 69825364451415) (lf 69825364451415)) (lf 3162407)) (node (node (lf 1297071879269580816) (lf 981883680853770292) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 4362592315) (lf 1022418281489170468) (lf 4362592315) (lf 4362592315)) (node (lf 16175145191) (lf 6936696432321592819738) (lf 16175145191) (lf 16175145191)) (lf 3457381))) (node (node (node (lf 1597579) (lf 1080963973643681799) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 1135019269168922688) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027664485213765386246) (lf 8190993956846249820172) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1085498367919390896) (lf 8117414159328276348964) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473613) (lf 1080989262411497479) (lf 3288473613) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 8855464095949909688410) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16174948497) (lf 7231844330904412749838) (lf 16174948497) (lf 16174948497)) (lf 1139548161054703804)) (node (node (lf 14832378011) (lf 1144052855360962604) (lf 14832378011) (lf 14832378011)) (node (lf 12416622761) (lf 1022405086409916438) (lf 12416622761) (lf 12416622761)) (node (lf 14832771233) (lf 8191048005539336503318) (lf 14832771233) (lf 14832771233)) (lf 3522869)) (node (node (lf 88253503491431971867082756) (lf 1135009372893036598) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341879) (lf 1022438072832983078) (lf 8523341879) (lf 8523341879)) (node (lf 109412288176133264657432618) (lf 8560145018799807512602) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391859))) (node (node (node (lf 581639) (lf 918839886160166976) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 9371972915721065496640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698520779) (lf 8191093036038052151308) (lf 14698520779) (lf 14698520779)) (node (lf 2056439) (lf 8191201142220318539824) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 138554572144647) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 1022395190134030348) (lf 103916265447573) (lf 103916265447573)) (node (lf 47834326425623) (lf 8117414147233648443406) (lf 47834326425623) (lf 47834326425623)) (lf 3293443)) (node (node (lf 846764701211852940) (lf 1144019866924613678) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150620029082) (lf 1130500273828397082) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280612) (lf 8191102048734865047574) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3350935)) (node (node (lf 8412526040113757855876) (lf 138550679617590) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738356162593) (lf 1022439173015715888) (lf 35738356162593) (lf 35738356162593)) (node (lf 1941613) (lf 6789194540624220913696) (lf 1941613) (lf 1941613)) (lf 3211649))) (node (node (node (lf 1006739467) (lf 1035940071326973957) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446957) (lf 1135032464113958988) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939109294114947140) (lf 8117450174931155845132) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007221) (lf 8191210153817619808312) (lf 2007221) (lf 2007221))) (node (node (lf 10182836929063844724740) (lf 1135006073687015468) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 1130525561656688652) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029609626) (lf 6051252713483388846100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293461)) (node (node (lf 1812127759) (lf 9371765743541136310324) (lf 1812127759) (lf 1812127759)) (node (lf 139100906021045) (lf 1022420480244023328) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108608413863) (lf 7674701301061115166742) (lf 128108608413863) (lf 128108608413863)) (lf 3424597)) (node (node (lf 1384489) (lf 8486367067296275890234) (lf 1384489) (lf 1384489)) (node (lf 106115691421857) (lf 1044959920737026108) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906480301) (lf 7231979448788838760480) (lf 15906480301) (lf 15906480301)) (lf 1080958476085460997)))) (node (node (node (node (lf 548875) (lf 139647037456430) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 9371972912422530613306) (lf 15637881001) (lf 15637881001)) (node (lf 55530505183301) (lf 1022439175163199568) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454063665) (lf 6936768495413189017636) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13758734477) (lf 131948912230407) (lf 13758734477) (lf 13758734477)) (node (lf 3959873587) (lf 1144046255204073556) (lf 3959873587) (lf 3959873587)) (node (lf 1071978771065127054) (lf 6493947546356924235790) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2007225) (lf 8191345268403510935620) (lf 2007225) (lf 2007225))) (node (node (lf 6107389979) (lf 981879282807259180) (lf 6107389979) (lf 6107389979)) (node (lf 35737953558581) (lf 1022405086275698708) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827035) (lf 8560136008302017871892) (lf 1827035) (lf 1827035)) (lf 3375405)) (node (node (lf 12953329809) (lf 1135026964945125428) (lf 12953329809) (lf 12953329809)) (node (lf 69823350956087) (lf 1022424878559035428) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638241449) (lf 8117288053041151606810) (lf 15638241449) (lf 15638241449)) (lf 3408231))) (node (node (node (lf 7158066364012550996100) (lf 138550680018998) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 1080969471202066496) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899528773) (lf 7010438364923710062604) (lf 4899528773) (lf 4899528773)) (node (lf 958547) (lf 7231916401692590342182) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 138553767026788) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286613) (lf 1135039062123348058) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107619411) (lf 8560009904213916385294) (lf 6107619411) (lf 6107619411)) (lf 2089087)) (node (node (lf 12684845197) (lf 138550679355438) (lf 12684845197) (lf 12684845197)) (node (lf 34638710399003) (lf 1022418280549646358) (lf 34638710399003) (lf 34638710399003)) (node (lf 827491) (lf 6936696430122569564182) (lf 827491) (lf 827491)) (lf 3522871)) (node (node (lf 125905424130211) (lf 1135012671427969078) (lf 125905424130211) (lf 125905424130211)) (node (lf 140200551866551) (lf 846773493613166640) (lf 140200551866551) (lf 140200551866551)) (node (lf 1941707) (lf 8560226083593100328986) (lf 1941707) (lf 1941707)) (lf 3252619))) (node (node (node (lf 1630343) (lf 1026926274868150277) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 9372026958916594040896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 8117360102938608271372) (lf 1663115) (lf 1663115)) (node (lf 2056419) (lf 7674728336952530599984) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 1144046255808168048) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 1022405085738827788) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 8117423154432903200782) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 990895282450497676) (lf 139646433132590) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1548349) (lf 1022425977399590938) (lf 1548349) (lf 1548349)) (node (lf 130307766132901) (lf 8191147084731138834454) (lf 130307766132901) (lf 130307766132901)) (lf 3342661)) (node (node (lf 56628540203047) (lf 8855464076158700388406) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738222010401) (lf 1130506872911527992) (lf 35738222010401) (lf 35738222010401)) (node (lf 7315693645) (lf 8117360113933724549152) (lf 7315693645) (lf 7315693645)) (lf 94567060062252))) (node (node (node (lf 10403029131) (lf 138552156397644) (lf 10403029131) (lf 10403029131)) (node (lf 106114751766697) (lf 9371981929517390020684) (lf 106114751766697) (lf 106114751766697)) (node (lf 8117504253868195217548) (lf 8191345237617185357836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023543) (lf 8191345261806441168952) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1135007173198659628) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 1022399588314824718) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398294605) (lf 8117288049742616723476) (lf 51133398294605) (lf 51133398294605)) (lf 3490079)) (node (node (lf 6375563279) (lf 7527136372163099492404) (lf 6375563279) (lf 6375563279)) (node (lf 12953559221) (lf 1022424878290599968) (lf 12953559221) (lf 12953559221)) (node (lf 9076870068535266394278) (lf 7674728322658879438870) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424599)) (node (node (lf 7046766631) (lf 8855355991966666555450) (lf 7046766631) (lf 7046766631)) (node (lf 106115557171377) (lf 1130517868430622782) (lf 106115557171377) (lf 106115557171377)) (node (lf 7584210991) (lf 8560145022098342395936) (lf 7584210991) (lf 7584210991)) (lf 138550008184837)))) (node (node (node (node (lf 1204357) (lf 1080962875676033076) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 1135039059975864378) (lf 3959791659) (lf 3959791659)) (node (lf 125907840311491) (lf 1022439175968505948) (lf 125907840311491) (lf 125907840311491)) (node (lf 132507191877809) (lf 8117360116132747804708) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3154239499) (lf 1035947767908483077) (lf 3154239499) (lf 3154239499)) (node (lf 12550840499) (lf 1144034160575987798) (lf 12550840499) (lf 12550840499)) (node (lf 1513271052884049936) (lf 7231817309306648477710) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1040507) (lf 8560289163674697580624) (lf 1040507) (lf 1040507))) (node (node (lf 14698111123) (lf 1135026964408254508) (lf 14698111123) (lf 14698111123)) (node (lf 11511056563710483300376) (lf 1130504671472320532) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1827037) (lf 5903651740395191353366) (lf 1827037) (lf 1827037)) (lf 3440943)) (node (node (lf 87650737709102135901454371) (lf 9371972909123995729972) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 34638576148527) (lf 1022413883576811558) (lf 34638576148527) (lf 34638576148527)) (node (lf 893003) (lf 7674638252865355120666) (lf 893003) (lf 893003)) (lf 3359083))) (node (node (node (lf 565253) (lf 1080966174076698682) (lf 565253) (lf 565253)) (node (lf 90673421238057828838834188) (lf 138551350706240) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028805) (lf 8191029985643268849676) (lf 7047028805) (lf 7047028805)) (node (lf 811059) (lf 8560136018197622521894) (lf 811059) (lf 811059))) (node (node (lf 14026940559) (lf 1080990361923141637) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 9371981942711529554020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119860928987282) (lf 7010555459613533536270) (lf 119860928987282) (lf 119860928987282)) (lf 1148555360443678942)) (node (node (lf 12684894357) (lf 102260219002926) (lf 12684894357) (lf 12684894357)) (node (lf 94905178124558541550600218) (lf 1022431474689376278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892579) (lf 8117288050842128351254) (lf 1892579) (lf 1892579)) (lf 3309881)) (node (node (lf 99517413531813) (lf 1135019268497834038) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650863194298) (lf 1130507971886301232) (lf 139650863194298) (lf 139650863194298)) (node (lf 1958091) (lf 6936714450018637217824) (lf 1958091) (lf 1958091)) (lf 3416479))) (node (node (node (lf 1106053) (lf 1080969471201902599) (lf 1106053) (lf 1106053)) (node (lf 34637770711055) (lf 1144026463994544204) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921925) (lf 7674674273965792755724) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 8191291214212866113584) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 139654889267326) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1022420478901846028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608357357895706) (lf 8560226076996030562318) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293449)) (node (node (lf 4228128795) (lf 1144039658134208558) (lf 4228128795) (lf 4228128795)) (node (lf 35738221977645) (lf 1130525562596212762) (lf 35738221977645) (lf 35738221977645)) (node (lf 9003056068993060733092) (lf 8117396137233185439766) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457357)) (node (node (lf 100616656707747) (lf 1135033562149208118) (lf 100616656707747) (lf 100616656707747)) (node (lf 4362575905) (lf 1022438074040942648) (lf 4362575905) (lf 4362575905)) (node (lf 16980517101) (lf 7010591498306157215776) (lf 16980517101) (lf 16980517101)) (lf 864785695381127212))) (node (node (node (lf 7453250302387237781643) (lf 1144026463994478599) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833297) (lf 119852807929940) (lf 132503030833297) (lf 132503030833297)) (node (lf 8707854109071898083468) (lf 5903633721598635327502) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798679) (lf 8560172059089269456956) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546404981246148614) (lf 9371783753541599313964) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 1022407284896333838) (lf 105015777091735) (lf 105015777091735)) (node (lf 139103053766861) (lf 7674584206371291693076) (lf 139103053766861) (lf 139103053766861)) (lf 3277089)) (node (node (lf 6375858199) (lf 1135012671293751348) (lf 6375858199) (lf 6375858199)) (node (lf 16980123837) (lf 1022438072430329888) (lf 16980123837) (lf 16980123837)) (node (lf 62129454243941) (lf 8117504223624242528278) (lf 62129454243941) (lf 62129454243941)) (lf 3440987)) (node (node (lf 3825606697) (lf 1080966172667183162) (lf 3825606697) (lf 3825606697)) (node (lf 869299194305118368) (lf 1130525565012131902) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175194343) (lf 8191237162221244547104) (lf 16175194343) (lf 16175194343)) (lf 1144008872278605868)))) (node (node (node (node (lf 1335431) (lf 1144013270459334708) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 918839882871832640) (lf 11611234443) (lf 11611234443)) (node (lf 125358017388676) (lf 6493893502061884063756) (lf 125358017388676) (lf 125358017388676)) (node (lf 132506789224625) (lf 8117396144929766834212) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214731791) (lf 1035953265466703877) (lf 2214731791) (lf 2214731791)) (node (lf 12282388643) (lf 138553900974166) (lf 12282388643) (lf 12282388643)) (node (lf 1974481) (lf 6493974567954688507918) (lf 1974481) (lf 1974481)) (lf 2089211)) (node (node (lf 981886983751221386) (lf 9371972904725949218860) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953526455) (lf 1022431474555158548) (lf 12953526455) (lf 12953526455)) (node (lf 1826977) (lf 7010456384819777716246) (lf 1826977) (lf 1826977)) (lf 3375413)) (node (node (lf 11476983971) (lf 9372026952319524274228) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705583) (lf 1022421580158320678) (lf 69823216705583) (lf 69823216705583)) (node (lf 909355) (lf 8191201130125690634266) (lf 909355) (lf 909355)) (lf 3285391))) (node (node (node (lf 1613957) (lf 138550948438074) (lf 1613957) (lf 1613957)) (node (lf 97318390243469) (lf 1135026965750431808) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107521091) (lf 7674566187574735667212) (lf 6107521091) (lf 6107521091)) (node (lf 2056437) (lf 6936804530807277813808) (lf 2056437) (lf 2056437))) (node (node (lf 11879587985) (lf 1144040758115811430) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 1135039062928654438) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544200348022960848916) (lf 7674674275065304383502) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 8523751489)) (node (node (lf 14832607393) (lf 138550947823662) (lf 14832607393) (lf 14832607393)) (node (lf 103916399648923) (lf 1044959918186889238) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 8117306065240637866006) (lf 57731139018789) (lf 57731139018789)) (lf 3473723)) (node (node (lf 6641602578041397330052) (lf 1144014369366638646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356260913) (lf 1130517867491098672) (lf 35738356260913) (lf 35738356260913)) (node (lf 2056395) (lf 8560027928508030550048) (lf 2056395) (lf 2056395)) (lf 3441023))) (node (node (node (lf 1384581) (lf 138551351107648) (lf 1384581) (lf 1384581)) (node (lf 1450033) (lf 1144026463994560588) (lf 1450033) (lf 1450033)) (node (lf 51132727140421) (lf 8191201122429109239820) (lf 51132727140421) (lf 51132727140421)) (node (lf 7852564533) (lf 8117414170323392626744) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 1144008871808188460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 1022425976460066828) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510733439131) (lf 6124994653782087483412) (lf 121510733439131) (lf 121510733439131)) (lf 3326221)) (node (node (lf 6375612439) (lf 138554572144686) (lf 6375612439) (lf 6375612439)) (node (lf 12953559227) (lf 1022413883174158368) (lf 12953559227) (lf 12953559227)) (node (lf 108203214782563847118798918) (lf 7674692293861860409366) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293521)) (node (node (lf 1035920284480454790) (lf 7527136375461634375738) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362477601) (lf 1022424880169648188) (lf 4362477601) (lf 4362477601)) (node (lf 15906676941) (lf 8560118000500578123808) (lf 15906676941) (lf 15906676941)) (lf 981879282806915077))) (node (node (node (lf 9887797105876965343236) (lf 16912121861) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080969475564863656) (lf 1080983764853276756) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14966988943) (lf 6936651389728249266190) (lf 14966988943) (lf 14966988943)) (node (lf 2023655) (lf 8560280145480326545468) (lf 2023655) (lf 2023655))) (node (node (lf 100065692762246) (lf 8412580083304722071596) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015642742935) (lf 1130504671069667342) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810637) (lf 7674638249566820237332) (lf 1810637) (lf 1810637)) (lf 3195173)) (node (node (lf 10551960982613441822734) (lf 9371864822732938641460) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 9298023808194401697964) (lf 1022408385884373028) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129454227497) (lf 8560280124589605617686) (lf 62129454227497) (lf 62129454227497)) (lf 3318163)) (node (node (lf 11879653543) (lf 138550948053050) (lf 11879653543) (lf 11879653543)) (node (lf 4765294659) (lf 1022438074846249028) (lf 4765294659) (lf 4765294659)) (node (lf 1958119) (lf 8191291205416773091360) (lf 1958119) (lf 1958119)) (lf 126450682675205))))) (node (node (node (node (node (lf 155655) (lf 16912523310) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 8486529196882861523002) (lf 15637749925) (lf 15637749925)) (node (lf 14161633475) (lf 1022431477910601798) (lf 14161633475) (lf 14161633475)) (node (lf 7584211025) (lf 6936723459416915230756) (lf 7584211025) (lf 7584211025))) (node (node (lf 13758472331) (lf 139646433132551) (lf 13758472331) (lf 13758472331)) (node (lf 1466419) (lf 138553900974164) (lf 1466419) (lf 1466419)) (node (lf 999913480043151502) (lf 8191029986742780477454) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2023657) (lf 8191246189211708604484) (lf 2023657) (lf 2023657))) (node (node (lf 3825410069) (lf 9371864818334892130348) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 1022438071222370318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087639) (lf 7010609506107596963860) (lf 6376087639) (lf 6376087639)) (lf 3211559)) (node (node (lf 12953329809) (lf 138550545399860) (lf 12953329809) (lf 12953329809)) (node (lf 69823350956091) (lf 1022420480512458788) (lf 69823350956091) (lf 69823350956091)) (node (lf 132506789404841) (lf 7010483408616565243930) (lf 132506789404841) (lf 132506789404841)) (lf 3506533))) (node (node (node (lf 1335443) (lf 1080963975187660854) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 9371864829330008408128) (lf 33538393350181) (lf 33538393350181)) (node (lf 12027736542807803314182) (lf 6493920523659648335884) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1085498367650955440) (lf 8191201135623248773156) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5435957261) (lf 1080989263955099748) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 1135032465053483098) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 7674566188674247294990) (lf 1728595) (lf 1728595)) (lf 1139548161054572732)) (node (node (lf 10403094669) (lf 138550545121326) (lf 10403094669) (lf 10403094669)) (node (lf 12953526441) (lf 1022407285433204758) (lf 12953526441) (lf 12953526441)) (node (lf 1712289) (lf 8559982887014198624278) (lf 1712289) (lf 1712289)) (lf 3408183)) (node (node (lf 88255274378863047984037892) (lf 7527136373262611120182) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 1044959919260631078) (lf 8523341871) (lf 8523341871)) (node (lf 1958125) (lf 8117450182627737239578) (lf 1958125) (lf 1958125)) (lf 3424627))) (node (node (node (lf 1171591) (lf 105558753935365) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486564) (lf 1135033562820296768) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 7010555458514021908492) (lf 13758980235) (lf 13758980235)) (node (lf 2023651) (lf 7231979457584931782704) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 138554572333168) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1022398488668962828) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 8191201123528620867598) (lf 52232641372183) (lf 52232641372183)) (lf 3416479)) (node (node (lf 990879889287708812) (lf 138552155930670) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9224227824150619963546) (lf 1022420479841370138) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598382910851810972958756) (lf 7010555464011580047382) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3375425)) (node (node (lf 1368103) (lf 8412697182392592056374) (lf 1368103) (lf 1368103)) (node (lf 4362592305) (lf 1130525564072607792) (lf 4362592305) (lf 4362592305)) (node (lf 7584194661) (lf 6936768493214165762080) (lf 7584194661) (lf 7584194661)) (lf 3342721))) (node (node (node (lf 1812045835) (lf 1080976068271767559) (lf 1812045835) (lf 1812045835)) (node (lf 91880723694654925561987088) (lf 9371972922318135263308) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100344827939107644646129676) (lf 8191237151226128269324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980549861) (lf 7674728341350577111096) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981044251920580612) (lf 9371756731943835041836) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 65425170161703) (lf 1044959917515800588) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224362949183415074970) (lf 6789122476433113088020) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326229)) (node (node (lf 4228079639) (lf 837768492509249588) (lf 4228079639) (lf 4228079639)) (node (lf 12685107373) (lf 1130506871300915232) (lf 12685107373) (lf 12685107373)) (node (lf 131407143297191) (lf 8117423158830949711894) (lf 131407143297191) (lf 131407143297191)) (lf 3473749)) (node (node (lf 2751782949) (lf 1135012671696404538) (lf 2751782949) (lf 2751782949)) (node (lf 106115691389105) (lf 1130531062436134972) (lf 106115691389105) (lf 106115691389105)) (node (lf 1957999) (lf 7674701306558673305632) (lf 1957999) (lf 1957999)) (lf 1080958477495304236)))) (node (node (node (node (lf 286739) (lf 864790093427638324) (lf 286739) (lf 286739)) (node (lf 8560118009301034123428) (lf 8855473085556978401338) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 55531042086981) (lf 1130525566220091472) (lf 55531042086981) (lf 55531042086981)) (node (lf 7583965233) (lf 7010555471708161441828) (lf 7583965233) (lf 7583965233))) (node (node (lf 7527046280383705464964) (lf 16912138245) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959840803) (lf 139654889193556) (lf 3959840803) (lf 3959840803)) (node (lf 1071978770662473870) (lf 6789095451536813932558) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1908921) (lf 8560289157077627813956) (lf 1908921) (lf 1908921))) (node (node (lf 50031738707987) (lf 138550008528940) (lf 50031738707987) (lf 50031738707987)) (node (lf 94298575369917379513745432) (lf 1022407285298987028) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 17114587355) (lf 8191210134026410508308) (lf 17114587355) (lf 17114587355)) (lf 3440941)) (node (node (lf 1335331) (lf 9371927873127721943092) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 1022431475628900388) (lf 4362592303) (lf 4362592303)) (node (lf 16175145129) (lf 8191075029336124031002) (lf 16175145129) (lf 16175145129)) (lf 3424615))) (node (node (node (lf 106501) (lf 1144014369970962486) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651620) (lf 138551350689856) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416071) (lf 7231799293808627335180) (lf 5436416071) (lf 5436416071)) (node (lf 958515) (lf 7231952430489609371686) (lf 958515) (lf 958515))) (node (node (lf 9731956877) (lf 1144039658134208517) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 9372026973210245202010) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586627) (lf 6493992582353198022670) (lf 6107586627) (lf 6107586627)) (lf 8523604031)) (node (node (lf 14832328845) (lf 1144014369366392878) (lf 14832328845) (lf 14832328845)) (node (lf 32439015923739) (lf 1022420479572934678) (lf 32439015923739) (lf 32439015923739)) (node (lf 843875) (lf 7010483406417541988374) (lf 843875) (lf 843875)) (lf 3211577)) (node (node (lf 99517413499043) (lf 9371810780636921724982) (lf 99517413499043) (lf 99517413499043)) (node (lf 105565935583414) (lf 1022420481317765168) (lf 105565935583414) (lf 105565935583414)) (node (lf 1941675) (lf 8191345245313766752282) (lf 1941675) (lf 1941675)) (lf 3449251))) (node (node (node (lf 204817) (lf 1026926277083037760) (lf 204817) (lf 204817)) (node (lf 8707709976289488437388) (lf 1144052856703139904) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698504387) (lf 8191147079233580695564) (lf 14698504387) (lf 14698504387)) (node (lf 2056403) (lf 8117450194722365145136) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 139654889193477) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1022407284762116108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52233044189211) (lf 8191210130727875624974) (lf 52233044189211) (lf 52233044189211)) (lf 3211529)) (node (node (lf 990895282853150860) (lf 16912138286) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 35738222026805) (lf 1022431474957811738) (lf 35738222026805) (lf 35738222026805)) (node (lf 9003074085041039229124) (lf 8560081966206000955414) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162439)) (node (node (lf 88858040197222780681601030) (lf 1135032462637563958) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362575929) (lf 1022421581366280248) (lf 4362575929) (lf 4362575929)) (node (lf 7315693613) (lf 8191147090228696973344) (lf 7315693613) (lf 7315693613)) (lf 810742499852582956))) (node (node (node (lf 10403045515) (lf 138552156414028) (lf 10403045515) (lf 10403045515)) (node (lf 132503030833321) (lf 1135039061183823948) (lf 132503030833321) (lf 132503030833321)) (node (lf 8707800064226900869260) (lf 5534689832924518449166) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800679) (lf 7231979464182001549372) (lf 8523800679) (lf 8523800679))) (node (node (lf 5838675991) (lf 9371765739143089799212) (lf 5838675991) (lf 5838675991)) (node (lf 105015777091763) (lf 1022401787338113038) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853197) (lf 6125057704176870785044) (lf 14832853197) (lf 14832853197)) (lf 3522847)) (node (node (lf 6375858203) (lf 864790090139303988) (lf 6375858203) (lf 6375858203)) (node (lf 139101174472885) (lf 1022425977802244128) (lf 139101174472885) (lf 139101174472885)) (node (lf 9076843046387410583718) (lf 8117450180428713984022) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473751)) (node (node (lf 3288670245) (lf 1135019268766269498) (lf 3288670245) (lf 3288670245)) (node (lf 106115288670369) (lf 1022438074443595838) (lf 106115288670369) (lf 106115288670369)) (node (lf 8523735143) (lf 7305793446681575456800) (lf 8523735143) (lf 8523735143)) (lf 138550008913964)))) (node (node (node (node (lf 1335429) (lf 138550545784884) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 9372026955618059157562) (lf 3959808043) (lf 3959808043)) (node (lf 112163408068740) (lf 1044959922884509788) (lf 112163408068740) (lf 112163408068740)) (node (lf 132507057856721) (lf 8191147092427720228900) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 79174434898054) (lf 138553095569413) (lf 79174434898054) (lf 79174434898054)) (node (lf 12148170915) (lf 138553766740054) (lf 12148170915) (lf 12148170915)) (node (lf 12396716465226405969936) (lf 7674539167076483022862) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1007707) (lf 8560289170271767347292) (lf 1007707) (lf 1007707))) (node (node (lf 12550627467) (lf 9371927868729675431980) (lf 12550627467) (lf 12550627467)) (node (lf 106115288719541) (lf 1022420479438716948) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967087313) (lf 6493947550754970746902) (lf 14967087313) (lf 14967087313)) (lf 3457327)) (node (node (lf 11208532131) (lf 1135033562014990388) (lf 11208532131) (lf 11208532131)) (node (lf 4228341815) (lf 1022418281623388198) (lf 4228341815) (lf 4228341815)) (node (lf 892971) (lf 8191147086930162090010) (lf 892971) (lf 892971)) (lf 3391851))) (node (node (node (lf 1155205) (lf 1080966172666970119) (lf 1155205) (lf 1155205)) (node (lf 97318390292645) (lf 1144019866924793920) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047094345) (lf 8117261023746805940236) (lf 7047094345) (lf 7047094345)) (node (lf 679987) (lf 8117423167627042734118) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 138553900974085) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 1135039062794436708) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 46734814781461) (lf 7674638246268285353998) (lf 46734814781461) (lf 46734814781461)) (lf 1148555360443678910)) (node (node (lf 14832378005) (lf 102260353220654) (lf 14832378005) (lf 14832378005)) (node (lf 94905178115550791936065562) (lf 1022438071759241238) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859779) (lf 8191075027137100775446) (lf 1859779) (lf 1859779)) (lf 3359035)) (node (node (lf 125905692598437) (lf 9371864823832450269238) (lf 125905692598437) (lf 125905692598437)) (node (lf 139650863194294) (lf 1022424879364341808) (lf 139650863194294) (lf 139650863194294)) (node (lf 1958059) (lf 7010501426313609642016) (lf 1958059) (lf 1958059)) (lf 3359103))) (node (node (node (lf 1187975) (lf 1080969472745799744) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 1035940071327055948) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388921869) (lf 8117396131735627300876) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 8560280138883256778800) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 864785690750468140) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 1022421578413490188) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584816600607743361050) (lf 8191345238716696985614) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195149)) (node (node (lf 6375612443) (lf 1080990361923141678) (lf 6375612443) (lf 6375612443)) (node (lf 1423172670715281460) (lf 1022407286104293408) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 9003074083391570215076) (lf 8191183113528157863958) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490125)) (node (node (lf 127005875314855) (lf 1135039059707428918) (lf 127005875314855) (lf 127005875314855)) (node (lf 35737953509409) (lf 1044959920468590648) (lf 35737953509409) (lf 35737953509409)) (node (lf 16175177933) (lf 7674674284960909033504) (lf 16175177933) (lf 16175177933)) (lf 864785695515344940))) (node (node (node (lf 1155085) (lf 126450682986501) (lf 1155085) (lf 1155085)) (node (lf 132504104607913) (lf 131948912230484) (lf 132504104607913) (lf 132504104607913)) (node (lf 14966989003) (lf 6124994650483552600078) (lf 14966989003) (lf 14966989003)) (node (lf 7986798647) (lf 8117504244514963456060) (lf 7986798647) (lf 7986798647))) (node (node (lf 100065692762246) (lf 7527136367765052981292) (lf 100065692762246) (lf 100065692762246)) (node (lf 135802505339063) (lf 1130493675953225742) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832853197) (lf 8117306064141126238228) (lf 14832853197) (lf 14832853197)) (lf 3326241)) (node (node (lf 6375858191) (lf 9371810779537410097204) (lf 6375858191) (lf 6375858191)) (node (lf 12685058221) (lf 1022439171941974048) (lf 12685058221) (lf 12685058221)) (node (lf 57731273498697) (lf 8191291199919214952470) (lf 57731273498697) (lf 57731273498697)) (lf 3473755)) (node (node (lf 7046832169) (lf 138550948036666) (lf 7046832169) (lf 7046832169)) (node (lf 869299194305052832) (lf 1044959920871243838) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 17114734831) (lf 7674737335355692335136) (lf 17114734831) (lf 17114734831)) (lf 1144008872412823596)))) (node (node (node (node (lf 1597575) (lf 1035927976698888197) (lf 1597575) (lf 1597575)) (node (lf 12550758563) (lf 8043699256020504772672) (lf 12550758563) (lf 12550758563)) (node (lf 1630279) (lf 6936615359831718608908) (lf 1630279) (lf 1630279)) (node (lf 1085498367919587536) (lf 7010609514903689986084) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288473615) (lf 1035953267547095140) (lf 3288473615) (lf 3288473615)) (node (lf 12282388627) (lf 138554572144726) (lf 12282388627) (lf 12282388627)) (node (lf 1712273) (lf 6789122473134578204686) (lf 1712273) (lf 1712273)) (lf 2056411)) (node (node (lf 10805797013) (lf 9371981911925203976236) (lf 10805797013) (lf 10805797013)) (node (lf 12416639145) (lf 1022438071625023508) (lf 12416639145) (lf 12416639145)) (node (lf 14966988961) (lf 7231817313704694988822) (lf 14966988961) (lf 14966988961)) (lf 3424565)) (node (node (lf 8338730055520019054755) (lf 1144052855897833524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341883) (lf 1022424878693253158) (lf 8523341883) (lf 8523341883)) (node (lf 811083) (lf 7674701303260138422298) (lf 811083) (lf 811083)) (lf 3457393))) (node (node (node (lf 122887) (lf 138550948454458) (lf 122887) (lf 122887)) (node (lf 130304007577765) (lf 9371927879724791709760) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107521035) (lf 8117288045344570212364) (lf 6107521035) (lf 6107521035)) (node (lf 2007267) (lf 7010591507102250238000) (lf 2007267) (lf 2007267))) (node (node (lf 14027071633) (lf 1144040758250029158) (lf 14027071633) (lf 14027071633)) (node (lf 103915996995733) (lf 9372026979807314968678) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544308434414017740820) (lf 8560117990604973473806) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 211114689167424)) (node (node (lf 12684796045) (lf 1144016568389681198) (lf 12684796045) (lf 12684796045)) (node (lf 105015911276699) (lf 1022405086678351898) (lf 105015911276699) (lf 105015911276699)) (node (lf 59930162274341) (lf 8191093041535610290198) (lf 59930162274341) (lf 59930162274341)) (lf 3506491)) (node (node (lf 8412490009117514285188) (lf 1026920777310191670) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356228145) (lf 990888681689284656) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056363) (lf 7231871362397781671968) (lf 2056363) (lf 2056363)) (lf 3473791))) (node (node (node (lf 1384593) (lf 1144019867394883648) (lf 1384593) (lf 1384593)) (node (lf 35737416622125) (lf 8855419052257054507084) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388872717) (lf 8560136003903971360780) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852433461) (lf 8191201146618365050936) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 7527082324569524437036) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 1022431474018287628) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245066907) (lf 6789077440436839301140) (lf 122610245066907) (lf 122610245066907)) (lf 3178773)) (node (node (lf 4228128783) (lf 1144046255204073518) (lf 4228128783) (lf 4228128783)) (node (lf 139101174472891) (lf 1130500274231050272) (lf 139101174472891) (lf 139101174472891)) (node (lf 108203214782563847118798886) (lf 8117414151631694954518) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342673)) (node (node (lf 8486322021408760414342) (lf 864793388674187322) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 96716463925156082222497824) (lf 1022425979681292348) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906676909) (lf 7010609512704666730528) (lf 15906676909) (lf 15906676909)) (lf 1026915279751708677))) (node (node (node (lf 81000834017446539126980612) (lf 16912523348) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080961228892078224) (lf 138553095569492) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 13624729743) (lf 7010438366023221690382) (lf 13624729743) (lf 13624729743)) (node (lf 2023607) (lf 8117450202418946539582) (lf 2023607) (lf 2023607))) (node (node (lf 1677910037) (lf 1135012670756880428) (lf 1677910037) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 1022420479036063758) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2072797) (lf 8560081965106489327636) (lf 2072797) (lf 2072797)) (lf 3227941)) (node (node (lf 1318945) (lf 1026919677798547508) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 747687706351681572) (lf 1564735) (lf 1564735)) (node (lf 13282160193960214593576) (lf 8560289131788860375062) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3514795)) (node (node (lf 12416524455) (lf 8486484160886587736122) (lf 12416524455) (lf 12416524455)) (node (lf 13356277955) (lf 1130524465903140932) (lf 13356277955) (lf 13356277955)) (node (lf 2089199) (lf 8560226086891635212320) (lf 2089199) (lf 2089199)) (lf 131950321729582))))) (node (node (node (node (node (lf 286727) (lf 16912539694) (lf 286727) (lf 286727)) (node (lf 12416589993) (lf 8855464078357723643962) (lf 12416589993) (lf 12416589993)) (node (lf 1613893) (lf 1022438074980466758) (lf 1613893) (lf 1613893)) (node (lf 7584161873) (lf 7010510435711887654948) (lf 7584161873) (lf 7584161873))) (node (node (lf 11611021453) (lf 139647037456468) (lf 11611021453) (lf 11611021453)) (node (lf 3691421747) (lf 1144040757645852756) (lf 3691421747) (lf 3691421747)) (node (lf 1071971074081079438) (lf 8559964868217642598414) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2023609) (lf 8191291225207982391364) (lf 2023609) (lf 2023609))) (node (node (lf 3825475609) (lf 138550008512556) (lf 3825475609) (lf 3825475609)) (node (lf 9076653868811560468630) (lf 1130525561790906382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604059) (lf 7674692292762348781588) (lf 8523604059) (lf 8523604059)) (lf 3227943)) (node (node (lf 1319057) (lf 1144013269855027252) (lf 1319057) (lf 1319057)) (node (lf 35738356211759) (lf 1022421580024102948) (lf 35738356211759) (lf 35738356211759)) (node (lf 15638257833) (lf 7231844337501482516506) (lf 15638257833) (lf 15638257833)) (lf 3539301))) (node (node (node (lf 1597587) (lf 138550679355397) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 981890277923520576) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503777987) (lf 6936642381429482881036) (lf 15503777987) (lf 15503777987)) (node (lf 1085497268139327664) (lf 8560136017098110894116) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3288604689) (lf 138553766739973) (lf 3288604689) (lf 3288604689)) (node (lf 33538661834773) (lf 9371972930014716657754) (lf 33538661834773) (lf 33538661834773)) (node (lf 5839167571) (lf 8117288046444081840142) (lf 5839167571) (lf 5839167571)) (lf 1139548160517701820)) (node (node (lf 12684845205) (lf 1026920777309929518) (lf 12684845205) (lf 12684845205)) (node (lf 864792845495992488) (lf 1022408384944848918) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 122060556337312) (lf 6493974572352735019030) (lf 122060556337312) (lf 122060556337312)) (lf 3424567)) (node (node (lf 95119098552483) (lf 8412580088802280210486) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691405495) (lf 1022418282294476848) (lf 106115691405495) (lf 106115691405495)) (node (lf 1941731) (lf 8117504225823265783834) (lf 1941731) (lf 1941731)) (lf 3506547))) (node (node (node (lf 1237127) (lf 105562042433600) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 9371981922920320254016) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663171) (lf 7231916387398939181068) (lf 1663171) (lf 1663171)) (node (lf 2023635) (lf 8117423173124600873008) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 1144046255673950320) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 1022399588180606988) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248672326) (lf 7231979438893234110478) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3514795)) (node (node (lf 990895282853200020) (lf 1144026463994478638) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9224218816401005428890) (lf 1130507970409906202) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076771388835266596) (lf 7674638250666331865110) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3547567)) (node (node (lf 56628003282983) (lf 8855419040162426601526) (lf 56628003282983) (lf 56628003282983)) (node (lf 4362592289) (lf 1044959919931719728) (lf 4362592289) (lf 4362592289)) (node (lf 7584194637) (lf 7010555469509138186272) (lf 7584194637) (lf 7584194637)) (lf 126452897726469))) (node (node (node (lf 2885787659) (lf 1080976069815566412) (lf 2885787659) (lf 2885787659)) (node (lf 91882494582086001678942224) (lf 8855473095452583051340) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912724033677) (lf 8191291194421656813580) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980549813) (lf 8117450199120411656248) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925139) (lf 7084369473998944649260) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 1022398488803180558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 6936696429023057936404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211543)) (node (node (lf 6375563287) (lf 1135009372758818868) (lf 6375563287) (lf 6375563287)) (node (lf 16980091067) (lf 1022421579755667488) (lf 16980091067) (lf 16980091067)) (node (lf 135805189808295) (lf 8191210135125922136086) (lf 135805189808295) (lf 135805189808295)) (lf 3490133)) (node (node (lf 3288670247) (lf 9371810782835944980538) (lf 3288670247) (lf 3288670247)) (node (lf 106115691389089) (lf 1022424880303865918) (lf 106115691389089) (lf 106115691389089)) (node (lf 7584211047) (lf 8117423164328507850784) (lf 7584211047) (lf 7584211047)) (lf 1080958476085460999)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035926877187244037) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1135033562417643578) (lf 1400875) (lf 1400875)) (node (lf 97926090784102505085681668) (lf 1044959922079203408) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 111225344864161882050265136) (lf 7231916400593078714404) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1171471) (lf 16912138247) (lf 1171471) (lf 1171471)) (node (lf 3959840787) (lf 1080983764853276758) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 6936669404126758780942) (lf 1712209) (lf 1712209)) (node (lf 135256306679992) (lf 8191345275000580702288) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 50031738707979) (lf 1144008871808516140) (lf 50031738707979) (lf 50031738707979)) (node (lf 11511056563710617616408) (lf 1022413882368851988) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2089183) (lf 8560226080294565445652) (lf 2089183) (lf 2089183)) (lf 3457325)) (node (node (lf 2617548835) (lf 8855464075059188760628) (lf 2617548835) (lf 2617548835)) (node (lf 69823350956079) (lf 1022438072698765348) (lf 69823350956079) (lf 69823350956079)) (node (lf 1080992019110461608) (lf 8560009910810986151962) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3457383))) (node (node (node (lf 172037) (lf 1026922978548154426) (lf 172037) (lf 172037)) (node (lf 90673421184014633310388236) (lf 1144019866924777536) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047028807) (lf 7674521151578461880332) (lf 7047028807) (lf 7047028807)) (node (lf 974947) (lf 8117396146029278461990) (lf 974947) (lf 974947))) (node (node (lf 10805715087) (lf 1144039658604183652) (lf 10805715087) (lf 10805715087)) (node (lf 33538661720085) (lf 1144052858447970394) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569923) (lf 6936714440123032567822) (lf 14698569923) (lf 14698569923)) (lf 115457101795695841518534718)) (node (node (lf 14832607387) (lf 864793387331960878) (lf 14832607387) (lf 14832607387)) (node (lf 94905178124558541550665770) (lf 1022424877619511318) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 811043) (lf 7231844335302459260950) (lf 811043) (lf 811043)) (lf 3227961)) (node (node (lf 125905692565667) (lf 8412634131997808754742) (lf 125905692565667) (lf 125905692565667)) (node (lf 1144019871287689398) (lf 1130506872374657072) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1958115) (lf 6125057710773940551712) (lf 1958115) (lf 1958115)) (lf 3187075))) (node (node (node (lf 598033) (lf 1035933474257108997) (lf 598033) (lf 598033)) (node (lf 34637904994343) (lf 1080976068271833164) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698504331) (lf 8560081960708442816524) (lf 14698504331) (lf 14698504331)) (node (lf 2056371) (lf 8560172052492199690288) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 139654889250942) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1022408384273760268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825608357357961290) (lf 7674728318260832927758) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227913)) (node (node (lf 2214813719) (lf 138553095569454) (lf 2214813719) (lf 2214813719)) (node (lf 35738222026797) (lf 1130517866014703642) (lf 35738222026797) (lf 35738222026797)) (node (lf 9003074085041039229092) (lf 6936804516513626652694) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342663)) (node (node (lf 88859811120682653817520134) (lf 9371972910223507357750) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738221944865) (lf 1130507972423172152) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315497005) (lf 8560081971703559094304) (lf 7315497005) (lf 7315497005)) (lf 810742499986800684))) (node (node (node (lf 11476787339) (lf 1144026463994478597) (lf 11476787339) (lf 11476787339)) (node (lf 106114751766673) (lf 9372026965513663807564) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132620) (lf 7010429358823966933006) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523800663) (lf 7674701321951836094524) (lf 8523800663) (lf 8523800663))) (node (node (lf 5838659603) (lf 8486340038001930223660) (lf 5838659603) (lf 5838659603)) (node (lf 101717107957911) (lf 1130488178395004942) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353243) (lf 6493992585651732906004) (lf 16980353243) (lf 16980353243)) (lf 3211553)) (node (node (lf 4228046863) (lf 8043645206227906461748) (lf 4228046863) (lf 4228046863)) (node (lf 12953559213) (lf 1022431475360464928) (lf 12953559213) (lf 12953559213)) (node (lf 9076870067985174806694) (lf 8191237156723686408214) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359067)) (node (node (lf 3825541157) (lf 9371864826031473524794) (lf 3825541157) (lf 3825541157)) (node (lf 7121298999747529801888) (lf 1130524465500487742) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449927727) (lf 7674728328156437577760) (lf 7449927727) (lf 7449927727)) (lf 138550008930348)))) (node (node (node (node (lf 1138823) (lf 138550545801268) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 1144052856300486714) (lf 11611234467) (lf 11611234467)) (node (lf 125357547602052) (lf 5903597691702104670220) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507057856689) (lf 7231952429390097743908) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187857) (lf 138553095921754) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1144039658134208598) (lf 12148170899) (lf 12148170899)) (node (lf 1712333) (lf 8117261024846317568014) (lf 1712333) (lf 1712333)) (lf 1007675)) (node (node (lf 14698111115) (lf 8855464070661142249516) (lf 14698111115) (lf 14698111115)) (node (lf 101717107974313) (lf 1022424877485293588) (lf 101717107974313) (lf 101717107974313)) (node (lf 14967087265) (lf 6789095455934860443670) (lf 14967087265) (lf 14967087265)) (lf 3260721)) (node (node (lf 11476967587) (lf 9371981916323250487348) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705591) (lf 1022420480646676518) (lf 69823216705591) (lf 69823216705591)) (node (lf 909411) (lf 8560081968405024210970) (lf 909411) (lf 909411)) (lf 3441003))) (node (node (node (lf 1220741) (lf 1080966174210916410) (lf 1220741) (lf 1220741)) (node (lf 103915728511147) (lf 8412697187890150195264) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663051) (lf 7010483400919983849484) (lf 1663051) (lf 1663051)) (node (lf 111830139851395718072385586) (lf 8191210143922015158310) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 138553901228134) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447603) (lf 9372026978707803340900) (lf 103916265447603) (lf 103916265447603)) (node (lf 51132995510293) (lf 8191147080333092323342) (lf 51132995510293) (lf 51132995510293)) (lf 1148555360443547838)) (node (node (lf 12684894349) (lf 981886979388424238) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124557991190806554) (lf 1022439171270885398) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859747) (lf 8560009908611962896406) (lf 1859747) (lf 1859747)) (lf 3391803)) (node (node (lf 125906229469349) (lf 1080963973643927606) (lf 125906229469349) (lf 125906229469349)) (node (lf 139650796044470) (lf 882802292242808880) (lf 139650796044470) (lf 139650796044470)) (node (lf 1859787) (lf 7231862355198526914592) (lf 1859787) (lf 1859787)) (lf 3383707))) (node (node (node (lf 1384583) (lf 138551350525957) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 1080976068271849548) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 42336231399437) (lf 7010609501709550452748) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056518695862450) (lf 8560289146082511536176) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013756563) (lf 94563637510188) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 1130507969470382092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825607806998102042) (lf 8560289127390813863950) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244301)) (node (node (lf 2214780943) (lf 138553900974126) (lf 2214780943) (lf 2214780943)) (node (lf 106115557187765) (lf 1022408385615937568) (lf 106115557187765) (lf 106115557187765)) (node (lf 65427989127207) (lf 8560117995003019984918) (lf 65427989127207) (lf 65427989127207)) (lf 3211601)) (node (node (lf 127005875298467) (lf 9372026953419035902006) (lf 127005875298467) (lf 127005875298467)) (node (lf 4362543153) (lf 1022421581634715708) (lf 4362543153) (lf 4362543153)) (node (lf 16175177901) (lf 8117396142730743578656) (lf 16175177901) (lf 16175177901)) (lf 918828887084204037))) (node (node (node (lf 42334217674763) (lf 131948912214021) (lf 42334217674763) (lf 42334217674763)) (node (lf 132504104607889) (lf 16912138324) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966988999) (lf 6493929531958414721038) (lf 14966988999) (lf 14966988999)) (node (lf 7986667575) (lf 8560226102284798001212) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134634630) (lf 864785692092792876) (lf 10134634630) (lf 10134634630)) (node (lf 101717107859607) (lf 1022408384407977998) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 6789194534027151147028) (lf 16980353243) (lf 16980353243)) (lf 3359011)) (node (node (lf 10551960982613844508694) (lf 8855355988668131672116) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 16980091061) (lf 1130525562998865952) (lf 16980091061) (lf 16980091061)) (node (lf 57731273498665) (lf 8560226081394077073430) (lf 57731273498665) (lf 57731273498665)) (lf 3490139)) (node (node (lf 7046897705) (lf 1144016568389894202) (lf 7046897705) (lf 7046897705)) (node (lf 869299194036617376) (lf 1022425980218163268) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1974511) (lf 8560181050895361425440) (lf 1974511) (lf 1974511)) (lf 105562042269742)))) (node (node (node (node (lf 1204363) (lf 1080963973643681797) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 8412634137495366893632) (lf 12550758539) (lf 12550758539)) (node (lf 56630687899719) (lf 7010402336126691033100) (lf 56630687899719) (lf 56630687899719)) (node (lf 1085498367919587504) (lf 7231970443788607258660) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5435957263) (lf 1080989262411497477) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 1144046255204073558) (lf 12550824099) (lf 12550824099)) (node (lf 16174948557) (lf 6936696425724523053070) (lf 16174948557) (lf 16174948557)) (lf 2056379)) (node (node (lf 10805797005) (lf 1135039059036340268) (lf 10805797005) (lf 10805797005)) (node (lf 106115288703145) (lf 1044959918052671508) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810641) (lf 7674539171474529533974) (lf 1810641) (lf 1810641)) (lf 3473717)) (node (node (lf 1351717) (lf 7084387493895012302902) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 1022425978204897318) (lf 4228309039) (lf 4228309039)) (node (lf 811051) (lf 8117423161029972967450) (lf 811051) (lf 811051)) (lf 3482023))) (node (node (node (lf 188423) (lf 1144016568994218042) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 8855464081656258527296) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679563) (lf 8191075021639542636556) (lf 1679563) (lf 1679563)) (node (lf 2007251) (lf 8191183127821809025072) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 138554572144645) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 1144052859253276774) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 7010609502809062080526) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3162371)) (node (node (lf 14832279693) (lf 105558753935406) (lf 14832279693) (lf 14832279693)) (node (lf 105015911211163) (lf 1130491477735243802) (lf 105015911211163) (lf 105015911211163)) (node (lf 64328208785445) (lf 6789149499130388987926) (lf 64328208785445) (lf 64328208785445)) (lf 3522875)) (node (node (lf 8412526037914533249156) (lf 1035927976699150390) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356228129) (lf 1022438073504071728) (lf 35738356228129) (lf 35738356228129)) (node (lf 1663147) (lf 7674593220167616217120) (lf 1663147) (lf 1663147)) (lf 3506559))) (node (node (node (lf 92368641507460) (lf 1144019867529101376) (lf 92368641507460) (lf 92368641507460)) (node (lf 62125695688749) (lf 1135026966555738188) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132727140365) (lf 7231979437793722482700) (lf 51132727140365) (lf 51132727140365)) (node (lf 2072821) (lf 8560136028093227171896) (lf 2072821) (lf 2072821))) (node (node (lf 46732801122323) (lf 810742496564248620) (lf 46732801122323) (lf 46732801122323)) (node (lf 65425170178103) (lf 1022438071088152588) (lf 65425170178103) (lf 65425170178103)) (node (lf 9224371956933029675210) (lf 7010438369321756573716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195157)) (node (node (lf 6375612431) (lf 139654889193518) (lf 6375612431) (lf 6375612431)) (node (lf 103916399665325) (lf 1022418281220735008) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563297027211302) (lf 8191201127926667378710) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375445)) (node (node (lf 1035927981128999046) (lf 8043645209526441345082) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 106115691421881) (lf 1130512370738184252) (lf 106115691421881) (lf 106115691421881)) (node (lf 16980484301) (lf 8117414157129253093408) (lf 16980484301) (lf 16980484301)) (lf 1026915279751708679))) (node (node (node (lf 9887797121270329483268) (lf 16912539732) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1080969475564863632) (lf 1144034160575987796) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14966907023) (lf 7231799294908138962958) (lf 14966907023) (lf 14966907023)) (node (lf 17114783975) (lf 8191237178713918963774) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797335) (lf 9371810775139363586092) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925158) (lf 1022421578547707918) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353229) (lf 7674674278363839266836) (lf 16980353229) (lf 16980353229)) (lf 3260709)) (node (node (lf 4362346521) (lf 138550545383476) (lf 4362346521) (lf 4362346521)) (node (lf 35738356244535) (lf 792723701014855716) (lf 35738356244535) (lf 35738356244535)) (node (lf 132506789404901) (lf 6493974574551758274586) (lf 132506789404901) (lf 132506789404901)) (lf 3375461)) (node (node (lf 15637749927) (lf 8855419042361449857082) (lf 15637749927) (lf 15637749927)) (node (lf 13624713411) (lf 1022439174357893188) (lf 13624713411) (lf 13624713411)) (node (lf 1974385) (lf 8191345248612301635616) (lf 1974385) (lf 1974385)) (lf 131948911902727))))) (node (node (node (node (node (lf 155659) (lf 139646903238702) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 1135032462905999418) (lf 15637815465) (lf 15637815465)) (node (lf 55531042021443) (lf 1044959921408114758) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584161841) (lf 7231871364596804927524) (lf 7584161841) (lf 7584161841))) (node (node (lf 13758505101) (lf 119852807929861) (lf 13758505101) (lf 13758505101)) (node (lf 3959857203) (lf 138554572144724) (lf 3959857203) (lf 3959857203)) (node (lf 1071978771065159822) (lf 5903651735997144842254) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2007273) (lf 8560226106682844512324) (lf 2007273) (lf 2007273))) (node (node (lf 1269787) (lf 1144008871808499756) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 1022399588717477908) (lf 1515577) (lf 1515577)) (node (lf 8523604055) (lf 8117414150532183326740) (lf 8523604055) (lf 8523604055)) (lf 3309863)) (node (node (lf 1581217) (lf 8855419039062914973748) (lf 1581217) (lf 1581217)) (node (lf 4362592311) (lf 1130507971080994852) (lf 4362592311) (lf 4362592311)) (node (lf 16175145189) (lf 7674566195271317061658) (lf 16175145189) (lf 16175145189)) (lf 3359079))) (node (node (node (lf 1597603) (lf 138550680002614) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 1026926274868314176) (lf 33538393350157) (lf 33538393350157)) (node (lf 126457193447558) (lf 6936651388628737638412) (lf 126457193447558) (lf 126457193447558)) (node (lf 974965) (lf 8191345250811324891172) (lf 974965) (lf 974965))) (node (node (lf 5436088337) (lf 138553767010404) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286629) (lf 1135033564565127258) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107603027) (lf 8191075022739054264334) (lf 6107603027) (lf 6107603027)) (lf 9335178535360133824700)) (node (node (lf 14832328853) (lf 1080963973643681838) (lf 14832328853) (lf 14832328853)) (node (lf 1531963) (lf 1022413882503069718) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 6789122477532624715798) (lf 1859683) (lf 1859683)) (lf 3473719)) (node (node (lf 99517145063587) (lf 8855301946572114755638) (lf 99517145063587) (lf 99517145063587)) (node (lf 140200686117047) (lf 1130504673351368752) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056429) (lf 8191291202118238208026) (lf 2056429) (lf 2056429)) (lf 3539315))) (node (node (node (lf 1368199) (lf 105562176651328) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 1135039060378517568) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1794251) (lf 7674638245168773726220) (lf 1794251) (lf 1794251)) (node (lf 2023603) (lf 8191210149419573297200) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 1144046255204073479) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 1022401787203895308) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672278) (lf 7674701296663068655630) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3383707)) (node (node (lf 990895282853200012) (lf 16912121902) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9224227823600260169882) (lf 1022424877887946778) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307766132933) (lf 8117360108436166410262) (lf 130307766132933) (lf 130307766132933)) (lf 3227973)) (node (node (lf 56628003266595) (lf 1135026965079343158) (lf 56628003266595) (lf 56628003266595)) (node (lf 35738222010417) (lf 1022420481854636088) (lf 35738222010417) (lf 35738222010417)) (node (lf 7584194605) (lf 7674638256163890004000) (lf 7584194605) (lf 7584194605)) (lf 16912539653))) (node (node (node (lf 9597722763) (lf 138552155930629) (lf 9597722763) (lf 9597722763)) (node (lf 91882494649641645356941328) (lf 1135033563625603148) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8707854109071898132676) (lf 8560226075896518934540) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443547829) (lf 8117504242315940200504) (lf 16443547829) (lf 16443547829))) (node (node (lf 98966046916740) (lf 8855256905078282829868) (lf 98966046916740) (lf 98966046916740)) (node (lf 93696104730989123407855638) (lf 1130484879860072462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 7010483405318030360596) (lf 1810525) (lf 1810525)) (lf 3408159)) (node (node (lf 4228079631) (lf 9371783757939645825076) (lf 4228079631) (lf 4228079631)) (node (lf 106115557138605) (lf 1130507970812559392) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076870068535266394310) (lf 8560145016600784257046) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539285)) (node (node (lf 3825541159) (lf 8486421110491804434490) (lf 3825541159) (lf 3825541159)) (node (lf 106115691323553) (lf 1022431477373730878) (lf 106115691323553) (lf 106115691323553)) (node (lf 8523751535) (lf 8191210140623480274976) (lf 8523751535) (lf 8523751535)) (lf 1080958477629521964)))) (node (node (node (node (lf 1138821) (lf 1080962875541815348) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 9371981919621785370682) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 1130531063778312272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507192074417) (lf 7674638258362913259556) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3154255887) (lf 16912539734) (lf 3154255887) (lf 3154255887)) (node (lf 12282405043) (lf 138553095569494) (lf 12282405043) (lf 12282405043)) (node (lf 1513254010118275088) (lf 7010456380421731205134) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2056315) (lf 8560280156475442823248) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 8855419034664868462636) (lf 12550627475) (lf 12550627475)) (node (lf 11511056563710617518104) (lf 1022418280415428628) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 17114587355) (lf 8191345242015231868948) (lf 17114587355) (lf 17114587355)) (lf 3522861)) (node (node (lf 2885984291) (lf 1135032462503346228) (lf 2885984291) (lf 2885984291)) (node (lf 8523358271) (lf 1044959919126413348) (lf 8523358271) (lf 8523358271)) (node (lf 909421) (lf 7010555466210603302938) (lf 909421) (lf 909421)) (lf 3309929))) (node (node (node (lf 303109) (lf 1026922978682372154) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651596) (lf 981890277923536960) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416069) (lf 8117243009348296425484) (lf 5436416069) (lf 5436416069)) (node (lf 974899) (lf 7231970444888118886438) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 1144039658738401380) (lf 11879456911) (lf 11879456911)) (node (lf 93089501971846011145191444) (lf 1135033565236215908) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14698569875) (lf 6936768483318561112078) (lf 14698569875) (lf 14698569875)) (lf 140204310257855)) (node (node (lf 10805747853) (lf 918836583665713198) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124558541550665754) (lf 1022425977131155478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876195) (lf 7674566193072293806102) (lf 1876195) (lf 1876195)) (lf 3277113)) (node (node (lf 125906229436579) (lf 8855355989767643299894) (lf 125906229436579) (lf 125906229436579)) (node (lf 1144019871287689398) (lf 1022421580829409328) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2056431) (lf 6789140497428692369440) (lf 2056431) (lf 2056431)) (lf 3219847))) (node (node (node (lf 79791760605869320014184452) (lf 1080969472611582016) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 138552155996236) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 7231952416195958210572) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 8117504237917893689392) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 139654889193479) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 1022413881831981068) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608357357961242) (lf 8117504219226196017166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260681)) (node (node (lf 2214813711) (lf 138553766740014) (lf 2214813711) (lf 2214813711)) (node (lf 33539064504365) (lf 1022438072027676698) (lf 33539064504365) (lf 33539064504365)) (node (lf 8707908163813707907236) (lf 7674674279463350894614) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440973)) (node (node (lf 88859811120685952419553286) (lf 8855473083357955145782) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4362575921) (lf 1022424879901212728) (lf 4362575921) (lf 4362575921)) (node (lf 16175177957) (lf 6936804522011184791584) (lf 16175177957) (lf 16175177957)) (lf 864785690750451717))) (node (node (node (lf 13624270987) (lf 1144026464464650316) (lf 13624270987) (lf 13624270987)) (node (lf 132504104607917) (lf 1144052857508446284) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854107422429315212) (lf 5682272792713718054926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800631) (lf 8117423179721670639676) (lf 8523800631) (lf 8523800631))) (node (node (lf 5838921751) (lf 1135009372221947948) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091751) (lf 1022405085873045518) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810651) (lf 6936714443421567451156) (lf 1810651) (lf 1810651)) (lf 3244321)) (node (node (lf 6375530511) (lf 8412580087702768582708) (lf 6375530511) (lf 6375530511)) (node (lf 139101174472877) (lf 1130517866417356832) (lf 139101174472877) (lf 139101174472877)) (node (lf 1908841) (lf 8191246163922941165590) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 7046766629) (lf 1035930175722389562) (lf 7046766629) (lf 7046766629)) (node (lf 869299194305118384) (lf 999903577525436478) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8523735087) (lf 8117450185926272122912) (lf 8523735087) (lf 8523735087)) (lf 1144008871808172037)))) (node (node (node (node (lf 1204359) (lf 1144013270325116980) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 918839882737614912) (lf 12550774955) (lf 12550774955)) (node (lf 1026932878448541828) (lf 6051171644292049518604) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507057660081) (lf 7674674287159932289060) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1140973581) (lf 138553095938138) (lf 1140973581) (lf 1140973581)) (node (lf 12550856883) (lf 1080990361923141718) (lf 12550856883) (lf 12550856883)) (node (lf 16174948557) (lf 8191048001141289992206) (lf 16174948557) (lf 16174948557)) (lf 2072827)) (node (node (lf 14698373275) (lf 1135032461966475308) (lf 14698373275) (lf 14698373275)) (node (lf 12416639157) (lf 1022425976996937748) (lf 12416639157) (lf 12416639157)) (node (lf 1827025) (lf 6936669408524805292054) (lf 1827025) (lf 1827025)) (lf 3309873)) (node (node (lf 12013838499) (lf 1135039059573211188) (lf 12013838499) (lf 12013838499)) (node (lf 4228341807) (lf 1130506871703568422) (lf 4228341807) (lf 4228341807)) (node (lf 909387) (lf 8117396139432208695322) (lf 909387) (lf 909387)) (lf 3457387))) (node (node (node (lf 1351813) (lf 138550947823621) (lf 1351813) (lf 1351813)) (node (lf 103915728511141) (lf 8855419045659984740416) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107537483) (lf 7231844329804901122060) (lf 6107537483) (lf 6107537483)) (node (lf 2023669) (lf 8191345251910836518950) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 138553901244518) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 1144052859119059044) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509879364) (lf 6936804512115580141582) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 9408965512754617893054)) (node (node (lf 14832377997) (lf 1080966172666970158) (lf 14832377997) (lf 14832377997)) (node (lf 105016045559963) (lf 1130525562327777302) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 6125057705276382412822) (lf 1876069) (lf 1876069)) (lf 3440955)) (node (node (lf 125906229502117) (lf 138550679601206) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 1022431476434206768) (lf 1581121) (lf 1581121)) (node (lf 1859755) (lf 8117306070738196004896) (lf 1859755) (lf 1859755)) (lf 3408255))) (node (node (node (lf 1187973) (lf 138551351091264) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 138552156012620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132458688525) (lf 7674692288364302270476) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852564565) (lf 7674692312553558081592) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161240211) (lf 138550008201260) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 1022424876948422668) (lf 1499191) (lf 1499191)) (node (lf 122610379350227) (lf 5903633724897170210836) (lf 122610379350227) (lf 122610379350227)) (lf 3260685)) (node (node (lf 4228128791) (lf 1144040757645852718) (lf 4228128791) (lf 4228128791)) (node (lf 106115557187757) (lf 792721501991600160) (lf 106115557187757) (lf 106115557187757)) (node (lf 57731273252903) (lf 7010609507207108591638) (lf 57731273252903) (lf 57731273252903)) (lf 3244369)) (node (node (lf 819747502366670982) (lf 1144052856032051254) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4362543137) (lf 1130507972691607612) (lf 4362543137) (lf 4362543137)) (node (lf 16980484325) (lf 8191183119025716002848) (lf 16980484325) (lf 16980484325)) (lf 918828887084204039))) (node (node (node (lf 9887652990688889487364) (lf 131950455947348) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 864788446778294416) (lf 139646433149012) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14027382927) (lf 6789077437138304417806) (lf 14027382927) (lf 14027382927)) (node (lf 2089207) (lf 8191345264005464424508) (lf 2089207) (lf 2089207))) (node (node (lf 12215050374) (lf 8043645201829859950636) (lf 12215050374) (lf 12215050374)) (node (lf 135802102669463) (lf 1022413881966198798) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353229) (lf 6936768486617095995412) (lf 16980353229) (lf 16980353229)) (lf 3424547)) (node (node (lf 10551960982613844508686) (lf 1135019268363616308) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 16980091053) (lf 1044959918857977888) (lf 16980091053) (lf 16980091053)) (node (lf 62129454227529) (lf 8191345243114743496726) (lf 62129454227529) (lf 62129454227529)) (lf 3539291)) (node (node (lf 11342766245) (lf 1035930175722405946) (lf 11342766245) (lf 11342766245)) (node (lf 869298094524989600) (lf 1022431477776384068) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 17114718439) (lf 8117504229121800667168) (lf 17114718439) (lf 17114718439)) (lf 105562176487470)))) (node (node (node (node (lf 1335435) (lf 1080963975053443126) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 8855355995265201438784) (lf 1417261) (lf 1417261)) (node (lf 56630687883331) (lf 7674485122781442850828) (lf 56630687883331) (lf 56630687883331)) (node (lf 8892402629997261095088) (lf 7674692301558441803812) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214731789) (lf 1080989263820882020) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 139654889193558) (lf 12550824083) (lf 12550824083)) (node (lf 14027432081) (lf 7010483402019495477262) (lf 14027432081) (lf 14027432081)) (lf 1139548161054703836)) (node (node (lf 12684894363) (lf 9372026947921477763116) (lf 12684894363) (lf 12684894363)) (node (lf 12953526453) (lf 1022401787874983958) (lf 12953526453) (lf 12953526453)) (node (lf 1810593) (lf 8117261029244364079126) (lf 1810593) (lf 1810593)) (lf 3506485)) (node (node (lf 55528894341157) (lf 8855274924974350483510) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216672815) (lf 1022431475763118118) (lf 69823216672815) (lf 69823216672815)) (node (lf 614443) (lf 8191210137324945391642) (lf 614443) (lf 614443)) (lf 3359091))) (node (node (node (lf 319495) (lf 918839886025949248) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 1135032463308652608) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980291) (lf 7010501415318493364236) (lf 13758980291) (lf 13758980291)) (node (lf 2007219) (lf 7010609521500759752752) (lf 2007219) (lf 2007219))) (node (node (lf 7674638256168252850316) (lf 138554572316784) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447589) (lf 1144052859924365424) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509764628) (lf 7674692289463813898254) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3227907)) (node (node (lf 14832607373) (lf 138551350525998) (lf 14832607373) (lf 14832607373)) (node (lf 9224227824150620029098) (lf 1022413882771505178) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280644) (lf 8117315072439892623382) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195197)) (node (node (lf 8412526040113556504708) (lf 1080963973643943990) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592313) (lf 999895880944042032) (lf 4362592313) (lf 4362592313)) (node (lf 9224444023323630321834) (lf 8560036935707285307424) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539327))) (node (node (node (lf 1138699) (lf 1026932871938015239) (lf 1138699) (lf 1138699)) (node (lf 62126769446959) (lf 8855464088253328293964) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132458639373) (lf 8117423153333391573004) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007269) (lf 8117423177522647384120) (lf 2007269) (lf 2007269))) (node (node (lf 46732801155093) (lf 8043591158634331406380) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772698647) (lf 1022439170599796748) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675162) (lf 8117243013746342936596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277077)) (node (node (lf 6375858209) (lf 1135007173735530548) (lf 6375858209) (lf 6375858209)) (node (lf 12685107381) (lf 1130504672277626912) (lf 12685107381) (lf 12685107381)) (node (lf 131407277777063) (lf 7231979443291280621590) (lf 131407277777063) (lf 131407277777063)) (lf 3391829)) (node (node (lf 1035927981061849222) (lf 8412580091001303466042) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691421873) (lf 1022431477239513148) (lf 106115691421873) (lf 106115691421873)) (node (lf 16980484269) (lf 8191201133424225517600) (lf 16980484269) (lf 16980484269)) (lf 1035922479140667397))) (node (node (node (lf 9731940491) (lf 139646433132549) (lf 9731940491) (lf 9731940491)) (node (lf 1080969475564830864) (lf 138553766740052) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 16040648847) (lf 7674521152677973508110) (lf 16040648847) (lf 16040648847)) (node (lf 17114783927) (lf 8117504245614475083838) (lf 17114783927) (lf 17114783927))) (node (node (lf 3825410071) (lf 8855355984270085161004) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651925142) (lf 1022424877082640398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 8117396136133673811988) (lf 1826911) (lf 1826911)) (lf 3326245)) (node (node (lf 4362346513) (lf 1144013269855010868) (lf 4362346513) (lf 4362346513)) (node (lf 35738356244527) (lf 1022413883442593828) (lf 35738356244527) (lf 35738356244527)) (node (lf 15638257893) (lf 6789122479731647971354) (lf 15638257893) (lf 15638257893)) (lf 3424613)) (node (node (lf 11879653541) (lf 1135026965347778618) (lf 11879653541) (lf 11879653541)) (node (lf 14161584323) (lf 1130525565414785092) (lf 14161584323) (lf 14161584323)) (node (lf 62129856913489) (lf 8560280130087163756576) (lf 62129856913489) (lf 62129856913489)) (lf 131950455947310))))))
set_option maxRecDepth 524288 in
private def p24147 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ac2f584990d3a20e434d8895006600e4294868f0b7211ac43485c9086e21ec32b84a7081613a429f877d0f6a1db43c8879f09a61684195863497f70c7c1684b458f3a1e024cec39b07422672366c7a90d9a013a248c491168a013a5f4c7b10f4218d236ec7af0db92f8e36986ca97bb1bbc0c04b5f8b5e2d7c5d84bd7884e122a392c7ab0e492f3632c87a38f561e8c31a4bc98cd617ac243848509fe106c3568f070ab12eb63c687388ed719c4262876b0ab12d9e2748a6e96bf22dc34586190b1620b434d8bad129e3d3c5b38b5f14712eb62dc85af174f010c024848496cf16e429b894f00ba3d3c05a80af174e1444236841916be2eb2369c7af0da52d7e34c869d17922d7c1df83b116cd2f2634c869d07ae0f141d88bcc975b28ac510840b09d22fea5d3c5b90b5e121a5cbc3b105f9253e05c805c916f16bc417c4990c3520b632486410b5e18e44a7882d0b0e187430d854b0d1a153410280bd007201747698019174e16bc32486410ad2012434e88b7107621645cb882e974f081418f826f03712e5e1a6834b0fda06dc40a482f97c62e5c2ab8bdc905b16bc416882f040a162c30e482f974e16bc4178621114e22a47aa4b6381760172417c3b7129e1a6434e8ab7140e229c454838300ba09c448b834d07622f5a416c94f0c8218e4346858b105a2f245d383d507ae2eb44178b62974f2e9c45388a91e9e28fa5d3c5af176120b64a786390c821a342c585af174e20b47ab834f122e28fc1378bb0974f0f3c1e883cb174e2d7c417c0b9114e22a402e482d8b5e1a744ef882f105a2fa47a9805c9eaf19342d78639131e0b3c01a88a9147e01747a78f538c4202ec1fb4f51810a091a5f6c4a10c412fa6417882d1e9d2ec624c8620970f3a943914b458d9a1ea43ab4ad584e201724a7cad5129d1bee3d486fa915b22b4457805c95ab192432085af0d3a18e42c38f510c3a1a342a683e9046e0de24a7c3490d361a6434786410b721a7431c8ab71546281c4a7850502122d14094812d15aa1a342c08aaf0bd619ac24c86ad08da1edc53087b1086e1dbc39a84d50c660cba56acb4502521a6455b869d140e253c4538be906d20db41ee83e90646070448b8ad5176208945c34be9968a04b4094811f0d322adc34e8a07129e22a44538a3f1eba2d9c56a8bed07b22ec47a98f5714c211745f44f5d8d321a741d84f5b816201725a2c699156e1a74503894f0d362a8c0848b450b5e126431083df07613d662748a7e9eaf08147aac4a100b9253e1cc894e9ea716e42d7849d0c42186c2368207016a01727a8c6490c8219842c3868d057e15327a7c27504e601727a6c0ff098d3d2e18280cf01e9086679c84e30b7e12bc25682191e9308540144f47823e04b46f24f458e7a1d143bb47698f561da27a1c0bd00b93d063a2873c9e7f1c9c3c6c79d0f193bce2d08ef30e713bc634a83951de13cf612d825486fb1a541be8ef09e770e0474e4f398b6a193c2714f37892e121279ac43d08cd3c3e34e8e99068a3a6c14e829f1e1d1b3e367804e9d331a742de821b043a3a62799c6ef0e5b1ea439647318ef21cc2798c4a9098d1b1e36387089e5f1e5c2d04f2d8be61ac2795c5d5088e3c82794c4ed0d4618f426e4f0d8d3a194c14e829f1e1a139278fcf1f0ed13c962f08f249e4f085c1b18f258112091a791c7b50ed909f61b2869d1d6103e606780f884f309f402d82789e4317d42df4f1f8f561ee278ec449088a00a22aec52b0ab93c6e21e8f029e3307f40fb854c9e2f14c429a81d89e2b1b1c3c885a08eeb07e413b46c58d8a1dd2789c08904913c463d8876e9e1f1134786c44b00513c2e221843f00511b0e361876e9e1315c42ad4f079dfe1ee2782c5330a6a00a23a8c79d0ea13ac627b8eb09e07178476a4f01894e13a42664ef78d22083c77b4eff8f561e2a77ec20f04ba094a3c9c7930b411dae3c6879d0ed53bee1248ef9816a09fa77bc38d04b63bae3568eeb04a53bd62d087731de71e743cb4ef185120cb272ac60b0c0a3952777cdc51a8605346c747138f3a1c4a776c69104260e6412b86ad1dd71c4c3ce87ba9dd3031c07341d7808e075a187c30f009e1cbc367c7990d9d157e023855f03b13b9e01b81f7032606f216ac2f106490b2e165863f05a93b9602381f903ad3b8e06680cb0ca93b86148833e9dbf0a3c17f4edd832606ea76dc661059d3b660fc81f7048537ae6f5842b085237b26f5cdf3085e37aa76bcb6b08562db276ac69d042e16fa6dcc43d0b7d00060048001096a10326d6cdad1b7e078c6dc4dad83d207bc6d64ed3808e07ec02e4ce5824604a46724ed180920172767c6070c1637ea766c3e9047a0a02765c3251d9319841694ec7825e04d416946f98f5e1be23a5c7ad0e953b1634b85d70cc61a82761c69709f60dc432e86a29d830c8c02e4ebf8d2219bc1d086ac9d7b1e8c3d587369d531a6c2848ea89d771ed439946c38d861eda74bce9709c93a8629486590b963a8275cc29105a53ade3b684a708161b1c3ae84b69d6b1a5c2ef83770cba1a82759c52f0a953ac62ee86a49d5f0c7c1674ead82120cd2755c0ef02e93aa622384dc9d4f1edc752c7b10e693a8e143832c9d43067c2a24e9f8b421edc3c9c7b10f253a76349810906611ece3da87b29d37138c32983449d33138c74bc4ad095e00a274ac67f0d6d) (q (ReplayFast.packedGroup 6 0x1e743864b5f806600e424e84708f4314440a1479786be00d401b86611d711d0e1098ea28e6b349c64d81611afd14ee2c08679116d0ea62fa8bb0859716042f8861c846b0ea47a94051895214042674013846a18ec32882cb0f2e204c3c88581116a0144009803700b2200c0ec87430a76209c39a81c916f11e5e01a803717f51d0e02c80510f22160400981d910060b2c11a863b0e863db4409853b9eee2d7a165c857046a190c3c88581116a15bc01c854b114e14a419588031eae14ec40982cb0fd611460cf8e148597200c2f685b50b6e15bc0198037007209141248619069211ac4348f650b921964294869504260a1c19687330e721ed43ce877d0f2e14fc2d0845508a22b6a11acbad0f22160445a856f0072152c4538529006a0144009803700b2200c0ec85ed046a1cd43a188270ce607245bd8e0719d6156c3c487b10f423824330831f05960b4414883e110720e447024e098b0222d441386730072152c4538529102619641428e289c070a8432a47438e86204c3c5c6611ed91d0e18c867b1006016402887910b02004c0ec87350ade00e42a588a70a5219643a182fd05060a5c41c869504263dcc3f585cb069e15043be87b50e660e5c19647439006015c019800f00a200dc1f383a507c220e412580930fd60d3c7018e09049e32b239ac7910b0222d42f6856f0072152c4538529006a00dc3a188270ce607242ad87890f621cd43c588130cc20c7c16582d105220d2414188390edb1a54109876c8f1700cc01b819f050a1fac13782450496083410b834910721a543b6c39106591d0e01c854b114e00cc01b867b06321d0c17e828f1026067c3f5826f1ecd1d0e01a8033006e0f9c1f0824b05961fac0cf8812846b2eb411a80390a96229c3c8856f1006215c2948581116a0cac7b8853b102638543f58659006600dc7b088390d2a084c143834b065a1ccc3da877d0a8217244348743048a092c2de813908dd1d0e01c8791006600dc30c846b08e216f409c8248846b00e42a588a70a521e442b78581116a0cac40188571ee208d429dc857100617b43308f6d104e19cc0e4855b0f121e2c3d887ab0e6a1c443b642358656200c42b8f710f22160445a85ed0ade00e42a588a70a52204c11a88270ce607242ad8f3f1de508d601c854b114e204c0cf87eb0cb20cac40188571ee21e445d6856f0a5200cc01b8f6110721a54109828706960cb439987b50efa08d4122824b0b7a04e423788690b9214fc205887a846b0cac40188571ee220e434a821310260d2c143832d0e721e743cb87330f6a1d0c01c854b114e067c3f586590f22160445a85ed00b2014400981d9175a05ec2b7852900660964307861907b60c1c7ba8f5f0a7608d27b0c033006e3d827b7c035006e3dba6dac2b10f031e043ce871c86fb08441a6837c975b1e442c0803500a2004c01b8059100607645d68db516be204c7b7c31f06d20b2a5afc7910b0222d42f6856f0072152c4538529006a00dc32c8b5f104e19cc0e4828516f6381c675855b0f121ec43d08e298c6a12cc43d4b5f8072152c45386590f2215bc29483191c523dbc1fb83f50fd60d241bd83a7074a172c10788cd10721504348828716be1e12714c6590a52096413787eb0b96083c2a0877f0f561c2c1158349069e0fc41d288389c2b196429485cb04b6083c1a88541045636ee3bf87ab0e1536d65d687911c52215c01b80391b6a0f5c3458e14975b1e442c088b5100617b42b780390a96229c2948035006e36ec7bb88130cc20c7c7b682cb05a2209c1a4836706aa0a0c33981c90fd620e42ad820f0d2a0e445d64f778072152c453819f0fd63dce1378f6e975b2eb41964f6f806e00cc7b3c36d04951db67b38f6f0fd6096c3b64f679006015c019803700b2096413b8253041a084c124835d10713bce142830905c9315e2d98620846b168421a846b0b7e21a411a845508a2315a717c213050e3bcc1964dbb9c5236ea715c7130e7138a601c854b114e21ec2058869007200cc7b44dbb8656200c42b8f7100b201443c885810026076445a80390a96229c7ba8e291ee6200c02b805904ee36ec7b68f670cb2204a6ddc8570072209c71581c9102636ec1e883731c5d3d9e2b7868b1ebf3db433d881310ae14a401980391ebe0a0c14b88390d2a084c1a5832d1ece1cca7afc01100a203d41804ebd9d7a18d2714cf7510ae016402887910b02004c0ec8803116a00e42a588a70c3238a40e488271eda204c32c8f5e9c5336ec1ec8e289ebf00e440188570a96229c0cf8f5f0fd53dd634387909ebf0cac7b887910ade00e42a588a70a5200cc01b86191ebd3db601a80371ed93dce2fa86209edb0a3c7b64e2b8546215c01c8059104e0c940e483091c553d9e3da877d0a7e17247b388689ee30e347ab867711993dbe01a8033006e0914125820d042e0d2441c869506fa0cb44138283050e204c7b6c31705a13d7e122824b041a085c1a488390d2a0a1c19687330f6a1df429f85c91ebd3dae0f18ba297c72f8c0274f69893a3d9e27c84709ecb0d8c41c4f6386320e9417e4f61842e0d8c1244f5f893a21a27aec4970c353d5e1bd838d119a3d4e2f986b296bf3d0419648b78be215a2416cebb0e851e462fa882e8edb083c129468f863219ec346454b8a5e197c2c3854a86571a6441688b70ade16045af88cd116a) (ReplayFast.packedGroup 6 0x17744d78437099a13547c9c4e702121a8c1b2899e9f230a1c19a4f8f86e21a8a7c6c53f1e9712dc3b2878289e31774278869e8ab315647a589d51f0f141c4df4f4b89fe3b3432289bf0a063d2a756c4471d593d2e4e284471f0d1e4e2ee86a08ab315644e789270bda14ac4e9865d1dda275434883a30f521eec3db8b451e22125474b89af0b5217042ef88e7041e1e4c21b89c50a1213b44da84dd0c8a3d2a7c5c5dd09fa1a7a7c4c43709993e1e27784dc861f07c41874f7f8cba1a327bdc2070b193d9e2eb86631ecb13ec34f426d84da09a402e4f63896e1d843b84267809e1c5c1334f4b8cba3a5c34685c10bae17742b789c9135e3cbe32b8f29881614fa789c21306693c0628389d51dfb19dc7664ef78a1a3b32776c5fb1ef5120e2d884828ab3274c03785589dd70fec213406f8cba19dc0374ecd8bf61ac2037cecd0b4601ba766c69f0bf63a6e28886b08ab33a6c49389d5139e274c32e83a3137e141c3d487b71e221eec34885ed0a563a5c2d485c10bba177c4d788e7041e1e3c21b89c50ab215bc34686450a123ab627684dc8ab30e8c28387a90f761e3433885ed0ab2106c284848081db03ac07686bd0d813a6e49389d5074626fc28389cf0f521edc78889d30b4626fc283865d1d2f1a7c27b84ed135e26d44e28795886e1e525fdc65917f52f263488bc884331a6c10c4d2d8d223baa036c04300d933ae2978f6497af00545eb476b8a561daa672cd2d1e952ec634d8e968f871a6c79447b58bde3bda3d8c5ef1dd91ebe34e8e9a8f5b1a5475647ab8d223dfa2adc52b0ab51ea63488f66846b1a6411a47438d2a1d0a3d3c5d519d51e962ea8bb08f3f08144a7479d852e3d8a028c69100a11e6e2f48efc8f33178478947958d263c023c3c11d19c91dee05a8ecc86631a54198453f8a5214fa070c02d01c115662958558834700bc0d141a1805e0682207c031081d1036018840c80f700ac03d4077805601da03cc02b00f101f6015807c81e300f407841cd807e07320e5c03f0395073e01f81ce81c700b407144238082108a210c04108411d7e3d8875e8da31ed436846cb8f6a1b2a3a3c7b50f0d1bf63cc86fc8daf1e6436b47158f321c5235fc7a90d7d1d163d487468e0b1ea438247298e8a1ca2390c7450e411c3e3a2870e8dd71d1437547658ef61d923a9c77b0ea51ba63bd86e88f1f1e74797477f8f3a1e6a0c8c7ab03211c6e3d5871a8ec31eac3b047498f561dfa3a0c7410e911d6e3a0875a8ef31d043e1474d8e821d3239fc7790f1d1c5e3bc87168e0f1de438347018f5e1cfa35ec7ad0d791bde3d687008c6b1e9c31a46f58f4a18d2368c79f0c6916863ca85a083231bdc0c846cb8dea0642027c6d1009d1b26365804e8d831b24027400d8d82003235fc6bf00193e1620585c90cae118c0398249033a151239ec73d0e8a1efc3564f098bca14ac7844f838a0a0e6c084832f0c661a44198859f0c5e1664356876f8f6e1ec43b784d4865b1a5419643358d2a0cd2197c695065d0cce34a83328d5b1a4435644d18d26134226ac69309a9133634984cc899f1a4c26744d38d26134a2a0c5290a81150e29485428a8b14a42a24bed8baa2fb25d6c699175922de29888b69de7125c7794e158ba63852793c5e11e4d2d7e2e98b5e86571a5c1954f2d8d323cb22afc1f90abd3e060fb81d69e3314bc78c4ee9806a3ba207cc04501f13ac634b8eb09dc31a747704edd83ee3b720ecc04703b1076e02381da83bf011c0ef44278092109a35ac6990d691ace34c86b28d631a6435846b78d321ada74ac6991d29077602381dc837700dc0dd44e18d36138226fc69b09bd0d1e34e834689cb1a6c27244dd8d361372271c69b09c51a8e34b86a2833714d40cd456d8a6215b207ac04501e903de02280f68127010c049408b8066022a073c03501cd03ce02280f28a9b14bc2a645518a5e15422b5c5310ad515a629885688acf14c42b341b9806e06e20e0c037038106f601b81bc837f00dc0df44138072104a20bc039082d105601c8414883300e420c433f8d3a0cfa1a0c69d06810d0e34e8342868b1a741a2454f8a5e153a2a9c52f0aa51a9e34b86a68d4b1a5c35246a18d2e1a8234fc6970d3d361601b8d848a97173c2a54f398d363ce278bc0471e2d3dfe1d185071ecd01be34c806e9efb0d641da46bd8d7a00327bdc6990cee01be28686b080db024c036806f0b7d3de67bc8f7b127e097447d4f7b84be098446b4f79948e256412d891c9eef109c29984010ca938e62db85b500e23c126e1ce391b9e0f546e14e3987ae0f6471c4f7582960514034808a8ab717ac2ad4f738cbe14bc2a6868d04023cfa7b8c5cb033e08aa7b6c6930d222ab27b3c5ed0cd61ab27b2c5350b6e06f41224f618a5214ac5574bed84e22fb27afc3d507b2375a7abc66b0cda2a62749ce931c4e14e47444db79bde14e46db4bd7804211245eb4f53842e0d8c08e82469e7f0c943464ef38bea10f42434eb986360172751c67b0b160c6c3464d8580aa00640de4d2d808a011c1824ca1994234b40b08d849c5336246988161194938562fa8e09892e18825f6c5f517d9381e3d9877c9c0b14ac2f686730392156a675c26f04951cce081830e8d8f1b1c3994bfb8a521df438c8541056215bc183868c8a7714c429d4bb184de085c1224bad8cee3d4a5bdc71d0e1b))) (q (ReplayFast.packedGroup 6 0x41d61048324a0e70ddc838c6630d4d41be08a8111005106de33381b6a0db176c759506b87f61052834c1fb03b5419e0c981b8a0cb0a7410d833e903b15b440e8566a0c7154c1018eb29c4717841244c5998b2388c1128e40a0c302d405e846aa0bf02b40c546118c2e18442df4f0d8ca63c325d8c5bd043608745d8505d895213520e0c2010381416e01181bca09b14ec165905903f2413282cc5f10b02186a7e9c5d106c30d847e950578cf60bfa312cf4f0c4718942d186229ebb174c7ae44d78ca6135c26d8e99068d415614286750da13c36272844d1e192f763668bdc9fb319ec7ec50538bb6091a7ecc69d1fb141462238480a09f07fc13b504d817a09da806c26104553a2e80682851d15412e5a28772a0931d4c3c150478a161ac2822c2030381410e34c867f20830a3c32a503f84220cb279ac4951e6940f61d08eaaa0770a5407282ce8a7f15c429f50398cf60c5c76f41b78bb606da81bd03301e940d62c5801300b940ce06880d304a31a1c3418654839709440e5503185560682817c0f3205b034c06886549f473e8c2c6447188e216a4234502b853a086c1a246e381c20c2c39886e0881b10a41fc80e30dc61032814c757091d36e620a84130bb236e280ad0150d91409e2d585bd08d935be1e881808e2f0b0c07344898cce154a241c48309110996020803d1add013e027871704c940962d185b108d91b8e3a086e2a04710b4366500b851e402a810c5a90b7a090a181c6650d4d0bee181864705f5400e0559002a03f035432a501d832e06f2003c0e1000e01da176c2f705da195280dc3d50621406637d86d500ed405e06280e2a02b1b7407150138ca2190c180501183fe06f27facf1d1fe9403e10081baa01b0a1418482b0a01719ec17e500992e223ec1a789e2a00f25941a688e0a00b0d441a588eea007019c0454cf789f23a0a612ccf719de089461247598952129453d473f8e7e1d62800c2f101ed3ffe027873f0af53ff606c80289ff706340d04ff9847206ea7fbc0af04ed3fd62fc85be9fe70e8c7f8c5ef0d593fbe0b08c9e9fdb16ac1a24fe5870e3f927f5c297074a0d027e2c5c91f890cbe143834b065d3fa620084b09fcf10dc2314fe581de19d47f1c309050a0b9a7f0c317134d3f7e10b8363067d3f7607782e69fb7084c74e4fd9852e19521b7c5df06de1a82696c5ef1a593f5e14b83a5067d15060cf86590a813f561d2831906b20fc24d3c28f1db50d5e1ab89a69fa71994350436b8cca0dac3504fd1872e084c3d64fcf851e0c5c1664fcd813e01f22fdc67f074e17ec3594fcb82120cca7e4c19f05613f1e25384ce9f8b102c2a24fc387663d8a7e0c35f1dc13d8e1af8f629f7f07fc13f4339867219527decf1d0b7d3eee39486348b1f163c75f4faf8cce3eba7d8c75f0f6d3eae3338eb2903f197c40f4fa78cee1ad27d2c06700513e8e33c856c9f3f17ac7c387b91d7d254e2f789529f2b029c0c04a978ce619d454b41b7836e15327c3c52b0ce61e8a7b1c29106813cbe10e83429d5f19847574f1f8b7a091a787c0ef0cea3cc274bc39d072624da745c7210c69274e2cf84d4939f0a4416749c586c63e7a4dfc5db0aa526d62ef83770d4d26be1a682110661269e10b833e8c4f0a4432a435b842e3b8203ace8b00ea0d6c74b89d51f0e274c7c589af00ea0d6c74b89d50c4e271427686a30d3e175c4e48419136a102c7618365134e0ebc1c78e7c8c4f17e44da86791f1626bc25387950ee61dc45a28769139e3e9c2b3841b1ec626fc31384c4903f19e440f4f0186aa3b824e7c57f139e17244e44ead87fe104a74bc67d0bee1ac21adc35b1d1719744e94e838bc202242364df18cb61e8a2c7cf1f098d0d6e03a85f913a6143428489d5138a26fc4da867909fe3e8c36287bd0ee21da43b98b450cda12a47c589af06b6269c1c786ad0b1e273c2b3841b0989273e2b7857f1e5e27221adc4ff1f461ddc7a0835b0a221a8a40fc57f0ad7159c2b585a31e32207a473c1171e1d208e0cb81b890431104275811709c5207e0eb81930a9920760fe81d68aeb033c07a45598bae198c34f44f180da121220fc40b1ec5062e035809280eb01d474b8f0080eb3a5c2ac89cf10462074410881f137e3ef44ea89d30d2e19747ca89c5088e3ab427684f10f8626d43298645095a12bc270869f135e3ddc20980f30b46175c2ef8481091627247db88e7093601ac2058371023e022c0148e8b1ada3a0c4d38df118c6062c2ba8573083e05fc03a80ec9f2b274c32e85eb0ce23e944d3838f1f293e96411881f1f763eac7d889b50f6e3e944d74fbd9d2e3bf27ddc1891d813ede104858c9f3f085c1a24f9386be0d1274bc4ff139e26fc3388fb7134e14344ea85eb071e274c356865d0f6e3c4474b85dd135e14244e284a91f3e10dc7c984cc9f7308141924707809e1c1c0e54fb79d86274a39ec39b0e7a3e0a7dac19f17f53ece2d18eb29e033c044df4f298b923ca27b1c4e91ec61e527d8c49509ee14927d7c1b705993eb63db8fa59e221e521adc34906b63e927d5c7ab124d3ea61ac833e9f4f101420589c90bae3aca7d2cf83133d3e8e7cf8109133e0d947d0c4fb0d453e7e25484d500a210dc27389af0bba1a7a7cec4dd0b521a7a7cdc3710d493e6624a843d09013e5e33b86b09d630dc47584f9589521ab43db8f111d2e) (q (ReplayFast.packedGroup 6 0x19c43d1462d894e17a410986950b8a3bd4700862d0c6245aa8bbc0c901cd45ae34a87710eee1e8c7a0859d06693bd6274916a9c0313a421b8ef499533804654816f1a6945d62d485bd049145368a68118a2e700dc0198240a2e3021c04180929e93129c08484e9086e3d2474e4489882612228b7c495170d399e012811898a7399c22d8c52a2d313a48b4516d816a022a77acef522d544566e58d7d02ca3492880c20504ed3c360d582489c8f3274694816f1bbd37f6067910099873294698816f1bf90d7688a815902aa330a1adc35d06b52ec65d88f0d0689132e72384cb1b1d45a632b840b22d245ae253916a9f0b2d143a88f84a2d710dc2695169a09615128b3c5dd1e6945962bf91638cf215a26eec14b016a3dd2660ccc11bba05546ad4bbf835e00a25abc7130b8e17a4107878f20e22d5c0ae8bbea2c30ecc1a0515f8cbe15fc40f915b8a9a15441fd85d9082545568ad9155123d45762b88abc89e316cc2db85bd09e1456e130825b12b5456605e8280a2af100c258515584be23628a9c387071624a28a8c5c7045d453e238846d00723c2a8a6c0210961452e5d88f0d068d418e2a9906303713ece7d98566a2931754310472784260a240e482e504a61c4c393514789de12be256906f09be13842579145889a00a28a1c1d5033512b6256844b09b917de01384010bed450614889c4a27f127c02e513da27a194c26e513d89c2137431e84ad059a06ac837513b8bea142424351398baa44de10b8242a2670d2c2e191330d8e40fa89ac35104b6083c7b846b38cee1aca899c19f0422403276cc2170baa3b6267bc495087a33da808c4ef11cd388e2f08e232022091a3e1c6a50b521f0a891c5711c0940fe143834f207d03b601e80eca1b70a5c8914ff58202436a7cfc5311fe92f262958bc88dc7040c3714f778d223e7a39ec0491eed1bae28386ea8cfb141439e441f8cae107a2fbc5f70cf9444e2e8913096c701145b150cf8206433a86bc09d21ad42ee0f190baa113175484450318202038a296c1ed2061064629681908d9714b436544418bb21102181c37506050b1e10082c69ff7078c7fd4ceb8b4a33aa85ec5a52179402e18b900a9ff307fc7fc455b8cd6156a839c67b0f391dee102877a846b19fc11a432b8b4e0caa7c0c1931f013b7601b8edc8cfb19f440e4295852a444a7a4c73b0d8a134a220c4fd20e50866044852f0882086423785bf022204542088f48a2630ddc3524f2d8cee3cb2897cf45066544b636186aca257161c32f868ea2531a042b651278236048c05f5125840a017287cc41321f21052891c9c504ed3eae0dc8fab0375068e0f48539031a068a890c65f0a99447e2d48486a23b175430f511b815e062a88cc5a30b66090a88bc2071e8544566ae815d18f13c6678c81d8a2270a4c0144b87887a11b2174c28905d22e1c19646278d3a189a181c4fd060544464e28ed5221f044c0878f04a21b174c779910b815e01b2884c65d1f1541c62f48254a07b175c83846eb8dd640f2757c29106aa3aba375c6eb0f7e3afa883c297074a0d5a234c46908da1764835453f8b8614fa882d0cb0aea138a881c3131dbd10861fc8420a2030bc407950ff89063bac879843d0bf2121a1fec41321e60ff42404db987f636e287ed0df084d407e06b901ea1f7018404b8078a1f317642a650f78d0a1a2477150f58db21d6c24750f180c643c2814c2ab0621092e3669028848309042d5824aa0db06e483681bca1e70fec20950f18146116c03c50ef80c601e2876c1fb064943ae2c385cf0c3940b681680f48843130c21042f3818e03d2175c2f305d61952874c2031da1408e02090228023004400b805c8543065c15042c5801e005402e42b7858a0adc32a50e78856123a003c6d3000d439622f8078a1c70ff420b42c7856e06f215cc0e705720b1c32a50e18936017286fc5f90ad143760809016a1b700b40c086ed0dde1b74366800301c5419e0fb9066a1b30be47725015805a405286bc06108b601ea848c5d52121435601980b300b9434e1a5837f0e852d9e5b38aaca1a3173c3c8447b88f611fc2df440d818a12d420650cf818a0aac07050cd804e1052865c0d301e9432610482010a99431e2ef863b218b0ddc35050c380d63c1285ec5b72179430618b909a961f0114023901296172c2c5c08bc7055a2c3a85fc099160142f612490af048d42ae8548c01085e30327b5d0ab1ed62e3a85dc2ad1ff542e605590b780ce024a85ac03700660922859c09f2163018c03b50af8a5e14d480850ad8152026c5804b13855a25ea585d0ad16260a9c58550ad85520aac5c150ab83de07a45bc50a9886610c45fb50a7813e029c56d40078dba001a852c2c32135013e304804ea147428c5e281e51745428e0f981e91721428630c8fb6a13f1ce4199509d92d625bc2058968a13714bc29a907ca1333aec38c50978a722da284ac041007a2cba849c52f0a6a080c0de4f8d8b92102c7c6509184e21882847c52f0a661052675c05700b602dc05e8ceaa11b14bc2988fb71ef641e2845c5310a66109a027c24f009d422613582090c39421e5c78b1d05562f4a842c52f0a622a0454485711509420e297853100aa1632840cc0d0c162f1283fc1d9060141f610081bca0f72d745a982ab161141e683c8b5d07aa2d6283cc3d707b22e9283bc1f903b1) (ReplayFast.packedGroup 6 0x140425485970f5a0cd43db85990d5948ce33685070d5948c675d876c9e6719ac35642e58ce60b926f8c4a71be10cc610983309c573ccc0c04d5787221db40e48e2b04a5353610181ba997b32f46ed81551aad32de65b81551a992e160cf8b84a45f01a4014522d8bde0e34356522b8cc200dc01a82d0a40310f490052298952042426a522781d23cc2868c4f9092a4342912c467027e11aa911c5bd08cd4886057877494e314142838a70a30f106c8bec5f5090145c611880a1045513961cc84e4a277284445f88c3230e2aa27b4c1071f853c1e78386ac86170da41854ef3888e44ea185c187141e3bcc1f9400d8616003228ac4f91e6913961098d2c86171cc41854331872e0cc2271c4e50a2a138a779c313076908862cf82208b3719d42cd4497892e10f42fa8ef3090245c48358f68a25b19b469644bd894e102c27484bca093102c8248fc49d7b1a441448ebd1de143460c38524a08f129c8be481d884a2072785c6150b7d283e1b48f0a941b07244e64a0b86d2280e0c383f093f713bc754472f8d9e1cbc18540518a0244b402843ed86d2061c1f648ed91da28324fbc58721a127be18c83b493cf17cc33b904693c3161c31148ed9d8613ec4f088ed2426282a476c4fb0ab2280c4fb89ef0d72170c5078637221219744fd89e70d3e1a4c3ca843709d2102c90c85df0ee623b43a885ff0443088423152198f2a412c7e249f7a432283c28389f6a43318dc90c89faa43f109c2404f518baa3d4290ec01d01e9486e0358118a433140c4fb52178cba3d9290ac56f0a81484e2e892118cba1a7a907c1651aa148262779208a41b125c2334e99839229123d7c7af09ea3a62905c3b3068d482608b91809467140c519520797c642ca704c5d31c1147f621b878ea2f723f40cf8972a11309ac844440f8862103a8b5c5d922f544ee24c913a9f8b195c7e24f698ba63da2794c6571e51450e14c91428a83172c2a042c7832e0b1a3d7c4f506ca045c1a2863f23fa1eba6dac5cb0a82067c6da42e585120b943b646378a1613b4903869f22d618dc2d89046a40f142c2d185a9208e191426e52059f0e16827cec6370c8a3e72898c5df2261480e24e843f88da11c421f8414a403125c24051ff869e248235ac3ab0d6919960ff83f68afb0dd43324553894e129454844f38bae154a10cd1730d3613cc10c454f8afa153a8fec5a90d4d3e6e27d8f9a8edb0a243b6432d84260cb28fdc3fb082d1eb67528f110f5947e62fa84849f7b17d47de51f7888e142427251f58d2a08442e3878e8f5b13542cf87ac9f5b3eb435651f381de242a224d00322da112424351f18932479a332c6651f4147be28487c389da1f0a8f6c507151d165e7a087bf0e761b1425485010d5a165c26a51e789de479a8f5c5d107513d762fa8f5ca3d313bc0c3849923cf142429251e58bde1baa829c5a90b621872785c18707ed08ee119823b0b7d0fbe1da83ee8deb0c1c1fb44438a52102c37a40838106110c23644118bb23c2c20880288ccf085c82944118822119a244c667091145ae8b5869e9d9b17d476651e3802e039a8e0c5d50c39166e281859a8433470410c4e018b9a38022b5ceb321e615aa8b5c63d09b94226100911921110b960e487370e4a0b921a0c29f0681166e1c982890d2a129c084916b09aa167c2cd8ebd0f5945ae1c98289021245aa8f0c3970e85477e76e8300a3bb170c12e854123b736ec7b845678d02159a8ecc19f0a821e041595099850e08440cf833321320aca8ebc39b207d16561cd91d7207e165475e51d78736141c8cd87b70d5947562828fad1fe546ce1b291b2a3a7177c35251d18ee213328e7c6650d45473675d877ca3970a3c18982fc96af09745ab51c98cca0dd435151c7825a0fda8e2c26f07e5112e2d982468537194c14d844b09c94516256914509b9113608a844d09c9470e2ea8246a38316cc79251bf822e3fae1ac8fea9f973aec7e551bd83f209ea7edc3971fb546ee08b89c4a22713d4889429b85320a6a8dcc5bd0896113485a80288913154c24451b789ba04b427251b389ea1a8c31e863f236546d63d98708a367045c27a83450b7a138a8d8cebb207d45fe1c0917ea3371a54752919a916f1a0445b510d83ee0762766d10d1c29143e2878ecc8607177418151af8c761a8274cc1171d31466e8cd8be8a35b0e0419651ab9992358c0aa8de49e93042477a4bbf84220d341c08f488aa700e401b855289132efc24451a9815a01b2173c16505cd107e253841ea34f014c01451a5822e0d7c0a351a387663f7a8d0c41508dd159e2fc85669f5f0dcc7d7519f8cc20a3c18b903905e60b428cec4a522f1466e2ce86310659103e29c840ea0c7197c8314f9385223e4a7eec6751fb9466633c8566a32f022413c517d881645f28cac5d92241464e0b08cd28adb011c024856ca32316f4122518f83921e6a8c6c3632021462e0c98300a313064c0ec518786be40428c2c5db0a9d460e0168031097945e62959178a303111c28484e0a2ff042477a8f45065d380e01280271c051c7e3b2871ea2fb12f47f380db00e605021bec69505120df433a8ebc8bff102c32b8529086e13a42e28b450ea21e3c79485ff08c13f3e3308fcea09341247f346f5896e1d9437a4fe789d23f9a8bdc0270822418a14dc29b005131466288459189d44be8978ef4a2f3)))) (q (q (ReplayFast.packedGroup 6 0xd24124863b0d4209cc2978531015e247c938922b17a64554934527193562502937c0350c7616941a486a111a20172921cab524862662936c5b70ca249ba48fc5a50b6e090c5c88b9f16f22e543058223123d2e9e2d685b5174d498e1e88bd49d332a140e489b893573a644d550a18a5e14c4850492b92560e1c4a051cd8a82473481f525d920e0d344fa524b92060d344f6522b92320d3450451a78a5e14d4544509195ae11745fb427399d609ca83bc5ad0b4a0fa430e45538aa6266a139d24b0d1609ca7fecad117b2116c5ef4bd395c62e3c5f0822912412f1e30c8ba6972f2b245ac822516a52c7e29a853300ae469a28ac7f30fe2443a139d0770a2a41e41394aeb963e2bac0aa8b3a8103193c2db86510b4a14d42998245027602040948ffc84e709cc5254515a0ee09cc28a8a4b172e2d741e58b60972f0f445e34515972e0d8c28a8b9704e6498a5cbc27321222c3c32186510c762f4c1bc922b05a20494072813b1c7248845cb508783f23c5a5e9c273248a41dc848925d0b5a16d4298853306be2f4c13b8ff7017a109c2424bd3840e3ba45bb8bd3210e0f5c4b950db80b2015c13b50778a6214d4936907721b544462978a4b1242266c50a834d0aa62e0a86dd26d017209cc8488b0f24ba190c2d685b50b6e19442d282fd24e2436c1d88277216a4442939c921142a0d3452550db8172047c86d83b0a4e316dc3288059040e0ec488783451f2604c4843899aa4df443c1a2526da4da1452139c18704e549b62d283a884e709cc9364b7f83da07c45bf42738a2a190c32885310a6a09cc28a85ad0b4a0f7c31084990a2909ce17e83f504e60762936c65107ee491431d9091059a49b47748b0aa4db18ec8488651059a266a935d11107612f1e1eb8bc6a12349ac28a86430c761a3401b8b0f0b5a14bc29a858b1a9a424402e526b8a2a00dc587863b1d463d52934cb7f0a722eca56ac52f0a6a00dc0ff8ad5037549965bc85391735498e321865104d63c5c5cb525d8ade492e28a882f8b5a169441752458a6214d483b9012a12f425c5a951afa2ba2ada874c5a5235d154e55b819f124114562a983190aa649142a990e9244a495429885ad0b6a14cc28a842701ea15d40c3801d2496024c1b6808b0286144424545158a6614bc20a85a50a291b8e15586e2a4b300bc0f68bdca1d343a42a9863b1dd2489434750e98c7619442a98369059a16b4297868f2482495410190e91f45491e29a8533248d489692c90128aa7497434585529ecb300c5fa845b15b133ae2d2863b1ec9154e912925d0aa614bc2d2863b06360c5c8608ceb1eca2ada675d08f0b6a16949328b8f180233ac10f8261033e2f144bf828120c2102c4bc4ceba11e30042da85a524ce23444668a8b124201742058ceb24c629ba933d0c72212241c2058902a4cb1694298863b0ae23d9455e5225a4ba0c5c92e8553244a431c5255263a0c24202912c973213648942978a410a6223f40cf8fb7171d49862d2863b026a04dc353525f826e119a92ed23f249a14c42d685b50b4a14cc213925d2422144428e8480a4bb14c4299842724ba16b42da8a4b20f21464240525d8a464234525525b8a6214cc21385ad0b6a1444240525983fa3c5a92ac52f0a62494e02d858ca49b14c42978f7b247d491e8378f38a44b14bc2988a410ae22912882c94104ba23f211bc52f0a6a08dc544c1ff0375154e88285530a5e14c492b923e8aa7441454489990aa6284c328863b06be0b32882d253151323142a98a13248e23242d685b50ca21694151910521360c6c8888a490a5e2ad446488c50b6a169448f8351033e2e0c544908f1712102c536913f2449490e0cf891ea20b154c5099247149214bc55a86510b4a14c491f856f1ef642344ad8451123e3d4c4e24553a48e29242978ab50a622aec32185b50ca21a5492692550cb20a1c91f924105fa0c041bd908d2486147c1978a89153a44142a99179a2f21cda92ad24d247e266492a924d248e2924328863b24b20b44098908ca4b314c42979256a4ab493429785310ca218ec166925524af080c2c652558c764934321868ca4a70c5c4cc5251850e1964108819f1ee22dec158520796d22b5c5a3809f0202481a926d247149214bc55a83171332493448f90d312b5493e1a6891f249b431c55f524b8a6214bc7bd83f6a48f14c432185ad0b6a19442978533248a0c6492083010b1a016c9238427090a492628b848aa48f487404952458c761a3a861c0cf2185490e0838109155613bc79c52418a5e14c40fe858ca47f190c31d868c96cb2f2c5d783d316c9388615482ab1c41477610791dca23f16ac2d9861c9c8b02e48804ddb8b46447a6e4cddb1b920f14722523d8b16017279bc5f50092010c21e8f3688e717d42d484730c3548ee2c09198a1d300dc8744f3d841e3cf291cc49508e13c4e27791809de345942ed857f1f024482423c39b1fe63a9c789443988721352422c845108e01726edc3d9079e0f0c6ed4465818e03ca1fdc43d08ca0fec242422b8f6e3a943dc871b0f761c345a285cb04220a1c1a7903f0cb2067c2a08ef104560ac48b882b30706151421881f30e65434e86986c722693e9e2868fa69def19fc77b4d578bda355a2cbc66d0b2d48de102827a8a17111c28584dd0c8a3bda797c09303163cba91ac14f1995166627c846e866b) (q (ReplayFast.packedGroup 6 0x254049482b885a20268458bf4846f194431d8237059e42ba388caff216e2b5a35bc13517b1154e2da85a524be400a28ac10101c10fbe1bd83ee896708a47fd446b97fa0fbe35b86ab00fd0e7604c80a515ed0e4e18c852684e70fbc0a6814f15d101fe03f846b04e60e4c1ce893a84e709cc03f837b0b6e19447d4427380fe09cc495846b073a01fe03f846b84e633ac4eb407f99d601fa0edc5310a6a07e40ed43ef96420584577436b806a14d4299806b019200a21abc5310a6a07f40ed427583fa1a320efca1523fe266a0decb251672155c597407f92ba09cc298853503be0d5c13a83ad173249c40e481bd00fe2f541a68abd218e246a03fc5310a6a09cc0ef835704ea0eb45cc81c900fe2f2c9388309132a0dd455e42758b6e19441b583ef068a08dc2358275039214c42978ab10ca216dc1a2807f06be27144ca891b0612067c5c0427588d619442db83ef068a0dac12c85310a6a09cc0ef807f0c8618ec5c9830906be27144718995041e17b412987111dfe09d4702446b86ae09cc2db865107de0dac1a282370a6214d40ef852f148226ac5bc835f138a45ea1f7c3570a6214d413981df07de0ecc5cc43ef84e614c425981c91172443a1b5c35700fe09cc298836b24e20fbc1d98b65175e417c1278afc87df09cc2db865124150dae1ab85310a6a09cc0ef8b9107de216c42e836a87df14c429a827303be01fc1ea8b9286d714c429a827303be0d5c5c885ad0a5e169429983ef00520dac47e877b0c3a18846a6858b16f2089456680b705890dae1ab836a87df0d5c13985310a5e14d40ef8b9100fe190c2d685a50c761a341b588fd0ef63534310858b16f2089456680b700210dae139865123450d5e298853504e6077c03f85b70ca20dac1ab83ef06b22e541fb8345172216947a9811d0a2a089c56643ef86d607241ac8531117209cc259926c86af0dac139853107de12cc0e488b906ae0f7c93643ef8a6214d413981df0b6e19445cc83df07ce0d1488d8af516aa09cc07c815516490dae1b585310a6a09cc0ef81bd173209cc1da43578a6214bc55885b70ca214d47808357132a246c0df8b8486d711ac144853107de0d2419687390f1a381455e85a5218e0dac40443ef80fe0c9c13983ef0c761694350864300fe1a3423585310a6a09cc0ef86510a5e3dec13791a7059a20240e4855316f1202629785311562246c8e6899488d701fc321863b04eb15bc34641bd91da072449d407f80fe09cc293868b0b6e14bc2d2863b037a1a8413a8ba308d60f8c5f98809215e275c5c782e10aa62ce485a804504d911ae03f831f0d1609d45e281bd17c209cc2938ba30b4a16dc298909b171e090c111891b11d6072446c4275837a01fc13985270d1616b42db852f0b4a14c423582751056187455d89d5063e072484d8b790486490a415c27508d606f403f830704e616dc328853104b20f8c19f882b1576275450987278ce617b41c88726905706f403f863b0b4a1a8400988d11e9d202618f807e84eb11ac415895b0c7616940de86a100fe09d400988091d8120ae23585a50d1616b430e895a88d718ec2d281bd0d4211aa0dec07f04e6149c345852f0a6214d483b83e9211e22ec4158323063e06f4417860724d22e445068ab0905f09cc2978531105d22ee84782730a4e01fc1ee83e90d1614bc31d8ba3178a2fcc600824d12a2252420589451f162572417cabb156a27540e49264905714bc298895712b615c44a8407fa11e01fa3bdd155220a292229ecb6b16aa155c5bb45278a6214d4834407f80fe1a2c41744b3905622ec0e4880880ff14d4297807f040206ec863909b05860afc34584b318022f8458e8a8b096a304c28f8b7707a2292a259c5350a5e01fc10081bb218e11ac03f803721360afc29a852f040206ec86384b3210a16d42db85a511922ad42058a6d1e4a418402e44b397b211ac4648a49249e49b4509446b8a5e14c48d74361840a456203fc91f040a0d8403f852f156a23244628531157609cc29a81db0c8616d432886490b4a18ec932855700ba02f405a90610e7a3d9453643618c86194431d891f0c9214c439e82730a6a08140ed852f00fe18141b08b9f1716300c5fb85570a722ac21b0c52f0b4a14c431d80bd0a3a22b434f915c80ff1a2c139863b123e08143218f3f00fe29145c78be10ef60b0458e8361017a0dcc140436195c6300413985b50a4e14bc2d2846b181a116c4d98a6f14c6294452c836124ce14f4259837d13d9291634585b50a5e16942988a41148a29242b88c0117c21dec5e98a2d08d6102c511491f8d1614bc298891f14822914524857121022f4e2d2863b0a3a1a7c525491f8d162f4c1ec852f123e2ad458f8abf0b4a18ec6e4c6a102721a7a5e9c52f0b4a18ec5e29269156a181455b8bb70a3a1a7a58fd09716ed247e1ec860b0c0e30342918b7680ff1a2c13986430b6e19442d2863b06921a8403f82d31e7e015402c8205048649b448f407f8b4a0d242db807f040a090c02a80350c761a849368321123f0d24888407f806a18ec2d283490d421a2c13985b50b6e14c429a853303b60c94937805301ca2c7c03f824924da247c05e80b1017638e41d6812720de11bc525863b0b4a0d24350924b24ba37242748aac923f0d2401a805324da16942db8b1f00fe092448f8e3904f2449a48fc5a50b6e) (ReplayFast.packedGroup 6 0x18c0508076839b03c45a38007179e072c08180db005a14bc29a82ab05522e245ec8237212606fc773823f1766300410f8b9b15ae028401f90b10daa20ac36640f1800e2f3c0788b69039a0aa408f8bd8839b03c45b4800701b616d432885a50a6a14cc31d81cd15ae09dc5c482d104c62f6485e82290f9a1f2c090906f17f211bc46f88dd09d2236a13bc0f116d2073400380db0b6e14bc2d28535046e09dc0df811f048d09de003865101b618ec167826381e20d820e6c0f1023a2da2078c0f1013e026456b8aff0066010c23c90c317fa056459640f1800e2f3c1eb80f0839714bc29881e103ea07c46008bb30c321632078c007179e040c0c08007179e040c06d86ef0de21cb438a806b171208dc5d981f101e20a8c18840f1800e2f3c06d8237176607c4081802d0a5e14d484981bf1dce300410f8b9b2046098c5fa824f08ee2bfa035c6ef0e5a040c0f69028800f00b41dc81cb000e2ecc0e68b690202029403583b706320e4c07c8b9b05e207945ee407d8a2e1372035c007039a2da45d983d919d616b42d2868b180218743038a4680c3190c2d6851b07de2ff2003c1cb01e21b742978535000e2b5c01980691ff204a45c48bd9055a04745b4810101c203040618f05008a2cb2003c3e501e21b4c0038aff00c201dc10f807d017a08148d38b89045209dc5ec400787ca0ca403e81cb01e21b74021855300d62e242918b690202001c070821f045203045ec8f0507d2436a1f2c32901e21b7402580e10182030c07a8b2c8653072c151909b17120ab45ec8329013e0d8608f8b68865301f405e81cb01e21b4c194807700c2062c57f43298546426c5c482ad17b20fa403e8205043e42841b085fd033e30040f781cb077200b42d2811f16d204047ff88bb19d6004a0e5c1cb16d20736291807c83972d1c0e68ad700fa03c4369810121660f9410f81cb17b22ecc10280bd04ef0fa413b41cd968e0ca40e643b9807e247c2938b9a86530ca45d983b90d6e0f9606280f10dba038415182ad21362e221dcc07d016e00cc07886f901f62cb47698b63173608045c4813517b2088c85d432980fa00cc06280f10dba081419480e101f62d8c59643298a6a14bc7fc8b89055a1ada0e6cb69168e07340a78afe839b2da45a3807d08f204fe0a98bfc80fb04fc5d9818d173600b401f80f10df207a40f2807d16d204045fb81cd0c16124203ec13f176603c437c818d173607a45fb86d30b6e19442d2863b07ca2f94126818700fa2f6419f83eb077224b4353832902422d1a03ec13502722b5c5fc81cb08ba01f21f5cbe517662f641dc893e87cb0f9409f8bb301e21be40c68b9b03d22fdc36985ad0b4a0fac56b9261026a2f6431083cf0c16291a1f5c073039642c403e8b47212204845fc41cb8a5e14d410f8225201e2e2209fc0f10df206345cd81e90da604fc57f81cb15ae01841f58b6900ee087c8d3842d17110fae09f8aff02b62f944a8814f165a37f45a341cb840a02d40e583e9047a09da0e5c5350a5e3fe45c4818d173603c437c86dd17b20ab485d821f039601a45a380c501c204045b481e387d639120e5c5b50b4a45b4233812b026e2d1c5b480c50a2904fe07886f9031a2e6c0f486dd0086154c5c481cb16d204040f1803300ce3c14060813f17b20ab4070413f8b6a169411e813f08ce400a0f1c02d031a2e6c07886f903d2154c5c481e3039a00fc0e58b690da62b5c2358bd907d21b9410f92071f9a216e8488703825a2fe2372c0af2201154e021820501e21b4c2978535006e426c0dd8ff90546087c56b8007216203ec5a390c31659072e07886f9031a2e6c5c481cb15ae10b62168bd908d708a485d442d95ae03c437c818d173607a4369811f02722d1c5fc909121dd072e09a855303962f620f4cbf70a5e14d4054809d0146029c5d98aff15ae2da409a8ff90aa62f645c481cb843e42ea078c0f1031b07ec78b40f181b600b45cd803f031a072c59680fb03d20bc436480f117ee028c56b86510a5e14d405480a717662da41028ff9026a0fac76540f19736072c59680fb03d200b401f86e505e21b24078895b0a2e2ff2078c0c301f603c41708be512a22ecc052852316d10bc659681cd0d1630042168bf508ea11dc5fe816f15fd073634590aa839703dc0c6cb9b0c8616b442d82f117ca11ac0c681010a322da20c6c2f117ca0b5c381802d0a5e14d40f489b3180220ac49581cb031a2e2401b909b040206ec15f835b17b2073457f809b012e26aa0e6c0450a62430c5a38329141a23b20e5c1cb039a2bfc506c55708fa2fd24d9c9b305e22f9416b8703041243045c4818d03962bfc162809293572b5c7fc8bb283d307a44d549b3808a14bc29889b303c607940f48b891766300456a8fb69367025401f86c9105626ae3458c0090b70b5c5cd803f0dca00b43218651165a0c1407d80c301e225445d981e512b62ff442d851915fe05545b4485b8a322da405286c908f22fdc23e885a92b714c429984c312af109c5fa49518b5a16d432885a5040a0f8c4a88aff008602bc7fb80930316003c5a3816517fa1434935495182aa05bc5b4851917f924ae01f81e90d91247e01f803d17360bd459648bba15210b405e8ed117e922e618386430c761a342d685b50a5e14c47bd8bc7017214bc2d285310c763dec6e4903490b710ac5fa482f80ce))) (q (q (ReplayFast.packedGroup 6 0x187c11fc22501e21f920f4c03b1906099459b8b3508f600ec64181cb015a34cc0578d49007e35040f482ef1aa60f4c058805b04ca16cc0cc81d90ac235ec30f80f10ffa21441d283a71066231c3d8866d111107a60e5805b007e3504132823f033207a42b281d8847f00ec6418265166e2cd423d41e98076320c0e580ad1a6602bc6a48d65078202c40558c3100b600fc6a08265166a16cc2de81991d2a07642b08d7b0c3e03c43fe8851118e0e6488188331daa1f9483382251a75072e01d8c8304ca2cdc59a847f00d903c601d8c8304ca1814072c4771ae5038e0268941070224ea026c39b071e24b2025c2ab1a11001e02f80030c9e194429785350c76001c0258b21026e04bc08e813516662c1c06c8b2b096a003c574809b009a2c9c59c8ff916463b1c29c8b12809b012c04e809b1662019c593404b800e017c04a804b025e01345b6809d216e2bba026c05f000e012c097804d02462cec13985350a5e3fe40018405025e019c58f813b0b4a18ec09e86a70a62421c23b853d155d0136003804b00be04bc09d813d16b2026c577800f01ca01348529093247d01362d28003080a16dc1218f352005012e003805f0096013400181e9023a04a40958b0916e2030c25a80e30db61d2c0788b59013602a45778b6d08ee11e45b5842116e503c602f8b611612001c00184050ca214bc29a863b1ff203c45a982d303962bba0f4c00700be193c32880d9001e07a4327865101b2001c131809d0a4608fa131c00f0a5e14d457282631ff22bdc29190ac84c7000c0078137160612d409a8afb24c2194431d8ec715e20ab44be423f82c22d2a0f4c2731675072e156809d12f62db40338b1e81e3001c04a864f0ca2003c0c580d8801f00cc29a853301e1001e00380a100be000c20285b50b4a14c400785232116147428b8b2116b22dac5b88b7300ce421c261845f0a7a11bc529400f8142025c051805f012a190c2d68b6d16022edc28c8043210e3024358807f0d562f9c1f380930766003c8929012800f001c0e584ff1586017c56480030c8616b42da864f0a3e1ac426e8add00fe12d453841cb80be2b2428c8ade800f2b140e58adb013a2b040038ac703d2059456f41e980be146456441cb80be148c564405f813e02640e590a71582017c562847902b22b7a02fc09f0396017c853806715c602645609087159a11dc56c8557047e010c86181e8847f000c2978531006e226c29c8aca83d3027c0e58ac70396027c04c8ac1214e11e40a98ade839707a441781ca83d320bc0edd08b0b5a16d492440a58cde0a2419a405f814a0e740ed80a7176e017c0ac84791781017e593805f08f22cfc0a98bc080c307340309094809f011402741db814a027c56741cd808200fc5ce41cb814e42fa099c2c92125033e30290808007423c00140c78b5a16d424240678a5e14c430c8f7a80c30bd4293405f808a033c167400380062c540308b4700be046c5b4405f80ce2ff402f815d15fd019e0308b4700be2bfc28c857516d20554596406180be2bfc0308519029e2da2030c05f15fe05a45fe405f80be2cb40218003162a0dac030405f83962fdc0218003162a04cc5fc8035018e3c1402f806715ae424405180790db21d6c87388088397010c0018b1506d62d1c291826280c32d1c030814d16d101860998bf900062c542da864f0b6e19442d2812f023604c40c384e308de2d1c874834500c2424409fca5d021227aa030c6430b5a018428d8be50d620ec2099c003162a049c0998b4716d2144409f40f180863e92027c0c71e09002e2da85a52419001e021836a8007000c0038bcf01b607c40f68bb3046e2e22001c0f117ee001c5e7810300062cb4061804f15ae072c07086df00161bf405481e917662e6c92281da8397001c5e7852f0a6a0a8c15582a917122f6411f81be809f000c59680c3007a03c45fb8007179e040c06d802d0a5e14d4051800b01c20a8c1558b89046e424c0df8bb3180242ac10f860907aa099a005c03d17ee001c5e78103005a14c429986df0d9e10ac4ab400381e22fdc0038bcf020600b402281cb039a1b7c13b800315fe00ec36486d30df2013c5c482ab219e03845a380c1001606841678ad721f608a4848870317b10b3e29a8533006648ba027c0f117ee09dc01681cb000e2f3c081800315fe00ec36486d3039a1b7c02280db0ca214d4299863b006e013c15182cf01c203040628029168e01a456b885b21f5013e00380db046e2ecc01d8bcf020600b429785351dce424c0df8b9b1802087c027400381e22fdc13b81cd0dbe072c0228007179e040c016852f0a6a0bc45d98003171200dc8618b47018a038415182a91dce424c0df8bd91736300410f823f12562b5c36980768007073436f82f1176603c45fb8277039601140038bcf020600b415590cf01c22d1c001800b21861b2401986f915ae08940d042f1800e2f3c06d82371712433c88d8b4684ef025404e80a30e2107360788bf70dfa073405481e91766421c5cd41cd805a03c45fb81cb000e2f3c08186cf008220220e5c42b101103c60038bcf0206036c328863b039603c45a380c5039a0a8c16880e1046e1b845d98731203507360788b47039a098e5b48153029e2ff423c8afe839b001c5e788b9176603c45a380c5000e2f3c08181cd01c21b8439881cb000e2f3c081901a80ef) (ReplayFast.packedGroup 6 0x13c62dd84f0809b0e8c02641e9842207a22ffc34f24a1033e24680ce897b195c25e459d8b9241221c8c5031e1d0b961c882e48aa30d3c2a8459b8b9245a2061c0fb018512ae0578092887312ac21c459989ee459a2b2c661139d158e33086268ac3198481d455d8cc2410a166c6610599039601e80e48887195c22142198bb208622a9c5d3240513c62d584f08aa3196484c454f8b5246e22a3c5c72019149e34985fe81c3004c103894e8187030c07043db88b60f6a182d0cb0609135e009811709ae452a28ac59f0b3a1a4c2538df123a113ce22d8c3289c7053c64044c380a600541bb808a8983168c2d48484897f056c0b68d2e897330ec6fb845b1bdd1246615845d1ad111ee0ad8157190511e624a8f99090642e481244578f2a412c794400b8006101427c800a85a31984168445380062b4c22d8be6881f0804161905b0e2d102607386610e2e1a2c34290f907fe0ae21f9c8bd0bbe1f821edc09f21dd0ba6540819f0cb2172c151821f11060a1c108834f05d215040f491d91b6a0f6c3be8785020607c45168ebb0e1e0ccc8b88231018a405c80a86df0dae43bc227840908320fcc1b88a8a87e738748228e7085d32a0454582e9145a434c4a442e98ade0d3c10882870d2a2a040cf85cb0cba1a3c4dc83f30cd219e453b8a8512921db41c88e990bda1ce439b82e90f1a0e9c260855c87e70a1c5fd923112910f6e32c834f042207a46da83bb23990ee6108834d23590d9e25f862909710b26009913f1d0509fe009805d224a081c3464265802602f488b91250d19096e2e78587224108fe009804500b9068e0798025084d016673f8c5f08b639ea02bc5a30b660922019d2691789004e01980131dda2332025c2131aad00e632c8fc8806b012c72e82ad1a0100ce16984fb00263bb440388c50bd2068c884886f0b9200d432e8057006600e402c869f0d46177c1a487f104f6083c12e8e4b188a2ed422b82650afa205a0d1c1a30026015c02c8eed115900d6009886f08162202009c01309f644c42be81a3006a1ae423f921106ca17443fd889f101e20c486987e2806f172c1324013900600d435c88bf002617543f5825b076e436c2e9886907b60e343548037007221ec2058e0d1c86067c40987970f160eb201ac27f10f60b2413f823f10d210dc44a8857006a47a445f42c984fe00d445f82c9047e21a440185ef10ae1a440198037077217241f987eb0f4e1e9423c834906ce20e4717881287e709fc11f88690772102c2e48035117e0b2440185ef10ae1a4410785a10e923a847b78812877300d413f83da86df17d424c850920a10b26294852b114e0fcc45a423f84fe00d411f88be84ff00d41dc8eb521b647ac4274035806a200c76187f4806b17f402b805904fe215c1b7827b06da17f41b7805700b209ec2298869006a20e488388270cde103c43d91d5112900d602b85fd00b20dbc13d82c9114e114c4348f6f1026196423c80350066061c207814110f62254083862c88a7015c02c827b006600dc01c85e106da45d42cc436f86de21a4019803909f248e21b7c5e70d2200d401980371ede204c0c3887b06de1fac107825d08a6103c0a08895020e38045d4847b16f9114e12e820f1ede204c2e285e70d2200dc01c834906b220e41cc903f0e721c343bf91511ee2229c32f85510afe15bc45a860d0a56114c3c7436f86da45ca13fc27f0afa124213fc5fd00ae016413f836f04f5124624884c306ee45ca261cec30fa1124612e8ec30346015c01b803900b2212c4059109033e211441f840b1c1911fe32e8fa088f700d40198229055a308a23cc39f104e0e64883883888ef1174724446b896a3842025c2a700950dbe32e836e885b17c491d442186b23f5a1f9c5cf07e5103e01a8033030e13bc0a543f3806e00e42a743ef850a0e9a1f3c66f07cd0b2601b803905910fae32e83491f410f9e1088ebc87cb0d641f943db8072229c2a588be878319bc75e43b989f600d4019818706e2052a1d3c52917990e761138e1286d705a40b08d3286c3329c0b28c70865336bc1568dce85e3360c7f78d2a85a7174490b42cf8cba3e3a164c65f137d09de6db8dfe84cf195c2cd42658a523c543848f7084c7195c7c6423f89f22d7a0f4c541069e476a0e5c40b1d41068e33184f283330f6c416832e81e31744276921080f743d487d4009814208940d186ff0df61d0436a840f001201ea072c03f007609946a08c83033207a4618826701ca174c2ec8edd04c634ec6bd80f1047e3522078c0af237903960cc826501ca173c0e580f11ae600fc6a08267033203942e78edd1a7607a4618845b0fae217c11285391a9218546bd40f1807e3504133819901ca173c76e8d3b03d230c413286170c2647ec6a48d7b1ada089429c87dc81cb00ec641826501ca09dc6bd80f1059109de13b826703d230c40cc803b190600fc6a081fd0a8e15246b68d3b08b61f5c1128d49015e09ea164c1e918620994431845b21e635b213bc267007e35041328edd04c634ec6bd80f1114214e40e542678332176c2f0803b190609948fd8d6d01ca099401f8d41033217542ed82631af617840f48c3101e2116c431426383fa15842c641e9807642e464141cba3f635b20ccc03b1906072c05880ab186202bc6a4805b007e350413281e903ae07747c081990ac6158469d82451af6)) (q (ReplayFast.packedGroup 6 0x1d3605a92368e8b04247918ebb13a63a7236cc26111a90b2e33c82ca814b042405244cf8952140c267442380861e3a000c459085e028c24787570eaa1d14369800121c90fe621483f921ae108c3a686d886d7053c1b547d9991235f40aa8d128faf067c7b88dbb1f891f5628087948fa30a1c3688fb48f9f03a4714814d02aa32523e6cded08be30e23e5c3670f7519ae337866b0cda26f23e3c0af00b9121621e85f9090907f602381fd00b91f1632b8eb71de9065e0cb81be8f6716a42d180430092122a3d7c6570cb626421cec39d18b11eae3378fac873b0e74111822918950e761ce8c408f5307d40828e2b06211e0601c87811d411e9e11485390f111e963d2860b0c0e36a23d2cd910c0a36522ddc5bb195a089460d479f8c0e3942174c97f120e0ba44fa47979a42055464b400b80163b323c4c9170f123b0c47c418983121db429186248f270c7c50547899dda246435c891705a624523b3c661062e1a323afc387050a1a4c25480ef17d21c8c7f146a58ae2150213ac10709f61a920ebc1d703f609d23a7c40b1e963f12352c6a30d4a18fc7f644f5830e0512167c4f5059d1d1e28487108e830a1c1d347218bd6179c4a946e3840a080412040c5818a1b8a38fc5dd059a0a4c0eb46378a5e197c32a462b8bb644822eec28f059917361cc8ff08b3307fc166456d8cf215fc32f868c8597197416590590ada09922c1c5eb1e6511e62cc906b08f1156e2e8861a897707dc8c4446383a6160c45b43f39dd612121b3c69323f90c962c3861a8607021c02e41b78b0e06da157c201064900ae157830306ce118c0158eb50f9d00ae884802b005e485c2ef85d10bae0fcc3ea87db0b3a1f6431b86b90fdd0d9e1b384639086118c169887488c71ae4776887e86cf00bc018802d08c6195c2e585450f061d9425d83670946129425384e71d52221a231cf6705a6212444e8eed0d7222aa181c2af060622f42ad87e908c627dc452446390f200bc01886570b96118c2a2455b8f8e125a2a1c4a104e2188a24bc5d517da1db43c8430390aa3bb435c88ca855f3b0c24b82af1d860c0c452866b0bd6222c2e6856f0b1217744128543074620022a1c7c710f21b6c02e81890bd619ac315871f106e150c2ad462b8f8e01740c48879094a17ac3358031005a1b6c400862b0a4a139c1b38fb10f5518ae018802d09fe142435688930f721edc08487610f5a18ac25d471f806200b43c48eff0ebe1ee41b386ad09ce13fc29245dd90f212942f5866b0b1d173643c84a50cbe1a3c412858f8a0e03bc2c745c1816a09ea27ecee301cd0c0e27e83028a87070c83944fd9d8600bc43c8fc50cae118e3c18765006200b425d84a511150c0e1578ec310ce200423184ff1dda232c33584fd117a170c181877d0f661d1c3d491231e120e6441281c320e620da27ec32b0ba612744008eed119600c400183a3087a38547ae85f5221615bc5e4446388c6125e77688ca88c7222c400853700621eac3dd8b4510f2195c24b853f1179110618f8a0e860700bc01885710a850abe4598303112213d415782cf10990abe22087c506062244459874111da13d427e880d06960abc23191d30fbd13f64598303112213d422091ce855f22cc181889109ea110481e88990f8a1d04476802f006200b4143834b055e1c745a28ea10cc61f7c2e19113116111063e28303112222cc3a088ed09ea00bc018802d06920dd41bb880d0fbe0a1c23182af0e3a2d14750844088c722cc1838309103619ec32e92130d1a22c42ac856f113247743fc430391660c0c43984e922122182220c55911310c0e4398303101a170444c86591166118c43084fd0bba11044768287005e00b425391830ece1c8415983490d491706459846310c213f422088ed06062034143802f005a40f41a48873094e196c8c1871f0565118e181880d005600c421b85c108c61d3c3b085cd0f26196c4394793a30621ca331c02f006219642a245cd894e21ca2e0c8b30b8217242e688990fbe198c862430391660dd418144418f2e22cc3c9821706ca00ac018879f10c2022427e844118c24334711479f916621cc1b2802b005e167476288988f2722cc1b2802b00621f7c3cb880d10e6129c32d91830ec62d143a88ea11132198c3c98861086e1734231479791660d94181c8b306062184015802f1d8a22642ce88728dfb0acc5bd82308dbf09bc12d8587036618b43114077814207945f18076809f42ec15686fd0dbe030a009c013009d1e3e0098f5a8f1b004c887478b802649b2040c01301011dfe00992468edb004c91e475b80263b423a5c01311cd189600986248e83004c3d7441180261042398c01317611c5e00991448537004c14d471580264632388c013228d1c0e0098ddc8dff004c89f44af802612ba378c01320211b96009913c852b004c14a46e18026449236dc01321c11b5e00991168d9f004c7cf46b780263dd2136c01304d91aae0098eb88d4f004c4a7469f80261e7a316c0131ea918a60098f4e8c4f004c78e4029802600a202ec01300b918660098ec08c2f17bc02846138236184a23bc61708ee393c22d8e4a88ef117c23b46179892311c22c8c448c2b116c6174613823e061c7f0860d9dda0eca2ddc2270446305a14ec0130c9a0a7c14e82171f79164e0098f42866b19b419a42218b260882028c66d00a1) (ReplayFast.packedGroup 6 0x358a46dc003086210a460348d5945228f42058a1e919b20dc21186208fb3010c024848283ab0754014426b84d609c402e47358fb20f541ec873491973d7c71e83d71b95231e2d485b10c4122de2c38f7290eb0c8402e48639d4e173241bc04310e91fae30287ea8f8f330c4318d7702aa334a3cbc169193d0dae3e388b686c30dac1b0879702b220da3fac60b16b515762268b5102ba2bb2226c14f02a62c12215c55d0fe90a6e226829a853b194414e43058ca60c12204d08f081101ee215807a86bb0d7472348c5871e26721b5c10706d502961ca80a48f8b13a43e242cb8ba20b2a45fc5f5240106ce2c481b29177172482346e586e61b9203dc0a300f506661a58198908710cc42148b99ac636740b28e80916f32c463a81631911218e0ac815d19010e5e0e8830081c7038c0268397071627920cbc84f032d0ce632f85890d190b6e34e833885b30b6c16c8d3e8f3f39543cf8e908f9b1f347468c6908b63a22419c83310c50f1e6eb83c71bbd130629985310b6a16b490f44b9898212e2456cc5108ba117c73147cd8f9a318c22c8c648f9b117422f8e84898322b43e64467887a1304233448586760ed21f9c48507e50a9e6838cff054e33ca315c10119fd0ef622c845d186e313c1de8c5c836706cc3154733805a1cca45ac5c30b8e1e221f9c43d204a0fcc23840b18162062a459c31f07ed20ae8018bd70115201e403882a8ff71fec65448b19c9a182c743481b9ce2116c62d480d90362032415c82b1b85212e4259114915b117422c8c36915732fc0aa8d58857b0af4101901c90b730b40aa8c1e8feb1fd46a246af8d5e216a453ca39083e28fa3aac00317ba1d542148c0287e304a41f8485f89b645322fbc5f70961214642f860510a122961ff84b091430bcc1784197832e43e244fc6051c1d09ce1398aea913b178412347fd863e0b323e7c7cf113a053c3fe489d9926053463f489b83ce38c244cc68d1dc60ae2415c3d107963702351c65d0d45204e05a827e8abb182c2ae47eb902637a469a81631055026604c86070fd51fd63038d748fd31fd430387e8912b2ef43038c12912728ac51084e91471224633082c10d1922264448890909b3284426814f029a31f2400c89510012226305889290031f3c4448800912b182c3ec488b9966181c668488991162222449c6051ca5224672786071d1d222e0a7814d0c1631fa3ecc7d9111322240a7814d18e9222664c81611a4921d6057827e8f9f34bc65181611b0d138e43a87cf09c638a2443c58500b9033e84080cf0c0e2eda441c3c507ae38ea407cecf101d2206698816d1949204e4098da1029a359a43fcde31a5e058c6c3487988ba309a3fdc7fb10f23212034c069011521ee2d285b508cd21e60ac8cd490eb1f3c68f484b909605640a68d9290e7081c3c7486fa2860eaa434cd311bca058c6c4481382a2055c69140c7a116031a124c5a50b6e0922225c5a50b6e091a1fcc5a91e3d0b162d1844a81f7204c07d42a1800614f45778b6d16d60fe4564401180220b1408c4197832e0a8431b48678b524642419c101020a20ca431c101020a33f2004c45f00110aa615488631a0a0aac70f423d828608f40a242a990c60aa41538cf0806b00d471248639c2e33f41568e5690af007c42b483fa0da407441f486182ae0554663485f81fa04146aa40fb81f6335c07f8ce280430084733485b8676195235acb1f172e1e22170c2db05c238b2178c6b505e1215e011811890ab16ac911485181fa04146a7484f8a66380a194c12902460ca2416c82d029a054c6b94831807a20c2426cc9102aa346a41bc15d18dd12fe63f84bf1ac111162438483088a109a053c0a708662f72416cda702b234723aac031014e20da178c2f10eaa321c0b68d1086530ca4416484b9a26054c6a44849829a055c0ac8d9e902704044094845810a01720c9d06d004e064c87e4843885637d20cbc197037e20fe29a8654907300842134837885e2f72419ccf50c123402418c03f007631ca417c04703f20172194c32905520aac6d8482d8f0e338c1538ce0904b35540aa8cba8f8f1f1c6c7816d1a251f1e0b381611a8503ee081810101f6349a3c7c0430f8d1ad63aa878f02b6055c637455d8c0a352a04fc55d0d6902666268605188d025e04c809f012d206e412881a904f209c651409f8146027460a40979872025c6514099813e029c04c8c1e905736343028d868ecf19ec3b34827897e378a412c15502b232d240dcc7502ba352240bc5fd04f1204e08280fd19b5203e6e386051b991fd667d860519f11fc63fa87f118d5203664c8d2502de372a405ceed1013234435c88588fef061402e47d38db6005408c45b98b4e16e4236472f85be1cba3e4c7c90fee09743e94807879e370a401c3f70307060c02e480199261ff60aa8d1c8ff705740aa8d7a8ff3055461847f582aa056c66e47c984c2097c3e447f182ae31b23f7c6ef0e5a0c423f5c60b18cd1fa63058d0c8fcb176c3f1c65f1d65103622c840c8fc3198415e86548fbf041492c458f8cda163a3eec2070a991f6e64e8d8102c234a23c7cd191b06055464747558eaa059c0a8816318e11d56178814f029a31ea1b5c36106d605340a98c8286c31d541b583608eab321c688816f1b1516ee2dd8caf183208a4655426794be293452a8a5b04ce27a2363c6c70a8d))))) (q (q (q (ReplayFast.packedGroup 6 0x33c030813b214a3ba446a82450d1e0e4c1ac83dd0d6a1acc01783db122a03f40de8a64807f16942d6800f0c3e20fc001840510f6001490880cf081a04ec43b400f8152000c00281250a6214cc21380310b5a1694345813320f218840f59241039a04ec17988250d921d5476b4005907e14cc2da852f0b4a001428b803f0102127c8d08129001d030600180310181003e321863b0d1a282c327865101b2003c1b04081907e14c42998427007e236c321863b0d1a0184002818d2146099c2d285ad0a2e16d432784dd2422020444983230846122a040c83f0a6214cc213803f11b6190c31d868d00c200140c690a304ce16942d6861d057e145c7cb807f2422000c20285b70a5e020412286b507b21ae458684b5150d0206298803f0c8618ec34680050b5a0afc28b85b5016e28b4415804314160202133c00300622dc458d840d0183017c0808bdc807f16b400285171f2e20fc2d292110b6a193c26e868b15b241e401f80c11c12162c3168893161e3df41fa40c195b2145c2988533084e495492081cd092a07ac32882d120f216d432784dd0a6214cc21380030b5a224c1ac836d145a20ac0a180a10aea486c07d80c104ce2c2483d8b97096a2372133c00300622f740c084290dda2c5c36e84b52061001641f85ad0b4a1884001840510f60014067806b0efe190c31d868d242214bc43281290f1a2b3c46a868f07ba1bec03a845304cd2b3e001840510f616b42d28621081a21de48a8a6a90cb20fc00286430c761a344328142805f00bc5f548658c9e194406380ab001e282c06c440d96e20f645de406b800614bc43b88650816228a002c83f0b5a169431092110d162b648419255211a49043bf85310a66109c0e681eb0152000c202887b006200fc449836d00d615d409480fb122a1d546f58b6d172e0012035c003080a21ec01881430116007407a80fb0eaa2db45848b3b081a2daa01fcb7117a22c6c5c6803f00be01ac0c042378b5a14bc2d28531046e080c310858c907f147492d46498492000c2978ad2857f000c20286430c9e1924297863b04020afc41f40a180be2d640508ac88da7000c20285a50a6a08047d540a980be2db40548b5880f7000c2028ffd17be2b4457d807b17b51b2600180310d922f743698b6d167643c4564499fa012401480343db800600c40c08bdd0dda267c3698acf176e0f6c59f4acd829a2caa0f5cacd16fe07ac5c04ad98a5e14d484983731a9914f600184050a5e14c429e8b1f155d2b5e10182cc95a72d4c5b08ac90f4e2dda566cb7f1749267e0f581e516f1237e11c904e85f73b7c2ee82fb0d02443244dc3130bb920964128b5d01fe2c82412c0fd020a2ca21bfc94506fe27b23abc8c723f1183e3078f0a8df73a5c03a462b91be18ac64d81611a4d18ae0a7814d18ed14b64128dd8891f138c42684590f9d0e5665b8dce85c3345c0aa8c8c805f2afc017839f157e0e5449b42d98b56315a125c5f51bb618820fac1f51135040e17082d91aa100fe01f81050c5500fe6ea810319d10016247824b0eae00fc01e80050df634dc66c852d1a7900be4cf839513a900b6016802f19dd221e44391628fc715fc3f148d391a623f2565d0c7042e177c16283f90b7d2b1e0cf85cb04612b0e32d84a522f10b2e2f882ca95832a1452543258b9e0c92472c873090d234e472839f11a524f612e893c8edf12a43b7466b8e4219ac5188ac10a023c1a560ca47135228fc5219123127d17b629585ed06cd109633a83ee83ab1a042b390df084a075255dca210d7229aa542c93f073e26a2540c5e714e529de2e3825d041e08ba512c6b9144929ce33685011f59249e51586b9150d216642c85858d72230a1ccc95d12b21ae449f41d38cf216140e9439587320e544934a718d7228c2529c6b913c52506252874090c717e48b1473fa36a44d2249c4a5092515ee14383348927196c4a0409d813a092a219c4330af61cfc24947438732218c3a14a45a36a3dc21e3c38d0c2d056e0ad83c687cf14a432b83e6947b39846b282df1c6928b62d6908b0915074e0e990de941f0a5c82b49b98b5216c430d481b903639d24c0c6470d1925ee31e86450d1911ce23991f892c736040b28d2887a725ec4dc8de682b7056c72d83d31c81217e4df8d8302e234423f0c9630212260206bc0d710bd112e22587e10481283610081b8937b19448d38ec890ff26f443f4195832a2a22505c0450d5603da4bdc9b912f5274e6658d9f02c235920c5c18b09050e5e3228653072d273e33d895687930e6c1c789d882b70f341e48e3c82a3056c0a8923482b7367c0ad8c96937326e44248d2102be34624dfc16502d634aa4dec9bd02a205346b049bd9b36055c68e49b982a205346b249b3829e053463c49ab834a066a3fccc3d0ff23082473cccb1aca05546f3488191ce22048d5499d88d20fca4bdcd8b02c634ca4add1f311d1255e330904080d302dc0344953834e0b324a8c39b074624e24a7c8f50f12102c47949498d7229ca4a0c2870696466a3a0c6950e8124ae14783171f9e19ec8ef491f81ce1ada1e3c3c71b95246634d8f2a82db329c0b68d32922f175479049158006117c22c8ada920f35dc8c98daa91bf345464581551afd21a646f886891f3239c4408f4691cf239c0ab81551991239e6b1815b1901237e46f8157029a367246fcd1f02a2) (q (ReplayFast.packedGroup 6 0xc44c42ed800640ba04fc003013d0bae001902c85ab000c27e423b800608ea164c00305d90afe0018f1a8573000c88542b78006158a150c003203d0a760018db88537000c15b427380060baa133c0030571095600190f684a3000c308424980063f62121c003206508fe0019036846f000c128406d800601b2119c0031dc507b60018f0283d7000c76a41db800616fa0ecc0030ca907362ae8b3c837b084c7c8419584ba09520c6c6b9147105ae2f385eb1571059e2d585b30c35036606c813282a32aac2818a9c827b000c34c86ae827720b46fc4133953e140c556412b870e3aaa06cc50523d9033e1c78a84818f258c0a981591a2d01de1e9807710be212468c40c582be217a060c0c1018a05ac0af8173190d031606081511b16059c65340c1818203143cb8d82818b054c0ae8c8e818305446f340a98626269a050c39b071e276a040cabb14dd01fe239848280f7194c14d407782a626fa038c3d9110501ae2ea829c80d31914182406784660652030c6571175017e28487d2808319d43af403f89ee11e2019c4f9059100c608e8328805f195c3a7401383da0312007c3b11101002600e916c800f02f437040038006148c00185190981001609383608007001400486430c76000c3468067174d001600486430c76000c346820700ce493400285a50d4216b432885310a66109c4668ad504d618a440982cd00f61e2c4cf400380060024102842303b5000e34585ad0b4a186c0098003080a21ec00390a5000a18ec35080090c8614c429a8533084e20dc018831f062e41a429e802f001e204a017c003080a21ec2d2863b0d42092403d802f07a2245451040318026001c00480050c8618ec07391e30192204c0a340138b6e001c093863b0012190c2da8837027a004a003c005001219442978535000e3b247fc814b0a3a1a2c2d685a50c3600242978535000a19440038ec91ff214c418b9069137a087c18f863b0d42190c2998e9b084e20dc03f807b05420f442778ac10cd628e2003c0050b4a18ec3508009040a1a2c00184050b6a42bc019803120c221ec3ad818d0846018446d8006806300cc00480050e06002485780050b4a18ec35082050d16092405a875b00c2236c020818d0846001e11f8f6b0a7a00fc00380030062145c5ee83d106b901060048205000a42bc12480b50eb6169431d86a10d1601a41db83931ed614f402f875b00c2000c0188755047e00fa019c51d00d600cc00490af000a169434585ad0c3601041c98f6b0e9a192402f83190d16000c20290ab006214c4299842700c21d5406080fd01ee2c1a020c06b0d160104004406b801200148578249016a04ac00482050c8618ec2888837047e0d82034c0090b4a081434585ad0c363be2019c009076e001434580330a3a01062d285ad0c3609e2019d0af0b4a18ec3508205000610142978249025601045848b61163e00cc5a94041876e0f441e28b4324c60b545664033855a263a004c00900061014019849510f500ce27c8008805f000c2978c13171a1e9c56e400980d2190c31d80090d1a42942d285ad000a1a842da864f0a6214cc213883f005e145c0c684dd1f2e14f403f803300820c7c19191e30db501062d285ad0c3a000c29788d511262252019c5a50b5a187431d86a1006500be0028069001220fc321863b0d1a14c4299842700c242942d285ad0c3a1a8400180310a5e02a4067802f11aa1a3c1c98465214614f43aa80fd16662cc422c8a6a805f169431d86a100061034535845916da2f7c1e68bb6801300142d2863b0d4201a4345907907ee01ac2da864f0a6214cc213802f0a2e13744498b7100122ef2017d0790b5a14bc2d2853101521884020858d21064904101877f039a224c017406b800616dc328852f0b4a14d40938345027a091c6a682cd133e2e0c5d58ad1044a253a034c0770c8618ec038868d0b4a01ac00285b50b6e145c0a2814b00d2090c5168201084501de28e806a80e3001400186510a5e1a2c83c83f71db6424c038406b800a496c2d685a50c4201dc067814b00d6190c31d868d0a6214cc21380610102080442286d2810314c429984270b5a169431080cf0006101485580a90c761a842db853504861adc02d81d9214614f41338a6b08b22f7c5db8b19079a12d47fa40778b5a1694310800500061944297868b211a0fdc76d823700e32c2c84e402f96e22e345e8802f0fbd004e038801304e501060018429085e300a01fc10101fa2c1a017c3d717a1001600286430c7620dc0ed80050c8618ec41b80c6801f202c0354009800614c42998427180a10a4020805f00621a2c5e88105061e0b5c1ab8ba101ee0b7c5994005907e14c42998427000600c420286430b5a16dc29785a50c760014007851724223e5c03f802f11b61874346889100c204ec0c690a51dd2028412290a30d6a00cc5ee80fd16662b1459c8b271646002459240338006101429783d90d7200cc559402f801e145c41f85a5242200140928f390a6214cc2138003006210142da868b026641e40f5802f027611bc050889306d23ba44129095244a0d5c01f8b5916d62cec5648b9716aa10a403b403fa12a000c0188bdd08522cbc0a68b48805f2dc46088153169d003e01f85a50b5a003c30f8003080a42ac054883f10f6001409285310a66109c32185b70a5e18ec908868d1122) (ReplayFast.packedGroup 6 0x1d2a278c0110c49086600882188823004420844c380221cc2257c0110a9d11ae008871688af004438a441780221c421f0c0110dfd0dde00884ae86e30044378428180221b92136c0110dc107a600886da832b004486a411980221b5a03ec0110d9d017e008826c80bb0044355405580221a9a029c0110d3d011e008862c808b004431440438022189a014c0110051006e008805c8033004430c401782b2327a00ac97b00f9004600b801b100a17bc00a80530cda00441d186ad0f6e015441d8ea50f76006424c88c3092a21ac2e281870d52011c02180450426225c28489fb11ce194c32283b506320c0202acf110032125400b80152412142a029c88f002f046400840158036141c27f80110f663e6c4474011802a004400c80530a42005a029c015032a006424c88590035005e021804506c1005600d80190a36144c24c849510b2004400c8017002a15f489880e7052a050a008c01106e207a42738019002e0154029851b0502017a029c1e909ce0652008c1e909ce00440ca801b06ee0062008c50903d2006428d84e70036014c02a801105020dde24c85848503014c00b83650afa44c413e891e83d30a040f4437180361aa400c88090932214a140c517003107a60f4804500861f1c28e801883d3148c00c401b9dda006a08cc18706e1006e00b801b110a046446884fb0afa156489883711032039c20a88af1b0a1fcc0cf82d310ba1fcc029805511920a041308e0d08d633b208cc019030e146c2908195101204620cac7b32421046624c88c88093050c1f081488033115c308804902322024029805509f615f489885590502065435c8019115d065640484fb0ab244c400d910908fe210426184170f9211da00cc01900aa06e435c88190fe609840cf8535113e07a208cc853118614d423f92170afa20d41bb85d710221f9c45190d30ffd01260248457030e0dc446140498c22115c0c383710092183c43e88050746179c3ec850909fe225c44784a90cda48cc54087bb0f7221ac389876919ee1fb4107819502aa131a024c18706e2234408c837b030e0dc402980490086011402a85e710fa1f642848897111e29cc4358cf709f20fcc13d8801101e1a2c09483f68233061c1b88043008a0874301860f030e010c02282f1020e014c0248017002a1f642848119111e13c421086eb0ab9183e0c388d106e3014c00b837109f615f47589131123d1576761882883d320f440c87f303d222ba077c0ef0ab9115e024860f008601fc79b91f90ade161c22382d308ad184628687d88c1f012402184ff0905142e43588970f2a21f225fc14722ee052a14ac0b70115007e00f829510ea254a244ca11132e0d3c48e446f8cb64672152c4ef0a160a921abc5ef24650a961d882a512e2266c1ab86b9132d0a9615283ff06960a1c49f84ef2302041c518866d0a0e211a152c965142a278c41d86910a1213bc3888023071e24e42f78ea913e6128c4fc865b0cda48cc28387b917de1e8c07382a51a150ffe50a834b14950ea6450814486af267c1ab8215102a1d1a15ccef30bea0ae41d443c997760d9a1bfc3c906fe288a10ec82710c212fa099caad02661e52066d14106be1a74237831706be3f8434e8393019a3f3c33d8661052e3e4c2d5821d05d6122418083ff0fc612ea2dfc381065d16de6ae814d1bbd16d61aa82910ff916c64dc917c8b5b3d6455142bf857e0d8c10b87991e4e07fc2d880328b4b0a7c08789c489fb173c12d85870a96197c181832b116e104c27e8ea3003601742a188228b1b138c19b8cc08ad73cb42f98517064910be33a842e8acf126431145539516160c5414457915221f444b845710d50c0e2a98f5d0b163cdc18145539eba161c27c85528ac702d446f455d9ab221e46ad43c383f20f0a29ec9ff12220d3c4c4453386a244d45bd803887cf0da418f86611d4618a440143758a6614c47618375142e3b0c4d1865d094a13ec23f8559136a0d241b28a1d11e60f9c4ec43758a663b0c298853506ea0b4c50f43759d86285c76189d90cf619b434884a51d86197427d847f0ab226d41a48375143a22d447989690a52195c3e841d58ace01240ea45338a6614d61b2847e8a6714cc2be85350d720b4c4ba4535871e14c435c8eb50a6a1cdc81f82d311fd14d633684fb0ab2484c526894114bd14ce27d86b9242627a2298ceed14b214cc52a85310d722862299c2d314ad14c67618a568a5f061c7ea44fd8cf60f4c2a54293828e051485c846509c506ae14981aa85f70c4c17d43c39f021c7a038c07109fa0efc1e18dc089fb01c46e883d51b89091e13585d5042e0d8c89c82470406211227bc68121bd137624a85ab09f245bc79a808720d613c2260c3690151127e2fa8486818b031451d8507145d11ce33691d482a311cc0a844798d0e1cf2239c5050a0e2a32237c67b0cc20bac49544458bea1112229c67b0cc21136175903887a73ab431b40c58a0a28ca03bc3d3018a01da0f5c5d503d510be7dd8fe4873f19bc2f7839e80d701ac8d144298a564812206c5010faa19b436287bd0b9a25620d5c1ab0599101632f857f0bb615aa1edc35f0ac90e7e1cf8fac84bf097c36c43d9859623b2109c2131fa218c41b341cd839a11345ba40038006183a1e6c00323510e4e00189ce86af000c48c43298006245a187c00312ad0b6e00182da860b))) (q (q (ReplayFast.packedGroup 6 0x3bb418c8ec303120fdc1a483670b02118c023862286cf0efc490890b1eae0d9a1dfc3bf140e285415c89f90a82381c1ab43bf8d2a0a1c8e6903f14fe2abc5618a92849b3bb4126436791ae23bc283874286ab01141aa88b2817f0a8490d80be866718fc4c04011804e004218ec92715150c3e01384d085c71a7456541d1842a074216ec43d13390b2647c82f0813f0adc04f42c3821e0ed2158cab700c62ab213ec97713d61d0c4a1427591d226841a7895e847718fc32380e10d19040e081823a84df17a42f28954849b0db4137818907ee27bc8e2423b9c66040c6b182df1cbd08c60298d5b230a34e46b88d791a8e090488c8609223a2634156812f19bd088615182c10586356c2598d3883e71a2c34282ed05ea0b2420090fc839f0c7433282cc83232a9c2748a82830707fc02a4169847612bc8ab414983f20152086c7f119cd042e4e9810b02d2059463d410b991e05bc68c401f86aa007a06fc56d0afe0c7c31040dd856e0c3c1d740a38d1a080c0c1805f07ed01e650485591429018e29b802f00c6174c24e84f9087a45bc79a906b217247e2032c3ff1335018e0328063005e01e415f8a1480f33ad4032c10b1d8601e406f819f0b96018c03284a7005e1a4c50a8abf12ba0d64297820f04ba03744eb8073045a028c385410b805e442403c80df033e14dc13c877b157e257452584510ade46bc302849510c63b9c70740df80c623c4017827d1241037627c80db830e12fa051c425153d01e60318967005e09f44cd4063805e01e403189731d62266a031c063157e018c03c8a491d6200ba031c063005e442401783270a6e01943d781df12420a1c22782111f9608440cf85c3050e1df438487190cc615048b882b3119e15dc2bc80df01b901e6031802f00f2028c13080da8147028c4cd9109005d028e01780630146036e8848920814700bc03c9133077e17fa03cd109157d01960a4853705d2018e67b802e80c32d043058b4c805f00bc030814913e900be032865900c613a4253840b014600bc03c84b706c6085c75a84e90816172421b84a70ade196429486930ec61d745a287511f0a3c8c7e28fe70b46175477a819d00e6041c12089c520560a0c32382970da23b942b48abd0ae219cc4ea4079805e3ad40308a1480c711840174061805e1184030875d0146018c29c80650cb214dc0c784a709d212da031c061005e14dc3be84611f8a063a030c02f08c23c8c29b8f49031d00be05180650cb214dc294869300c20ba4253802f10e221b448189ed0b96067c143834f0422036c0868f7122e208c40f980dd00c601e406f86d505661544382871d0e32042c5a28ebb0da2151481f84070d7e1b2c171824d039d04361a78287033e129c2b786590e161c6c3a082b10cd20c1c7bf8a6e81bb08441a78287033e172c25386590d9a1b0436a86f70442037413a82310e161c243a4871b0e823aec1588333207e043416e873321a6073c2a28191080e1af20e7c555039d09d60318078844308441a78287033e172c32c85510dfa043403c40db8ae615dc5348a6d059629ba031c34f00c610ec269402f8a6e018417484a700ca13a406d819f005d036e490806111e2019429b82e91d8645fc47e40618442036c76180611241072e281890c80c3088406d818706b23b0c0328a8b033e13a40e5859b0f06041c3a9876500c1036e06d81498a6a2a2a06dc0db0a6a292a06dc0db12420d9413a87c481b701940cf81cb0b3616743c18785020e01cc3b2870f097a44d406d895d06ca13ec0a440a3814601941b384619d6a29ba1b3c945120611445378ec31445088629a8a6e83df140c91440a3814614dc0c7c18f151506861b19138831f14d475a82e8814713a4253826280cb25e44bf84e9094e098c4bc897f094e14dc3d784e9081601943b184b680cb15bc4bf85c909d2102c21b8b450ea23f142308fe703de028c0d08065044240640c741a192fe102c2e48751086e13a4230848d0a520d9c29385e31332156c4cd418f831e08840d043bb84220a1c20581cb0fae1e043be83bb2361134e2538211050e154419987390e762d143628ea1096a134a020c52b0081097e12f893d11e90f6610787ca85730ae47618938857324e4776893b1266141c1d880e30c4a2fc449689310d720f6449b89350ba20ae2312c5091dda24cc071893512620f66776893b127244244978a73150217ac1ec893683a307444d54515842a3c32268c5f9103910a67e384d1086e1862173c2850cb6129c21b85c50d2614ac2f286731f0e10a431a87710a2a1ca41738ef485ef0a3c33082f305d60bdc76d4315862a06c42ee44058cf21012310c65f0cf21a3c2b6915f103e0c8c87981928c3f15bc30746199dda1864527461d86be142a30cc37514a118462c085d50f21183e24c84f08a87150c13691c0836b16240da912085f729ec17d82d314f10bee7768a7d1d86289200fc4211fd60e9410d857505f50046008801e819b004406641838022060a15fc011057d0f9e00883e6848f0044123406b802201aa003c011000d180e00888868baf004443a426b802209aa03dc01100f5164e008914e8b0b0044409455d80221fda0c4c0110311153e00886de8a4300443a344978022125a019c0110065135e00884d68a3700442c940e18022038213fc01104fd099600882648a2700443b6450b8022) (ReplayFast.packedGroup 6 0x227420c818907f20b1412082e302661474240815b0dc60b1c342868b0d12064c19f876707650626171813301b1056e28f815b1456229c5104149810210643e6413b91663abc08d9140826719dc16286b0825b01141fa40e9815e20ba02ac51f09de3bb406c84f90a221474273813b153e2a2c53781a30eb203a4099841f14961dc455b87610ed2197c1c889d70cf620dc2c2814906c21fe4093812d06ba3f841e8899b1bf2196c02a41498aea0734175413b827606240a48a708277147c776813b03460e841d189511faa24a20d1c4ef1dda036427c8a9f151629bc0748133083e171402f8773156e257449080df041e17b455e418989de3bb406c84f90bce05242988a7507fe3eb406f8f568293179c2778eed01b213e4273875901d219b4028923304b21eec3dc87b70e261da478884c71f1213340b089430b3e41c209dc13b071e0e2c4ae413b89f204ea074ceed09f2147c288851d0f3e1a2c46580e906f60fd409dc24d149503a6288851f0a3a1e7c34588cb1dda13e40748a4b14562a0451040e98a2214743cf868b09f2147c1fb8359025a0db407480f71096182c09d40e98a22147c28e879f0d16232c3ac8eed1eda139c074813f02120ae47c4843711de2d5c3b940e9899e1ddc7a080e914960fd41fb83a5069225741988a1481d3133c3b887690bce19b402884c706f60e6c07483f5141e278a02ac45b096d00be01786390b5e190402a82f521fa009407a4055834603cc8b1802303ad00be34481f2802b00bc5314009829216042b381490a7608cc0fd84e7242600240c482fb002a28ac53a8eed151619b40e185f10b02150c0238055120a14944a384ff0f6908ce27380090292062417d858112f63aa200ac581008a02fc00a418989ce484c0a48581060613240c4860f1125062600484e724263bb45458a750a0219b40a4853b0386251c3da86111209052600484e72426062424c84e72426002453a8a830ce214ac181861906561a442f589f7029229fc17d85c9086e140411989b902ce13c41948a2b120a251c1078e9f245908ce2739213001229d40a482fb0a020c0c30c89f714fe172454185eb0ce214ac2c5801b17da24144a383d91fe506267768a8a83070ec482b41498a120dbc25684268013002405f8189008a0fdc1fa8eed037e3df205fc3230d161022004c009017e148c2ae858b0c4502fe004832b0292126431186870d161a0c2c0858b0a26060c03891f1046604a419b80be84671a2c03886870d060bac27387350156050c16a823306be0aec0ec84b1004e41fc1d5418389ce0c0c9098182802b188c82980148293125c004830309ce484c0a48807030747c4449414986560c0c34586230942100435b400984d6002428c8523089d00260a4818305b609ac4fb84e706061c0c17982ff04763bb41d484bf0012039a1d4c4e7242624ac1d98fc10b5641348a9844507a232f211dc30309ce0b6c135870305e605240c189f724263bb427382ff0762038c11d42ffa006446c0a3423b89ce1c0c1d48cbd10ae45dc09183d1151224ac6958c351b6608a44ad414983060b6c13589f709ce484c18189e705fe142c0a483b101c61c0c1d482f322ee048c4958cbd07960f446958c351ba2256c114840f1b65060e18184e724260ef20a4c5190a46060c070814900a608ec20b816703350b6e273921306060b6c1dec8931de60bfe88d918085b7126413589f706061064273921305b6400c43980af2236024c776918108a209b400e84ff0a3203d40a180e706be1d9c1d8887f077a2d9c52e83ff136202944f542db893209ac273832b06060b6c179857501ea0074121916d0286146420342db884a139c909826b06f23bb42308499069209ac12c89f70606106427392132412114428c82db06f60cdc42687cf08b214c4480894312ee2d9c530820f148a0d5a16dc2970cf60bfc178868b0d12043c16d8fe900fd118627392131dda12644fb830308320ecc228851922a60432228c26b0a4a113e0708406884b27dc181841906563bb41af83b101c6114c07b810d0a32047c085410d85e2109409284b5021911164498f6116ce111427485ad03222a3c4e389110cae17ac252837d0dd63da44ff44458a6229744d88a67014a17ac4f58f690dd510966af8cc502aa3782204c04709e1087610e845d183a30a40aa8c3488031a142eb868905a90f9e16983bf8a223cb418183e709de0efc5568a8b14de107c4fb8ab6877f13bc1f3851d0a220c0c4fb849707fe1d64203856f0b020efc22284011505101e31189b909e216c424f80af2442024c29d8838877f15bc2c08445077e100643985eb0ed6231c8c343ff951e14c453a841f15250f9e2888f2d09de03621dfcaa7155e107c533425584aa102217bc2f701ed0d9e1df8367145e3b0c06c43bf951e0b4c0a843678d722a420e5c1cb0a0a141c48441cb8396244a109c1ef0ee61ddc7a08212865b0bcc2ba8140849b28c45108a2b08e624fa105c5e70cda19f20dfc52f06323b0c776804522560f9c12683bf06f60d9c0c483f70692248c1bd832b0cf610047a0896507fe0cb40e18283060208fc07a86230046011c0df820a88031efc4cd835713050ffe19683311fb618cc317840107fe47c44c54401a3e21f821ffc3570a0e1ee43d8876902c2131a1dfc045063206241fa43678c3e14bc126912b008a)) (q (ReplayFast.packedGroup 6 0x3b0c050910901e204247c180b10b2e00244a440f18afa3d9c0c7853505a61ae44f840b18a0a3e0c7a28428807f00fc7b3847f05f60d2429a82d30afa44247618eb501e205ac0588f67007e15f429a8eb51d86442416980f1007e13ec09c40f1947628d44b689dd11ee28dc50d91d7024e1ce2058c90f130e296c1dd89fc807f03c401f80b1023e47ba058c4ed230100fe27691810222142401f4071915a314c732403f89da149408680b109da149401f84ad08263e748d98f671d6a0b3c1d8804d04f20684038868b038248442d185a921fa122a0e0c1fb03d1068646a81a0821b13b4292803f095a104c7ce87c306ee46cc7b38eb5059e472434b865d2422099417585a90b5646dc3298115033602c43e3880d0c0e1fec0fe9253228621bc462810d04bd04560e0904512f50446276918123de0d240fb810703e63ad427691c923663b0c909811112e6279447e8a49050e0844093909e822313b490981f3069207dc75a91c923663d9c174811111e2284c4b382610fae083c15c411189da484c0fb810703e63ad48e491b31ece0ba41c08111077608444d782030d8e2662088c3810d2a13b42948111022a041c0f991c91ece3ad48d982e90f5e238c4868287065e129439c8737085e2d1423788eb1e52246c2b781d4840713b49098eb523923d9c92181f323660ba420585290222045408387af033e26bc4c28739094a2d141be8f290a7e25842b781d5132907de75a84ed239246cc7b382e91d86290450489910f121a54143821107721ce439b870d0e4a484c9088ab50b56151c0ce8a9508de3f945588097228614820f9cf6703e6442453141f389da47240f9910912f107ce76181f32212288a0f9d1b31d8613b40f99213221229b41bf913313d907ce75a9109120507be283850506cd064e2ba819282d705ac1698aa082d71ae47768aa4827315648e486b90d4648444c58aa506ca177c50081bb1225012e28883e71dda13ec09c804b00aa13ec55f804b0a3a13ec27c8a87094e29ac54d87d50cda14043b88dcb083e1da455984c50cbe106c2068a1103de29cc2f1816b07fa15fc33c8fb283df0dec1e281d7148d012e27784fb155213ec277818d155a2a3c2f381ef13fe012c4a641ef8eb214bc2c789c6809713bc27d8aad0a3a2a3c3368759031a3db427c84e70096271c18c91c703dd012e52e82fb0512110c55180df154e012c39383490de907be06c884b178608fc3cf413989de13ec776818702720636554818d155904e627d81871dda048409c81850a3a01b41d880e303de363c0848a1080db1a740f983b3052e0d142d585b30b7a01b424341f386863cbc2d985bd090d07be1d880e303d604246c741eb94a628520eec39b03b304242bd41d7830e0f920e6c2390b8100de29485c7006e168430387490a8106ee1c0913281ab194c14c80d508d506c60f781a38d8648ca095c289070e12a428181090f5a1b9c09540579f7e015a0d0cde1198a057473e408986e60c542f0808907c214542c94195886e084a054c2f3015203da0c9c2f30285062633082b503b104f623490f28193032413341278e1a2d142948211069e3a842a08f71158e180422a91f481fb0424897409781fa272404b812681fb03f4093ceed139903f635c89a51d86272a04bc9bb0cda141c18189ad0012025c4e184a91f121b143de8ff31249025e07889ca80cf3a0c04488668007126400182d905220d1431186610d3a278403391490d061a2c11b82a1059a353408b80270961019e001835509320b6414883450be6188c2c589e10d160b3412385750311000e148849900060d142d98167064a019a001c195008a0a44091832d0006025c2c3824712560ecc770806780ce1a2c16640978006011424c81670ece064a001c19502460cb408b812701920a4409d84990bfa198434e86a9060617cc11a8f97175a15ac20c911b027a0cf404b84b1080617dc013800303d60774544897b001206842c683d10d761f043bc86f90de635bc07e8c2f044234fa0d0c4b91bee37fc6d682770865065602282911d923f4c24c8195077e14920cac5110ac6052a0c9c3b31dc1062649581bb076641920b2c20915ad056e0fd81f7059904ee1028598817b02f482741378a26188a01fc509007e142422384eb0bb23cd424a846d217243fa099c5e1087d03ce1e9841881b70b7420940b387160e8c52440a39c4238641568e58809f085c09d834501464504323812f053e0a5c261818701e63ad47938137026644dc0d085db016643b483a91190a461ac420c804f02a21e940b2842a809f087c3cf80db1d2608c47138e771a1e013c71b40db81020c742748aa8816704cc88c813b042e0d1414f80a3026e3c9c75a829701e604bc26181870166191c358833303fa056c06d80d907aa0f2c72040db912603147138dab1a1e036c009415b82b6224c0628e6882b7036471e83cf1cb504ce10b813b068a0a5c8a0818701460abc09941499cd2483c6cb413382660cca09dc11d014504ce101819481b735dc71b82df1cd1028e099813b0292036c28f86670482056c0c48193058e028a0c9c2170d3a0d140ec82a10962028c013907c83131a241fb415b8d0a0fda06dc1330276036a099c1330293045c26141338266085c8e1889d05c6199c0c4815b0a46147c0a4415b8482056c29281e9036212fa0adc667042e) (ReplayFast.packedGroup 6 0x1e6c8c781c303a215b433c90df242a07da09ac5051d7e1ee4142866f0d22196c2538f7707de163c19881338ada082208cc3df06e1042e77681df074a3bb402282d9055a0f7c0c38371059601540518375097e0ac422180ad0b82081c8ca40a39dda0f7c0c38293058601141ef83e3030e039c25f80ad014503762fe85c0816748748b640ad83fe073204dc11911c902060f2809b049e1c1a036c67b0899019e1b4837680a7197c158404f817601b200ac187009e020477680ad0a32147c291818500a6157410086e321124084033811d00ba282c27083af01c60052027c081015a1464029804e810302b41b185230d16014c3118eed015a146428f81850aba04d408f805d1416038c1d782010366219c09984e1002b0c74040801509d222e2056c0ad04021572056c0b30c1a02b4059c31b0ab902b605981e31f4e146428f852301ee037445c810b015a460409b80150812132a06ec11d020e078c7d3817b023e02840588229044a479416740b383c63e9c28c8523029203dc059905f023e04742dd8173073902ce7d3868b0c460e6406e80b28293234c0a480b083130b64169838d05c502ee248845f08b230b205cc0bb017105f611c823506960faa05cc0b9015a092a0bac35906e105be0c9821d0591059e18983ec82cb04143f78f9482c717e413b415b8fb626cc17041518b121572081c67b020505261c2838911b104ee1388f5081d705f4075817482630e8c1e2412f851e19ec18c900b0223044418041038cbe0c0c195854b04b6161c34684fd1d5a0a6a070c2170bb606cc77d9136807b079c01e40dd8f4a058c21540cb84ba089a001c35f0005031602290ea8107020c208409fa2820d6c1af8613000501b66b886151ad5015e0c2812f003604c402b863d0c96194c32282d50bae05944bd405785e604c40c3811b0036147c28c84df00ae18fc3268647019609fc18282d504ce07f42c482bd013e0e4c06e82b70896038c05081cb147a02c202bc11b00ae3bb4004851f0a32137c0c38523002a0c74274808108e216e48139025053a3e6202bc51f0a32046c26f82f30262061c00d852300ae3bf4062811b02ce024c00e806d01ce0ec42eb815b02ca1d9c081888900e9031606c890680af1464291851f0036046c0c3813102ce0384136813b01ce007406280571f2d0316179815102920f2c0628093120d054673c8e771ce618140a841678a2604dc796816704d604ec1a284250762038c73740b7863e280a04ec0b70031005e0b78016807700ec04e40c7818e16dc6cc40c98d36469406482c10312136c0a14015802a06320f5c01503d5015600a8054810300540404443802a2d9a137c01504dd0ac600a82b0832300540c8427d802a09f213ac01504e9019600a8064854b0054152443f802a1222219c0150aa510c600a853c819f00540674399802a0e6206cc01501b10c7600a831c8853005455d4425802a267a20bc0151125103e00a927283bf00540ef413f802a04fa206c0152275102e00a8758881300547bc4407802a3d5a201c0151ed9100600a8a3e87ff005445e43fd802a2ada1fcc01511f50fae00a8a2087cb00544e843d9802a26a21eac015138d0f4e00a89c0879f00544a643c5802a24fa1dfc01512450ef600a894a8757005444643a9802a27e21d0c01512c90e2e00a89fe86ff00545474379802a2a9a1bbc015132d0dd600a8a8a86df00544a34367802a290a1b2c01512510d5600a89d6868700544f1433f802a2572198c01515310cbe00a8a9e865b00545184329802a2852187c01515790bfe00a8a9a85eb005455942e3802a256216fc01514950b6e00a8a6e85b3005455f42d3802a291a167c01512410b3600a8a108597005455642c7802a2aa2162c01514710aee00a8ab8856b005446042b3802a0de2157c01512bd0ab600a899a854f00544c1429f802a262214cc01511c109de00a899284bf00544b8424d802a29aa123c0151285090600a8a5c847700544d84239802a25da11ac01513d508ce00a8a66846300544804229802a235a113c0151221089600a890a844700544774221802a247210fc0151545084e00a8a60841300545494203802a281a0fdc015136d07de00a8a7e83e7005454341d5802a28aa0e8c0151505070600a8a74834300544be418f802a24120b5c01513e504e615790ed0335049e093807705e60502093d0b90181044680082f3134d043614c918a81ff0a640e8405784f202e402b40a381460a9a07ec51b0a4903260a3814b01ae0322078cda509e6368a058c01511d1028605080b11886088c61f40b18452089c70540a19c3638fc1128c5480f307f44bd403d807a03fc397406f869a084479d403f8cf20c3a01bd1cd033e172c32c8211069e0a1c39c8737168a1c3438d8ea11ee245c401c82b3086207c4399401580de3d9c884803f0afa00dc1ba8014806f3b0c2be803f0d263d9c21b8079014202c429a896b144e276c1f58eb505a623d451482110bce00da058cf67007e15f47618079016225bc75a847f0a6a1e241a489df04220a1c07e40b1807e3d9c2be8ec300f2028401f8505083d02860318a4080f315f401f8f67014202c4031899109f614d48bf80788163028401f8f67071e14143ca87770d8a3d043de86b90b0614d405883eb1f0502c647682cb083e2812050c03f0afa3d9c0c7853507d6)))) (q (q (ReplayFast.packedGroup 6 0x3bb400282d30cf60b6401d84e7071e0bfc3368503052e003408382e306ae17bc3dd87b70e1a1c4c788905d0b3e164421a8437049a125467b822108121ed479e81c3011a339419b899d001a0014169803500ea01cc091822f1fc20d441bb403b800a0b4c006810705fe0f1c171400d806a01d40068ef705b1007e33f850e801b0bfc2838f13058e019c00f82ff0cda0014169803500ea024401d8081083601a417181c3245a1dbc21b824d086a167c2fc800d0d5200141d8809b03da1022040c06705fe12a433684c480770b1c03382ff095219b426282c701220bfc00682bb0b061edc788905d086e093421d800505a610e4390805109ce19b4171803b0f6a33dc110403b85fe107420d800d0b061ef4374800505a60ffc17181c5038e00ec076808f02fe05da01dc24d092a0014169800d05fe03ac01a83ff056a05e4046808100760fcc8cb8d908123019c17f800d0cda0014169803500ea04241668297138a0b8c11085ef245a1eec3898f3d02c23cc2034c5f92251019e17f866d000a0b4c3b487b9005348b4171401f85fe19b4913800d000a00d403a801f059a1a7414b83470b5616cc10b827908123bbc1e6836a803f00d403a82ff03ba40e41bb400d8d520624002c2e300d20b642f782ff0a0e19b41d186ad0f6e3a9401a8075003e00141d282cd001a041c0de830b06ed003617182ff00d20b64336850700ce070c01a8075003e0e9416687b10122023427282f905de061c2f783a30d5a1edc7528f110f721da41db83ff056a18ac1b081f10a120b1c2548fd103ba042421c8f4d05160a34006401f830e0bfc03482d90a0e0b8c1d1866d00ce070c01a8075003e3fac16687b10146023408480c10a120b1a00fc2e300d20b642f782ff0a0e19b41d186ad0f6e3c443dd871300ce070c01a8075020e028c166910708420d648df801f021e044c1109067041a16cc10d82c71a5a095c014861720ba096404684e7086e028412683fb092a2152051c5ef0d5a1edc75284e5037a09640b3837680d300d42fd807480cf00d403a80670bf60b62033c2ff0a0e00d403a806706d204ba033c06705fe0b8c1bb8069059a1a4433685cd0f720a1c23781f280d300d4839807480cf00d403a82bb0d0201a414783132396019c088406986ee01a400282e307460bfc01a807505761a0405182cd03b20b1c3368743087e0d241438ff30f721a440f984a5074e0bd410c80de80d300d403a82bb0d02028c16682ff0cda0b8c1438847020e0e8c0ec82c700d247da051c0350f3a01d2033c2a300cd01c63a182e2807f11040168792806b00d401eceed05b100d617f82e30bde07cc252858e806342e40a3402d808a0016002802d00be3bb41ef83e3076a02a444d812f006224aa002c02d07be0f8c0c383a50aca0a4423281cf0f1e00d42888004806b061c02f83e307be00b414881cf0a3609ec04a878f0b6a02b42b283a508ca1a74193861d0ac20b7401f802b006a028c11b83df005a0f8c1e182a31dda061c1db826f012e01c4879803d0c0a029c3d48dbd1bee37cc2ab8190814f32e46a781551ba500f629680a71b7e34d46fd88430079029e42881810dda1bbc380872d06a607d418840978c3214c4252809680e301c425c81050f52060440d86ed0e020d4a051c02d074a061c1f1805f07be3bb42b28291039e146c3c780fd0c3a158401f85b5015a0b740a3833d09fe09ec04a84650d3a0c9c151837b076e128c4bd88a522ae495c2a481db0bc6025c03884b9016204140c086ed0dde1c04396835301de0c3204bc23b05b6163c298403f8cf200fc25882b6806b0e9403a8a9707be061c0168291039e146c2da80ad0f1e3bb416e832705b20b8c0f9840d23aa0932016c02d07be061c01a81410aea00b41ef8187006a050488d814b012e14441ae4035805a025c1ef81871dd245dc0638511028d00c62b684ba805b025c01680b51dda0f8c00d820703f209a419980a3076a13e433d80b3060100b685c80b5008a0f7c1f18187076e0e94056801b03c2081c0fc80f710620e540ad835d0246145c07d802d06221cac36e80310f0e030c694403182ca22aa016c02d00620aa4053803481630cbc0e0837f077a0f4c2f787aa812f017c04b409b85c644b417f4097812e026c21884ef01473bb41ef83e3030e0ed433d84bf016a1614417863f06023ba42ba81448137042c04b8eed07c6096404d83a102120a64108850506f60ed41df867b054e19b41ab83351a5a1ee414181c30ed2489c180409b808a10fc1f1837b013609d405181d9069e0892051c67b0a0a0ae405183570751028e111820f0b8e05ac12c87bb0f6e1c343898f1120e21e54046823509f2125416e80730b8208b419c819f0405026e1f1837b026d025e085804507c60e9408c809700ea0ddc17181f3058e17bc09a40979dda042c1d2811903de0dec12c85e7012e0abc14c83bf03420a7c3378ebf041e0e7c69687bb0472070c0e48713087a12540b1827720e2458c04d8603011a144405a82dc812f061c776810b074a04641f1804503de0f7c1bd8259029202c41b281fb07aa015405184bf09d20f4c05a80ad0b8208ec1ab882f040e1eec8ca8863168a025c35283e48293179c09b8227079e083c3378ebf1a5a1eec0e181c9168a0de42b6867921be485410f41378bce141475f87bb168a1c4c09a818f06de) (q (ReplayFast.packedGroup 6 0x14c15885db01c206b403e80f31e321f94175868b0601026e15f8eed08ae0ab402183550612020c01a82cb056201a4202830e80a343242c4856d0672448418786690cf606742958e8b06a9010e06f8eed05be0cb407c866d0bce034c0ea809b00861a7402880351f5a0dec22980ce80a30d7c148804d22c200f608783b30079013627c835f0d3a0bdc49581b10141010e04d80d303aa0cb477682df0cda179c1a1804d021219f40528a8100a20d241ec803509ce0c5c7e78fe1092a010a04dc0d303aa0cb477682df0bce03f41a1804d014a026c5408435006a0f64019c373062a00ca07ed14106b60afc083811706f60142069c32d09523bb416f80f90bce097c0ee834301a60afc01a843701fa0a5c07f40fd938a3f7c083837b03464172069ceed05be0cb42f380d3026248ca069c1111dda0b7c12f83f90bce1eec5a2871301a60d9c2fc83c501fa0e8c1078253038613dc8b2856f0a821002069c7bb0e262d1477682df04be0fe435284010262075477682df065a097c0ee83430d3a044433d82970c6e197c07c83f9099219b42f38fad006a13e48b584950bb20f1407e84b1170e083c12980d3010e070c02e830082230cb42548eed05be179c07fc58f07b103e628080df80020b12029c66100a5025e77680970bd20cfa04fc00101b1025e7768329006a0cbc2e2833f000206541654035806a3bb416d408f8e463f7203cc0b1014d01c60c383b500f100d601a8071047200fc0c440718a62141c3368071046a0e6c01a85e70d5a1edc7528097047640fc118808f07d6124c30c408f830e0c6402f40358a62141c038866d012e08ec0d580350466037c3b3817d04f900d604b823b011e084c0388235073614c428386a90b061ee43db8f11006a08e40068618806b06ac00480350c32090409f8fc680e3025c11d852f07d60a5c29880f900e246ec4e280090482041c1e3824680e3027c11c80f9012e08ec29783eb0a6208c40478213048e1cfc038409f81f2027c04b823b06be1a7417b80f9011e24aa07cc097047614bc0c440978d5203e416b809681f317bc12340b7855a0d4416740a3805a0bc202fc36d007500c611b80a6802f030c0888244800b075c02f8359016e00c40c38005002e05a41f84017830e0d6400b80a30295005e018852f0a2203e41ac818703ae280c00b80af04d900c60188511030e03fa018c125022a0d640c38030824b14bc232812186b213d208ac18705e103fe1ac812681c703042ba801680230fd42ba801080f71a243428585097d01e605f812c8023446c00b400180f6125424d89fb0ca614842778f13241200040f480e3022a01e400885d7024a0b4203cc0e30ca645dc0d9821501fe066c09c8078822b01ec24d89fb0c7a191413281e91e2600042ba852124123bb400c83f5072e0ed2071c1a50352069c08a407ba3ce000677684470a12482478984ef13f606140c3811f023604742ba865300f6148c1d780e3002a062c76d813d054a39b47378e6b18aa00046814083871e0e1c1aa407b9dda1424904807b002a060a03dc083024201ea0a0c0df028211d4053410b8a1a048a00bc01702d901d606f80ef0216029c061807483670acc35b4165828608f48b6415f9dd612040b290e282bb0a5c07b401782be005c63d815d1a55045e08b841682db239c23d816c82e71fa4053415f802e057c0b98c708177216c05d8155199a117c66740bb817635c20d8c5d9036a0f82050c31706be0f6c2ee80438ac20bcc021892a811302241b98560800b028400240b981720012047c08f00090116022800481c317f407040038006001209dc13b0009027e04f80048013002400240bf817e0012096c12d000906be1f38004835706fc002419f860600120c8c757000901ae0358004831b092c00241898bfa10a20bfc325000901fe03f8004818b03140024179836e00120b8c5fd1f4505a62fe874c82cf153c0024165917e00120b1c9f70009058624b800482b7414c002414984b600120a2d11f000905062168004826f3d740024135a1120012005c00b000904be76c8004808f011c00241239e5a001208cd0eb0009044612880048217416400241038f22001207ec5fd081103ee5d6800481df14ec00240ed86560012075c5870009037e2c0800481ab17d400240c78be20012061c5d5000902ce2e780048163126400240ad89420012054c61b0009029e3118004814745dc1a080e6814301140eb409b873606c2044c4f9011102461a783ba802f05c400b401180b60042047c1bf0205020e06a807a81031aa40f74075805a1dd2038c3a306ad01b6325816880d313a41734067850a10ba021c5d9035e020a01ec49509f23d8c7e090650226104426e403b940600b41fb40358cc21a6c1d8806c8053197c2bf912122b6168c8cc401f8cda0a1c2ca400d8cda2502002c00d058e001401a807505fe141c00f82d8801b001428182fe800b00f401482c700760b340068107000a0b4c01a807505fe0e0c19a859705060a1c4d7837704420dcc18a83171f9e15847d781ab033a010c0f982f5243200cc1264029806a01d403482ff00ce0b64336800505a600ec166800d0702111c34d8107062e0e4c26c84db050208844d78f410f7e00a2034c2ff00ce0b64336803b059a00141bb82a500e1019e01a801f00e900ee006803b022e0b1a01dc03500ea) (ReplayFast.packedGroup 6 0xa7c165837f0716089c32d840b003d003600080050052017c006852500aa012c06583ce801b00a4868803500163bb4000809f01ca19ec002803b06d20d6402f81e903a60ce40158097080e09bc00986ad1f5a1ee41c5829f043e00341bf400f800a003c014803b06b23bb41da400f800a003c00ac03b03563bb41ac807080270ba40b581a1031e07dc1158432801f3bb400080030761002e2ba80f505e60094011801d001600a40768243026e01e400784ab21b203bc213807f0a4614740b2400f801600a407a80ed048601e406880f70cf6001417e81f90aba03d4005802901da090c09b801d05e615d40d78164801703d406880f70cf60bcc2ba8005030e017c0d5800b07ea0bf40fc80e901ba1e84060400b830e001402f800f01ee06ac016800b101e08fc3fa8b6e801f03d400e84950a3a0a540c9400b81ee061c00280f5004a19ec00584f9032642e4043801b03a60ce4213841508cd002e00282f301ee06ac016800f05f2061c260805f076e03d400e8023004a0b5c2ba80350826002c02d81d30126022c21384830a220122007c101020a20cc588823e8017006c04a81b903021bb436e800b047e169c2d7906302e201840a9814f001e02ac23e8ae11816116c5ff400f95f22b9c0098af28017002c3d2817302a643743cf84b50a222222003c0291dda067c004800102c2058c01a8003013e001c165837f058a089c10f838b094a0d3410880910a52195c13183c1053e15bc3b383d4800f107c3c48401177e080a002c005035e001400a868b000e05140ad80a70d0a1a240768047015a145c0cf810b017e0c6c190820100020bb416a8003036604d400b83ad025201da003c00f000a03b434486850032001c1028045002a1e3c01880090192064c27188811f72136c139400f800a0114776868b040a000c3c78009000e011400a807f005e003a00cc0050d1600640618102803302d40229100800b009c28e8029002a1a2c34286890632006434e82ed000a00b4407842b02b214443cf40198052009c28e80150d1613bc27c85110032025c01e8029005a02bc071403d81021e7a013c029004e00f4014831f004e00541ac84bf010e006201ec31f06460c643448685002a1a2c00c83e10a4a021c25f85b908e20db412a814301ae0a840cb402780520054191831f004e108c04e84bf0a2e0f740714027807a00a418f832306321a2434280351dda1a2c4448019009a002c20c8413004a009c07380530b4e010c890845d0372021404c40539d5a00a4079884f03ae1214090404d8d160054407845f08b20264055888b00860bb40aa842a8087303c3038bb8807b00a418f801507d201ea005c8b10c0e181472440038052000c07d803d00160054291805707b6067c0d781630a320ac401a804d0832010a005c0030052002c2ba819f001206bc0588163006a220420c90b9009e12e40ab80588017000c34e80290016057407a8347048616ac081400b801206bc4344003805202c40058029000600c2026c0d5200611240c64031835e1492001c02901aa05fc0058003007a067c00481af006a106401881930972013c25f814d066e03c2018c0d502fe106434e90030062044c19d916d02820644053868308f100c601a869d091e057407a82f3219600740b280308017146400a805707b600a406a852302fe00f434e8123001602e401a80751056057c0d782b1008702043e6403d805200f4020c10b00d500f6014821706c604ec02e82970cf6169400d80f5025e0c02019c7390f76478491983a88053010c35c803d006a00cc776802906be0dc4165837500823f0c0838ef50ee21da41aa8391065d0106148835f0d3a010c18b87670cf603341c98fe10bba15842ba8057021a0c04403855f00da205a01ec03300520afc02680331dda00a41af803d1f8500ce77681eb00020b2c08480430702025c27c802906ea129c19780d900820d5418b803301120b3c2078261042201bc3a2873b0e121ba48a8849502ee0146039808d05b900ce02181eb00020b2c1e880330eee3d047ed833e806707ac021838100020364165802906ea129c1e887450e120cbc02083550212025c26a859f086a00cc1678547033a0ec48cf404182120e04144812b0f5a0f5c04740299dda00a403282ad0652025c02880530086041c2df87390e1a13e402082cf05660984108915100e612fa029c1070086047c08e811b00a633dc167405382f616fc39c870d070209840dd821103320ff42a382ab0bb2197c0ce8c250fba1572028c029012e13e41568329050e01940218051059e0acc13083b90376084439c83fd0cbe1c342ec91510a8e01cc0ce814702a21532028c029008333dc04b40299dda0dd477682ad0086196c03e805101060d541848067006a0004165805305620104034830f005215b42bf8a0d03523cfa033ceed00a2019c41083b309ad019e15683550cb6010c20182cb0562129c2ec80411ee615fc187852b00ce0cba020c679061e010419740519dda01f404d800100a60ac48b5824900a2043c258405180863bb403e80b70136000416584a708060ac4156865b00a61764028855d09f219ec34e8817092a45bc17590b91001026e00080351dda110c03e8eed00860b3c13082cb0b8e03643ca8773067e205c2f4820f00960f2203eceed0d3a0afc1b185a5042e026c14b867b2376))) (q (q (ReplayFast.packedGroup 4 0x8c017802b001e0d241b88024805f008c006802d003e0a14008802f00260c24299801c805f008c015800f001a0044018802f0d2a05d400c4031894a0082017c00b008a00b400f86750cb20a1429487a320aa1cdc38c8039060e061c1fa803b06f60d6481f8018805b008400581ab000d00a6264840b094e0702004c029001100ae7768062804f3bb403240259dda077a011ceed07f900867768374803f3bb41aa401d9dda0cfa00dceed065d00667768328802f3bb418740139dda0b7a008ceed059d003e77682ca801b3bb4156400b801600a40c38013001e003403b400f8052061c0028013001a0044014400d802600a40c3837b005a003400740138016145c0148187000a005c00c801307ea21fc43987ea802700047768029030e00140094019805200140c380011dda005c88d83f500270dec01d8359069200fc02f85170a220ed416b8012802f00a40c3800500760d6400085170a22005c010812901b60b7401a84b9009e02ec0ab860b02de00b423b40178052028c40040138026006400b829904460774112401988060cfc1588329055a0dd41978fdb0ada0a1c39b846f061d005e2f3801702d60e841d482b9150209741078033006a1c343898a7700a241c200bc5e700520edc33e820b1f06101c1d582a7006e04ca009c40305f6) (ReplayFast.packedGroup 2 0x3c059800d029203ac00880c5015202f408c401180160352006c00b001e0034063802d1de10036005800f005a005c0bc801d00220104006802d003e004c1848019004e0b92008c00b02cd003e0058161001e00fc009800f00460044294802d003e006c0108657094a0df400c835f06e2000c00c400f8036)) (q (ReplayFast.packedGroup 1 0x540058003001a004c01a80090052001c0e085011f121ddc0b08f41001d005600382fa8027002c0cf401180160052007c1d502d601bc0c7400d8016) (ReplayFast.packedGroup 0 0x1400180110001000e0c380018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24147 : (runProg 6 (evenMask 217) (s24147,get4 s24147 0) p24147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h87 h103 h108 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u112 (R u108 Z2274 108) 112) 124)
  have u106 := (R u124 (R u112 (R u108 Z2280 108) 112) 124)
  have u100 := (R u124 (R u112 (R u108 Z2285 108) 112) 124)
  have u76 := (R u124 (R u112 (R u108 Z2287 108) 112) 124)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24147 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4245 u62 62) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),Z5565,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1700 65),Z6622,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2866,Z7486,Z2866,Z2866⟩⟩,⟨⟨(R u78 Z262 78),(R Z4586 u106 106),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1234,(R Z5778 u106 106),Z1234,Z1234⟩,⟨(R u103 Z2024 103),Z6913,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z3040 121),Z7791,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z5136 u62 62),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1391,Z6078,Z1391,Z1391⟩,⟨Z2413,Z7126,Z2413,Z2413⟩,Z3498⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z5382 u107 107),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u15 Z1556 15),Z6358,(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨(R u124 Z2697 124),Z7297,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4355,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R Z5596 u62 62),Z1082,Z1082⟩,⟨(R Z1787 u39 39),Z6728,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2909 u128 128),Z7527,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4679,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1282,Z5824,Z1282,Z1282⟩,⟨(R u112 Z2076 112),Z6938,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u78 Z682 78),(R Z5192 u62 62),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u124 Z1435 124),Z6174,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u112 Z2495 112),Z7185,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3570⟩,⟨⟨Z885,(R Z5429 u62 62),Z885,Z885⟩,⟨(R u15 Z1572 15),Z6434,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u53 Z2736 53),Z7368,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4424,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1123,Z5642,Z1123,Z1123⟩,⟨(R u117 Z1905 117),Z6803,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2935 121),Z7649,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z387,(R Z4715 u62 62),Z387,Z387⟩,⟨Z1326,Z5954,Z1326,Z1326⟩,⟨Z2204,Z6997,Z2204,Z2204⟩,Z3325⟩,⟨⟨(R u78 Z699 78),(R Z5246 u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1496,Z6248,Z1496,Z1496⟩,⟨Z2582,Z7224,Z2582,Z2582⟩,Z3613⟩,⟨⟨Z916,(R (R Z5479 u62 62) u107 107),Z916,Z916⟩,⟨Z1614,Z6482,Z1614,Z1614⟩,⟨Z2753,Z7423,Z2753,Z2753⟩,Z3888⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4493,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1197,(R Z5696 u62 62),Z1197,Z1197⟩,⟨Z1945,Z6859,Z1945,Z1945⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7702,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z461 u14 14),(R Z5086 u62 62),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1358,Z6020,Z1358,Z1358⟩,⟨Z2345,Z7068,Z2345,Z2345⟩,Z3418⟩,⟨⟨(R u15 Z716 15),Z5326,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1533,Z6310,Z1533,Z1533⟩,⟨Z2649,Z7259,Z2649,Z2649⟩,Z3710⟩,⟨⟨Z970,Z5516,Z970,Z970⟩,⟨Z1635,Z6562,Z1635,Z1635⟩,⟨(R u117 Z2789 117),Z7453,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4173⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4252 u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),Z5576,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1724,Z6662,Z1724,Z1724⟩,⟨Z2878,Z7502,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z274 78),(R Z4607 u107 107),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1248 57),(R Z5785 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2028 103),Z6920,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7812,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u15 Z615 15),(R Z5157 u107 107),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1395,Z6110,Z1395,Z1395⟩,⟨(R u112 (R u103 Z2429 103) 112),Z7135,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,Z3527⟩,⟨⟨(R u112 Z804 112),(R Z5395 u62 62),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1560,Z6370,Z1560,Z1560⟩,⟨(R u124 Z2707 124),Z7303,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4364 u62 62),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,(R Z5613 u106 106),Z1093,Z1093⟩,⟨(R u4 Z1822 4),Z6755,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2917 57),Z7570,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4688 u62 62),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1300,(R Z5833 u62 62),Z1300,Z1300⟩,⟨(R u57 Z2095 57),Z6944,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3211⟩,⟨⟨(R u78 Z686 78),(R (R Z5220 u62 62) u87 87),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1450,Z6190,Z1450,Z1450⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7192,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3579⟩,⟨⟨Z894,(R Z5441 u62 62),Z894,Z894⟩,⟨Z1592,Z6453,Z1592,Z1592⟩,⟨(R u117 Z2740 117),Z7386,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4445,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1127,Z5649,Z1127,Z1127⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6825,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u121 Z2939 121),Z7661,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4720,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,Z5970,Z1331,Z1331⟩,⟨Z2295,Z7005,Z2295,Z2295⟩,Z3351⟩,⟨⟨(R u78 Z703 78),(R (R Z5276 u87 87) u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1500,Z6266,Z1500,Z1500⟩,⟨Z2599,Z7235,Z2599,Z2599⟩,Z3641⟩,⟨⟨Z935,Z5495,Z935,Z935⟩,⟨Z1618,Z6496,Z1618,Z1618⟩,⟨(R u53 Z2759 53),Z7430,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4124 u87 87)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4506 u62 62),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1219,Z5701,Z1219,Z1219⟩,⟨Z1972,Z6878,Z1972,Z1972⟩,⟨Z2999,Z7727,Z2999,Z2999⟩⟩,⟨⟨Z493,(R Z5100 u62 62),Z493,Z493⟩,⟨Z1367,Z6034,Z1367,Z1367⟩,⟨Z2353,Z7078,Z2353,Z2353⟩,Z3465⟩,⟨⟨(R u15 Z720 15),Z5340,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u78 Z1538 78),Z6318,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2661,Z7266,Z2661,Z2661⟩,Z3719⟩,⟨⟨(R u4 Z980 4),Z5528,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1643,Z6580,Z1643,Z1643⟩,⟨(R u53 Z2810 53),Z7459,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4181 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4300,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R Z5582 u62 62),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1744,Z6690,Z1744,Z1744⟩,⟨Z2895,Z7508,Z2895,Z2895⟩⟩,⟨⟨(R u15 Z295 15),Z4629,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u121 Z1268 121),(R Z5795 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2055 u39 39) u48 48),Z6924,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7840,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z5170 u62 62),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1420 u60 60),Z6128,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u112 (R u108 Z2481 108) 112),Z7173,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,Z3539⟩,⟨⟨Z833,Z5407,Z833,Z833⟩,⟨Z1564,Z6402,Z1564,Z1564⟩,⟨(R u53 Z2724 53),Z7337,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4406,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1101,(R (R Z5623 u62 62) u107 107),Z1101,Z1101⟩,⟨(R u4 Z1834 4),Z6761,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2927 57),Z7595,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4693,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1310,Z5856,Z1310,Z1310⟩,⟨(R (R Z2131 u106 106) u107 107),Z6973,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u78 Z690 78),(R (R Z5225 u87 87) u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1471,Z6210,Z1471,Z1471⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7198,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3586⟩,⟨⟨Z901,(R Z5452 u62 62),Z901,Z901⟩,⟨(R (R Z1603 u79 79) u87 87),Z6460,(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u117 Z2744 117),Z7401,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4455,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1146,(R Z5671 u106 106),Z1146,Z1146⟩,⟨Z1925,Z6833,Z1925,Z1925⟩,⟨(R u121 Z2943 121),Z7675,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4732 u62 62),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,Z5990,Z1338,Z1338⟩,⟨Z2319,Z7025,Z2319,Z2319⟩,Z3357⟩,⟨⟨(R u15 Z708 15),(R Z5302 u87 87),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1511,Z6284,Z1511,Z1511⟩,⟨Z2610,Z7244,Z2610,Z2610⟩,Z3675⟩,⟨⟨Z945,(R Z5501 u62 62),Z945,Z945⟩,⟨(R u64 Z1622 64),Z6518,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u117 Z2781 117),Z7435,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z4138⟩⟩,⟨⟨⟨Z225,Z4511,Z225,Z225⟩,⟨Z1224,(R (R Z5753 u106 106) u107 107),Z1224,Z1224⟩,⟨Z1976,Z6902,Z1976,Z1976⟩,⟨(R u57 Z3013 57),Z7746,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z517,Z5114,Z517,Z517⟩,⟨Z1373,Z6046,Z1373,Z1373⟩,⟨Z2382,Z7089,Z2382,Z2382⟩,Z3472⟩,⟨⟨(R u15 Z724 15),(R Z5350 u62 62),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u78 Z1542 78),Z6334,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2667,Z7279,Z2667,Z2667⟩,Z3737⟩,⟨⟨(R u4 Z987 4),(R Z5547 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1655 u128 128),Z6592,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u117 Z2833 117),Z7465,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4312,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1059 117),(R Z5589 u107 107),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z1764 u100 100) u106 106),Z6719,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2904,Z7518,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z339 4),Z4673,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),(R (R Z5809 u62 62) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6934,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z651 u79 79),Z5182,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u124 Z1427 124),Z6146,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z7179,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3563⟩,⟨⟨(R u65 Z849 65),Z5414,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1568,Z6414,Z1568,Z1568⟩,⟨(R u53 Z2729 53),Z7359,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4414 u62 62),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1114,(R Z5630 u62 62),Z1114,Z1114⟩,⟨(R u53 Z1888 53),Z6787,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2931 121),Z7633,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4706,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,(R Z5864 u62 62),Z1317,Z1317⟩,⟨(R Z2158 u44 44),Z6986,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u64 Z3273 64)⟩,⟨⟨(R u78 Z694 78),(R (R Z5233 u62 62) u87 87),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1479,Z6226,Z1479,Z1479⟩,⟨Z2576,Z7211,Z2576,Z2576⟩,Z3594⟩,⟨⟨Z911,(R Z5472 u106 106),Z911,Z911⟩,⟨Z1608,Z6472,Z1608,Z1608⟩,⟨(R u117 Z2749 117),Z7409,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4464 u62 62),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1182,(R Z5679 u107 107),Z1182,Z1182⟩,⟨Z1935,Z6845,Z1935,Z1935⟩,⟨(R u57 Z2955 57),Z7693,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z436,(R Z5072 u87 87),Z436,Z436⟩,⟨Z1346,Z6002,Z1346,Z1346⟩,⟨Z2328,Z7040,Z2328,Z2328⟩,Z3380⟩,⟨⟨(R u15 Z712 15),(R (R Z5308 u62 62) u87 87),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u78 Z1529 78),Z6302,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2634,Z7251,Z2634,Z2634⟩,Z3694⟩,⟨⟨(R Z966 u87 87),Z5509,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u64 Z1626 64),Z6538,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u117 Z2785 117),Z7442,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4157⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z4581 u62 62) u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1230 u87 87),(R Z5764 u106 106),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u103 Z2012 103),Z6907,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7764,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z5121,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1384,Z6060,Z1384,Z1384⟩,⟨(R u112 (R u78 Z2389 78) 112),Z7112,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3489⟩,⟨⟨(R u15 Z731 15),Z5362,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1548,Z6350,Z1548,Z1548⟩,⟨Z2679,Z7288,Z2679,Z2679⟩,Z3756⟩,⟨⟨(R u68 Z1002 68),(R (R Z5557 u62 62) u107 107),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u1 Z1663 1),Z6614,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7476,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R Z4233 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4246 u62 62) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),Z5572,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u65 Z1703 65),Z6630,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2867 64),Z7491,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4587 u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1235,(R (R Z5781 u62 62) u106 106),Z1235,Z1235⟩,⟨(R u103 Z2025 103),Z6914,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7800,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u4 Z560 4),Z5137,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1392,Z6086,Z1392,Z1392⟩,⟨(R u15 Z2414 15),Z7128,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3500⟩,⟨⟨(R u78 Z798 78),(R (R Z5388 u62 62) u107 107),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1557,Z6362,Z1557,Z1557⟩,⟨Z2699,Z7298,Z2699,Z2699⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4356,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,Z5597,Z1087,Z1087⟩,⟨(R Z1788 u39 39),Z6736,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2910 u128 128),Z7528,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4680,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,(R Z5826 u62 62),Z1288,Z1288⟩,⟨Z2083,Z6940,Z2083,Z2083⟩,(R Z3207 u128 128)⟩,⟨⟨(R u78 Z683 78),(R (R Z5206 u62 62) u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u124 Z1438 124),Z6178,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z7186,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3574⟩,⟨⟨Z887,Z5431,Z887,Z887⟩,⟨(R u15 Z1573 15),Z6442,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u117 Z2737 117),Z7373,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4429 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1124,(R Z5645 u62 62),Z1124,Z1124⟩,⟨(R u117 Z1907 117),Z6820,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2936 121),Z7652,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4716 u62 62),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,Z5958,Z1328,Z1328⟩,⟨Z2207,Z6998,Z2207,Z2207⟩,Z3331⟩,⟨⟨(R u78 Z700 78),(R (R Z5256 u62 62) u87 87),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1497,Z6254,Z1497,Z1497⟩,⟨Z2583,Z7229,Z2583,Z2583⟩,Z3614⟩,⟨⟨Z917,Z5482,Z917,Z917⟩,⟨(R u64 Z1615 64),Z6484,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u53 Z2754 53),Z7424,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3892⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4499,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1203,Z5697,Z1203,Z1203⟩,⟨Z1949,Z6860,Z1949,Z1949⟩,⟨(R u121 Z2977 121),Z7706,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z462 u14 14),Z5087,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1359,Z6022,Z1359,Z1359⟩,⟨Z2346,Z7071,Z2346,Z2346⟩,Z3420⟩,⟨⟨(R u15 Z717 15),(R Z5331 u107 107),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u78 Z1534 78),Z6312,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2658,Z7261,Z2658,Z2658⟩,Z3712⟩,⟨⟨(R u4 Z973 4),(R Z5519 u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1637,Z6564,Z1637,Z1637⟩,⟨Z2806,Z7455,Z2806,Z2806⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4262,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1018,Z5577,Z1018,Z1018⟩,⟨Z1729,Z6664,Z1729,Z1729⟩,⟨(R u64 Z2879 64),Z7503,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z277,(R (R Z4613 u62 62) u107 107),Z277,Z277⟩,⟨(R u57 Z1253 57),(R (R Z5788 u62 62) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u103 Z2029 103),Z6921,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7815,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z618,(R (R Z5163 u62 62) u107 107),Z618,Z618⟩,⟨Z1415,Z6114,Z1415,Z1415⟩,⟨(R u112 Z2430 112),Z7142,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3530⟩,⟨⟨Z811,Z5396,Z811,Z811⟩,⟨(R u15 Z1561 15),Z6378,(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨(R u124 Z2710 124),Z7304,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4368,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1098,(R (R Z5615 u62 62) u106 106),Z1098,Z1098⟩,⟨(R u4 Z1825 4),Z6756,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2918 57),Z7580,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4689,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,Z5834,Z1302,Z1302⟩,⟨(R u57 Z2100 57),Z6947,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u78 Z687 78),(R Z5221 u87 87),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1464,Z6194,Z1464,Z1464⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7193,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3582⟩,⟨⟨Z895,Z5442,Z895,Z895⟩,⟨(R (R Z1600 u79 79) u87 87),Z6454,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u117 Z2741 117),Z7392,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4446,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1128,(R Z5652 u62 62),Z1128,Z1128⟩,⟨(R u117 Z1914 117),Z6826,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2940 121),Z7663,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4729 u62 62),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,Z5974,Z1335,Z1335⟩,⟨Z2299,Z7006,Z2299,Z2299⟩,Z3352⟩,⟨⟨(R u78 Z704 78),(R (R (R Z5283 u62 62) u87 87) u107 107),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1501,Z6270,Z1501,Z1501⟩,⟨Z2607,Z7236,Z2607,Z2607⟩,Z3642⟩,⟨⟨Z938,(R Z5497 u62 62),Z938,Z938⟩,⟨(R u64 Z1619 64),Z6498,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u53 Z2760 53),Z7431,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4508 u62 62),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1221,(R Z5703 u62 62),Z1221,Z1221⟩,⟨Z1973,Z6884,Z1973,Z1973⟩,⟨(R u57 Z3010 57),Z7733,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z500 15),Z5101,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1368,Z6038,Z1368,Z1368⟩,⟨(R u112 Z2376 112),Z7082,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3467⟩,⟨⟨(R u15 Z721 15),(R Z5342 u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1539,Z6322,Z1539,Z1539⟩,⟨Z2663,Z7268,Z2663,Z2663⟩,Z3721⟩,⟨⟨(R u4 Z982 4),(R Z5530 u62 62),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1649,Z6586,Z1649,Z1649⟩,⟨(R u53 Z2817 53),Z7461,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4182 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4306 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),Z5583,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6694,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2897,Z7509,Z2897,Z2897⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4641 u62 62),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1270 121),(R (R Z5805 u62 62) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2056 u48 48),Z6926,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7849,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),Z5171,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1421,Z6130,Z1421,Z1421⟩,⟨(R u112 Z2482 112),Z7176,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3540⟩,⟨⟨(R u65 Z840 65),(R Z5410 u62 62),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u15 Z1565 15),Z6406,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u53 Z2725 53),Z7340,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4407,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1103,(R Z5624 u107 107),Z1103,Z1103⟩,⟨(R u4 Z1837 4),Z6775,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2928 57),Z7601,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4701 u62 62),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1313,(R Z5858 u62 62),Z1313,Z1313⟩,⟨Z2145,Z6976,Z2145,Z2145⟩,(R Z3259 u128 128)⟩,⟨⟨(R u78 Z691 78),(R (R Z5226 u87 87) u107 107),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1472,Z6218,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7199,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3589⟩,⟨⟨Z903,Z5453,Z903,Z903⟩,⟨(R (R Z1604 u79 79) u87 87),Z6462,(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u117 Z2745 117),Z7402,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4456,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1151,(R Z5675 u107 107),Z1151,Z1151⟩,⟨Z1928,Z6835,Z1928,Z1928⟩,⟨(R u121 Z2944 121),Z7683,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5060 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,Z5994,Z1339,Z1339⟩,⟨Z2320,Z7031,Z2320,Z2320⟩,Z3373⟩,⟨⟨(R u15 Z709 15),(R Z5303 u87 87),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R Z1523 u14 14) u62 62),Z6294,(R (R Z1523 u14 14) u62 62),(R (R Z1523 u14 14) u62 62)⟩,⟨Z2611,Z7245,Z2611,Z2611⟩,Z3677⟩,⟨⟨Z952,(R Z5504 u62 62),Z952,Z952⟩,⟨Z1623,Z6526,Z1623,Z1623⟩,⟨(R u117 Z2782 117),Z7438,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z4140⟩⟩,⟨⟨⟨Z228,(R Z4569 u106 106),Z228,Z228⟩,⟨Z1226,(R (R Z5757 u106 106) u107 107),Z1226,Z1226⟩,⟨(R u103 Z2005 103),Z6904,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u57 Z3014 57),Z7755,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5115,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1374,Z6048,Z1374,Z1374⟩,⟨(R u78 Z2383 78),Z7091,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3475⟩,⟨⟨(R u15 Z725 15),Z5351,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u78 Z1543 78),Z6338,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2669,Z7280,Z2669,Z2669⟩,Z3738⟩,⟨⟨(R u4 Z989 4),(R (R Z5549 u62 62) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1656 u128 128),Z6594,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u117 Z2834 117),Z7468,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4349,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),Z5590,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1765,Z6721,Z1765,Z1765⟩,⟨(R Z2906 u128 128),Z7522,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),Z4674,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),(R (R Z5812 u62 62) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 (R u103 Z2065 103) 112),Z6935,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z679 78),Z5186,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u124 Z1429 124),Z6154,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u112 Z2489 112),Z7180,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3566⟩,⟨⟨Z859,(R Z5417 u62 62),Z859,Z859⟩,⟨(R u15 Z1569 15),Z6418,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u53 Z2731 53),Z7364,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4416 u62 62),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1115,Z5631,Z1115,Z1115⟩,⟨(R u53 Z1891 53),Z6789,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2932 121),Z7634,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4708,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1320,Z5865,Z1320,Z1320⟩,⟨(R Z2160 u44 44),Z6990,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u64 (R (R Z3289 u48 48) u60 60) 64)⟩,⟨⟨(R u78 Z695 78),(R Z5234 u87 87),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1485,Z6234,Z1485,Z1485⟩,⟨Z2579,Z7212,Z2579,Z2579⟩,Z3595⟩,⟨⟨Z913,(R Z5475 u107 107),Z913,Z913⟩,⟨Z1611,Z6477,Z1611,Z1611⟩,⟨(R u117 Z2750 117),Z7415,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4466,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1184,Z5683,Z1184,Z1184⟩,⟨Z1937,Z6846,Z1937,Z1937⟩,⟨(R u57 Z2956 57),Z7694,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z440,Z5076,Z440,Z440⟩,⟨Z1347,Z6006,Z1347,Z1347⟩,⟨Z2334,Z7042,Z2334,Z2334⟩,Z3412⟩,⟨⟨(R u15 Z713 15),(R Z5309 u87 87),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1530,Z6304,Z1530,Z1530⟩,⟨Z2635,Z7253,Z2635,Z2635⟩,Z3696⟩,⟨⟨Z967,(R Z5511 u106 106),Z967,Z967⟩,⟨Z1627,Z6542,Z1627,Z1627⟩,⟨(R u117 Z2786 117),Z7444,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4165⟩⟩,⟨⟨⟨Z251,(R (R Z4582 u62 62) u106 106),Z251,Z251⟩,⟨(R Z1231 u87 87),(R (R Z5766 u62 62) u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u103 Z2016 103),Z6908,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7772,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5125 u62 62),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1388,Z6062,Z1388,Z1388⟩,⟨(R u112 (R u78 Z2390 78) 112),Z7116,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3491⟩,⟨⟨Z758,(R Z5376 u106 106),Z758,Z758⟩,⟨Z1553,Z6351,Z1553,Z1553⟩,⟨(R Z2692 u60 60),Z7290,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3763⟩,⟨⟨(R u68 Z1004 68),Z5561,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1689 65),Z6616,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7477,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,(R Z4238 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4248 u62 62) u87 87),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1013 68),Z5573,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1712,Z6638,Z1712,Z1712⟩,⟨(R u64 Z2876 64),Z7492,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4588 u106 106),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1239 57),(R Z5782 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2026 103),Z6915,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7805,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5155 u62 62) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1393,Z6092,Z1393,Z1393⟩,⟨(R u15 Z2417 15),Z7131,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3501⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z5389 u107 107),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1558,Z6366,Z1558,Z1558⟩,⟨(R u124 Z2701 124),Z7299,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4361 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z5609 u106 106),Z1088,Z1088⟩,⟨(R u103 Z1803 103),Z6738,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2911 u128 128),Z7529,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4685 u62 62),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1294,Z5827,Z1294,Z1294⟩,⟨(R u57 Z2086 57),Z6942,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u78 Z684 78),(R Z5216 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1441 u76 76),Z6182,(R Z1441 u76 76),(R Z1441 u76 76)⟩,⟨(R (R u112 Z2504 112) u128 128),Z7190,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3575⟩,⟨⟨Z891,Z5437,Z891,Z891⟩,⟨Z1580,Z6450,Z1580,Z1580⟩,⟨(R u117 Z2738 117),Z7384,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4430 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1125,Z5646,Z1125,Z1125⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6821,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u121 Z2937 121),Z7656,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4718,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,Z5962,Z1329,Z1329⟩,⟨(R Z2210 u44 44),Z7001,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3337⟩,⟨⟨(R u78 Z701 78),(R Z5257 u87 87),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1498,Z6260,Z1498,Z1498⟩,⟨Z2585,Z7232,Z2585,Z2585⟩,Z3620⟩,⟨⟨Z924,Z5484,Z924,Z924⟩,⟨(R u64 Z1616 64),Z6486,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u53 Z2756 53),Z7425,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3954⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4500,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1205,Z5698,Z1205,Z1205⟩,⟨Z1963,Z6871,Z1963,Z1963⟩,⟨(R u121 Z2979 121),Z7708,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z472 78),Z5089,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1363,Z6030,Z1363,Z1363⟩,⟨Z2347,Z7072,Z2347,Z2347⟩,Z3424⟩,⟨⟨(R u15 Z718 15),(R Z5338 u62 62),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u78 Z1536 78),Z6314,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2659,Z7262,Z2659,Z2659⟩,Z3713⟩,⟨⟨(R u4 Z976 4),Z5520,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1638,Z6570,Z1638,Z1638⟩,⟨(R u53 Z2807 53),Z7457,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4175⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4293,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5579 u62 62),Z1023,Z1023⟩,⟨Z1734,Z6666,Z1734,Z1734⟩,⟨Z2882,Z7504,Z2882,Z2882⟩⟩,⟨⟨Z281,(R (R Z4615 u62 62) u107 107),Z281,Z281⟩,⟨(R u57 Z1254 57),(R Z5792 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,Z6922,Z2030,Z2030⟩,⟨(R (R u124 Z3100 124) u128 128),Z7837,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z619,(R Z5164 u107 107),Z619,Z619⟩,⟨(R Z1417 u60 60),Z6122,(R Z1417 u60 60),(R Z1417 u60 60)⟩,⟨(R u112 (R u103 Z2435 103) 112),Z7161,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,Z3531⟩,⟨⟨(R u1 Z814 1),Z5404,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1562,Z6386,Z1562,Z1562⟩,⟨(R Z2715 u100 100),Z7305,(R Z2715 u100 100),(R Z2715 u100 100)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4398,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1099,(R Z5616 u106 106),Z1099,Z1099⟩,⟨(R u4 Z1828 4),Z6758,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2920 57),Z7584,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4690,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1305,(R Z5837 u62 62),Z1305,Z1305⟩,⟨(R u121 Z2126 121),Z6949,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3237⟩,⟨⟨(R u78 Z688 78),(R Z5222 u87 87),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1469,Z6202,Z1469,Z1469⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7194,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3583⟩,⟨⟨Z897,Z5448,Z897,Z897⟩,⟨(R Z1601 u87 87),Z6456,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u117 Z2742 117),Z7398,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4449,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1134,(R Z5668 u106 106),Z1134,Z1134⟩,⟨(R u117 Z1917 117),Z6827,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2941 121),Z7665,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4730 u62 62),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,Z5978,Z1336,Z1336⟩,⟨Z2316,Z7010,Z2316,Z2316⟩,Z3353⟩,⟨⟨(R u15 Z706 15),(R (R Z5290 u62 62) u87 87),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1502,Z6272,Z1502,Z1502⟩,⟨Z2608,Z7238,Z2608,Z2608⟩,Z3651⟩,⟨⟨Z941,Z5498,Z941,Z941⟩,⟨Z1620,Z6500,Z1620,Z1620⟩,⟨(R u53 Z2763 53),Z7432,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4128⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4509,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1222,Z5704,Z1222,Z1222⟩,⟨Z1974,Z6892,Z1974,Z1974⟩,⟨(R u57 Z3011 57),Z7735,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z506 15),Z5110,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1370,Z6040,Z1370,Z1370⟩,⟨(R u112 Z2377 112),Z7083,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3470⟩,⟨⟨(R u15 Z722 15),Z5344,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u78 Z1540 78),Z6326,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2665,Z7269,Z2665,Z2665⟩,Z3733⟩,⟨⟨(R u4 Z984 4),Z5531,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1653,Z6588,Z1653,Z1653⟩,⟨(R u53 Z2819 53),Z7462,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4184 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4308 u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),(R Z5586 u62 62),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6716,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2898,Z7514,Z2898,Z2898⟩⟩,⟨⟨Z334,(R Z4642 u62 62),Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z5806 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6928,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z634 78),Z5179,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1422,Z6138,Z1422,Z1422⟩,⟨(R u112 Z2484 112),Z7177,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3548⟩,⟨⟨(R u65 Z843 65),Z5411,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1566,Z6410,Z1566,Z1566⟩,⟨(R u53 Z2726 53),Z7341,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4408,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1104,Z5626,Z1104,Z1104⟩,⟨Z1871,Z6784,Z1871,Z1871⟩,⟨(R u57 Z2929 57),Z7602,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4702 u62 62),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1315,Z5859,Z1315,Z1315⟩,⟨Z2154,Z6979,Z2154,Z2154⟩,(R Z3260 u128 128)⟩,⟨⟨(R u78 Z692 78),(R Z5227 u87 87),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1473,Z6222,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7200,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3591⟩,⟨⟨Z905,(R Z5469 u106 106),Z905,Z905⟩,⟨(R (R Z1605 u79 79) u87 87),Z6463,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u117 Z2747 117),Z7403,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4461 u62 62),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1153,(R Z5676 u107 107),Z1153,Z1153⟩,⟨Z1931,Z6839,Z1931,Z1931⟩,⟨(R u121 Z2945 121),Z7685,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5063 u87 87) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,Z5996,Z1340,Z1340⟩,⟨Z2321,Z7034,Z2321,Z2321⟩,Z3375⟩,⟨⟨(R u15 Z710 15),(R (R Z5305 u62 62) u87 87),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1527,Z6298,Z1527,Z1527⟩,⟨Z2622,Z7246,Z2622,Z2622⟩,Z3690⟩,⟨⟨Z958,Z5505,Z958,Z958⟩,⟨(R u64 Z1624 64),Z6534,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u117 Z2783 117),Z7440,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z4141⟩⟩,⟨⟨⟨Z238,(R Z4573 u106 106),Z238,Z238⟩,⟨Z1228,(R (R (R Z5759 u62 62) u106 106) u107 107),Z1228,Z1228⟩,⟨(R u103 Z2008 103),Z6905,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z3015 57),Z7757,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z5117 u106 106),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1375,Z6050,Z1375,Z1375⟩,⟨(R u78 Z2384 78),Z7107,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3477⟩,⟨⟨(R u15 Z728 15),Z5359,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u78 Z1545 78),Z6340,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2670,Z7281,Z2670,Z2670⟩,Z3739⟩,⟨⟨(R u4 Z990 4),(R Z5550 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1657 u128 128),Z6602,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7472,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,(R Z4202 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4353,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),Z5592,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1773,Z6722,Z1773,Z1773⟩,⟨(R Z2907 u128 128),Z7523,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z4677,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z5813 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2070 112),Z6936,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z680 78),(R Z5188 u62 62),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1431,Z6162,Z1431,Z1431⟩,⟨(R u112 (R u108 Z2491 108) 112),Z7182,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3568⟩,⟨⟨Z864,Z5418,Z864,Z864⟩,⟨(R u15 Z1570 15),Z6422,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u53 Z2732 53),Z7366,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4420,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1116,Z5639,Z1116,Z1116⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6790,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u121 Z2933 121),Z7640,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4713 u62 62),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1322,(R Z5868 u62 62),Z1322,Z1322⟩,⟨Z2161,Z6992,Z2161,Z2161⟩,Z3317⟩,⟨⟨(R u78 Z696 78),(R (R Z5237 u87 87) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1487,Z6236,Z1487,Z1487⟩,⟨Z2580,Z7216,Z2580,Z2580⟩,Z3596⟩,⟨⟨Z914,(R Z5476 u107 107),Z914,Z914⟩,⟨Z1612,Z6478,Z1612,Z1612⟩,⟨(R u117 Z2751 117),Z7417,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3885⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),Z4468,(R (R (R u68 Z174 68) u76 76) u100 100),(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨Z1186,(R Z5685 u62 62),Z1186,Z1186⟩,⟨Z1939,Z6848,Z1939,Z1939⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7695,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z450,(R Z5078 u106 106),Z450,Z450⟩,⟨Z1348,Z6014,Z1348,Z1348⟩,⟨Z2342,Z7044,Z2342,Z2342⟩,Z3413⟩,⟨⟨(R u15 Z714 15),(R (R Z5312 u62 62) u87 87),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1531,Z6306,Z1531,Z1531⟩,⟨Z2639,Z7254,Z2639,Z2639⟩,Z3707⟩,⟨⟨(R Z968 u87 87),Z5513,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1633,Z6544,Z1633,Z1633⟩,⟨(R u117 Z2787 117),Z7449,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z4167⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z4584 u62 62) u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1232 u87 87),(R Z5767 u106 106),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u103 Z2021 103),Z6909,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z3036 121),Z7773,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z551 4),Z5126,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1389,Z6066,Z1389,Z1389⟩,⟨(R u78 Z2394 78),Z7122,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3493⟩,⟨⟨(R u15 Z764 15),(R (R Z5380 u62 62) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1554,Z6353,Z1554,Z1554⟩,⟨Z2693,Z7295,Z2693,Z2693⟩,Z3775⟩,⟨⟨(R u68 Z1006 68),Z5562,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1692 65),Z6618,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2859,Z7483,Z2859,Z2859⟩,(R Z4239 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4250 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R Z5575 u62 62),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1720,Z6646,Z1720,Z1720⟩,⟨(R u64 Z2877 64),Z7493,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4589 u107 107),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1242 57),(R (R Z5784 u62 62) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2027 103),Z6917,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7806,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z599,(R Z5156 u106 106),Z599,Z599⟩,⟨Z1394,Z6102,Z1394,Z1394⟩,⟨(R u15 Z2420 15),Z7133,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3505⟩,⟨⟨(R u112 (R u78 Z800 78) 112),Z5393,(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨(R u15 Z1559 15),Z6368,(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨(R u124 Z2703 124),Z7301,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4362 u62 62),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1090,(R Z5611 u106 106),Z1090,Z1090⟩,⟨(R (R Z1815 u100 100) u107 107),Z6754,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2914 57),Z7561,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4686 u62 62),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1299,(R Z5830 u62 62),Z1299,Z1299⟩,⟨(R u57 Z2089 57),Z6943,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3209⟩,⟨⟨(R u78 Z685 78),(R Z5218 u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1447,Z6186,Z1447,Z1447⟩,⟨Z2507,Z7191,Z2507,Z2507⟩,Z3577⟩,⟨⟨Z892,Z5439,Z892,Z892⟩,⟨Z1586,Z6452,Z1586,Z1586⟩,⟨(R u117 Z2739 117),Z7385,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4432 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1126,(R Z5648 u62 62),Z1126,Z1126⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6823,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u121 Z2938 121),Z7657,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4719,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1330,Z5966,Z1330,Z1330⟩,⟨(R Z2212 u44 44),Z7003,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3341⟩,⟨⟨(R u78 Z702 78),(R (R (R Z5275 u62 62) u87 87) u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1499,Z6262,Z1499,Z1499⟩,⟨Z2598,Z7234,Z2598,Z2598⟩,Z3635⟩,⟨⟨Z930,(R Z5486 u62 62),Z930,Z930⟩,⟨Z1617,Z6494,Z1617,Z1617⟩,⟨(R u53 Z2757 53),Z7428,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z3966 u62 62)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4505 u62 62),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1208,(R Z5700 u62 62),Z1208,Z1208⟩,⟨Z1971,Z6872,Z1971,Z1971⟩,⟨(R u121 Z2981 121),Z7719,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z5098,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1364,Z6032,Z1364,Z1364⟩,⟨Z2348,Z7073,Z2348,Z2348⟩,Z3462⟩,⟨⟨(R u15 Z719 15),Z5339,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1537,Z6316,Z1537,Z1537⟩,⟨Z2660,Z7263,Z2660,Z2660⟩,Z3715⟩,⟨⟨(R u4 Z978 4),Z5527,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1640,Z6578,Z1640,Z1640⟩,⟨(R u53 Z2808 53),Z7458,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4298,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),Z5580,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1735,Z6668,Z1735,Z1735⟩,⟨Z2892,Z7506,Z2892,Z2892⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4616 u62 62) u107 107),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1265 121),(R (R Z5794 u62 62) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2052 u39 39) u48 48),Z6923,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨Z3105,Z7838,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z631 78),Z5168,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1419 u60 60),Z6126,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R u103 Z2441 103),Z7167,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3534⟩,⟨⟨(R u1 Z817 1),(R Z5406 u62 62),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u15 Z1563 15),Z6394,(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R u53 Z2721 53),Z7334,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4400,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1100,(R Z5617 u107 107),Z1100,Z1100⟩,⟨(R u4 Z1831 4),Z6760,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2922 57),Z7589,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4692,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1309,(R Z5855 u62 62),Z1309,Z1309⟩,⟨(R u121 Z2128 121),Z6972,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3256⟩,⟨⟨(R u78 Z689 78),(R Z5223 u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1470,Z6206,Z1470,Z1470⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7196,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3585⟩,⟨⟨Z899,Z5450,Z899,Z899⟩,⟨(R Z1602 u79 79),Z6458,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u117 Z2743 117),Z7400,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4454,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,(R (R Z5670 u62 62) u106 106),Z1135,Z1135⟩,⟨Z1924,Z6831,Z1924,Z1924⟩,⟨(R u121 Z2942 121),Z7674,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4731 u62 62),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,Z5982,Z1337,Z1337⟩,⟨Z2318,Z7023,Z2318,Z2318⟩,Z3355⟩,⟨⟨(R u15 Z707 15),(R (R Z5301 u62 62) u87 87),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1505,Z6278,Z1505,Z1505⟩,⟨Z2609,Z7242,Z2609,Z2609⟩,Z3674⟩,⟨⟨Z942,Z5499,Z942,Z942⟩,⟨(R u64 Z1621 64),Z6502,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u117 Z2780 117),Z7434,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z4137⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4510,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1223,(R Z5707 u62 62),Z1223,Z1223⟩,⟨Z1975,Z6901,Z1975,Z1975⟩,⟨(R u57 Z3012 57),Z7737,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z5113 u62 62),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1372,Z6042,Z1372,Z1372⟩,⟨(R u112 (R u78 Z2378 78) 112),Z7085,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3471⟩,⟨⟨(R u15 Z723 15),Z5346,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1541,Z6328,Z1541,Z1541⟩,⟨Z2666,Z7275,Z2666,Z2666⟩,Z3735⟩,⟨⟨(R u4 Z986 4),(R Z5546 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1654 u128 128),Z6589,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u53 Z2821 53),Z7464,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4310,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),(R Z5588 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1763 u106 106),Z6717,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2901,Z7516,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z335 4),(R Z4644 u62 62),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1274 121),(R Z5807 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u103 Z2059 103),Z6929,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z635 78),(R Z5181 u62 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u124 Z1424 124),Z6142,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u112 (R u108 Z2485 108) 112),Z7178,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3550⟩,⟨⟨(R u65 Z845 65),(R Z5413 u62 62),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u15 Z1567 15),Z6412,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u53 Z2728 53),Z7349,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4413 u62 62),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1113,Z5628,Z1113,Z1113⟩,⟨(R u53 Z1879 53),Z6785,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2930 121),Z7627,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4704 u62 62),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R Z5862 u62 62),Z1316,Z1316⟩,⟨(R Z2157 u44 44),Z6982,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3263⟩,⟨⟨(R u78 Z693 78),(R Z5231 u87 87),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1476,Z6224,Z1476,Z1476⟩,⟨Z2560,Z7202,Z2560,Z2560⟩,Z3593⟩,⟨⟨Z908,(R (R Z5471 u62 62) u106 106),Z908,Z908⟩,⟨Z1606,Z6470,Z1606,Z1606⟩,⟨(R u117 Z2748 117),Z7407,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4462 u62 62),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,(R (R Z5678 u62 62) u107 107),Z1155,Z1155⟩,⟨Z1933,Z6842,Z1933,Z1933⟩,⟨(R u57 Z2954 57),Z7691,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5071 u62 62) u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z5998,Z1341,Z1341⟩,⟨Z2322,Z7038,Z2322,Z2322⟩,Z3376⟩,⟨⟨(R u15 Z711 15),(R Z5306 u87 87),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1528,Z6301,Z1528,Z1528⟩,⟨Z2623,Z7248,Z2623,Z2623⟩,Z3691⟩,⟨⟨(R Z964 u87 87),(R Z5508 u62 62),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u64 Z1625 64),Z6536,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u117 Z2784 117),Z7441,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4143⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z4576 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1229 u87 87),(R (R Z5760 u106 106) u107 107),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u103 Z2010 103),Z6906,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7763,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z5119,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1377,Z6054,Z1377,Z1377⟩,⟨(R u112 Z2388 112),Z7108,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3481⟩,⟨⟨(R u15 Z729 15),(R Z5361 u62 62),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u78 Z1546 78),Z6342,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2678,Z7287,Z2678,Z2678⟩,Z3741⟩,⟨⟨(R u68 Z999 68),(R Z5554 u107 107),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1658 u128 128),Z6606,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u117 Z2843 117),Z7475,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4204 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4354,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5594,Z1076,Z1076⟩,⟨Z1779,Z6725,Z1779,Z1779⟩,⟨Z2908,Z7525,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z345 4),Z4678,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R (R Z5816 u62 62) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2071 112),Z6937,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u78 Z681 78),Z5189,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u124 Z1433 124),Z6170,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u112 (R u108 Z2493 108) 112),Z7184,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3569⟩,⟨⟨Z882,Z5427,Z882,Z882⟩,⟨Z1571,Z6426,Z1571,Z1571⟩,⟨(R u53 Z2735 53),Z7367,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4422,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1119,(R Z5641 u62 62),Z1119,Z1119⟩,⟨(R u117 Z1903 117),Z6797,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2934 121),Z7643,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z384,(R Z4714 u62 62),Z384,Z384⟩,⟨Z1325,(R Z5871 u62 62),Z1325,Z1325⟩,⟨(R Z2162 u44 44),Z6995,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3321⟩,⟨⟨(R u78 Z698 78),(R (R Z5245 u62 62) u87 87),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1495,Z6246,Z1495,Z1495⟩,⟨Z2581,Z7223,Z2581,Z2581⟩,Z3599⟩,⟨⟨Z915,(R Z5477 u107 107),Z915,Z915⟩,⟨(R u64 Z1613 64),Z6481,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u117 Z2752 117),Z7421,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3886⟩⟩,⟨⟨⟨Z175,Z4491,Z175,Z175⟩,⟨Z1191,Z5694,Z1191,Z1191⟩,⟨Z1942,Z6852,Z1942,Z1942⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7701,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z456,Z5080,Z456,Z456⟩,⟨Z1349,Z6018,Z1349,Z1349⟩,⟨Z2344,Z7049,Z2344,Z2344⟩,Z3417⟩,⟨⟨(R u15 Z715 15),(R Z5325 u62 62),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u78 Z1532 78),Z6308,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2646,Z7257,Z2646,Z2646⟩,Z3708⟩,⟨⟨(R Z969 u87 87),Z5515,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1634,Z6546,Z1634,Z1634⟩,⟨(R u117 Z2788 117),Z7450,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4169⟩⟩,⟨⟨⟨(R u78 Z256 78),(R Z4585 u106 106),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1233 u87 87),(R (R Z5777 u62 62) u106 106),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u103 Z2022 103),Z6911,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z3038 121),Z7783,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z554 4),Z5134,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1390,Z6070,Z1390,Z1390⟩,⟨Z2401,Z7124,Z2401,Z2401⟩,Z3496⟩,⟨⟨(R u15 Z766 15),(R Z5381 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1555,Z6354,Z1555,Z1555⟩,⟨(R u124 Z2694 124),Z7296,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3778⟩,⟨⟨(R u68 Z1008 68),(R Z5564 u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1694 65),Z6620,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2865,Z7484,Z2865,Z2865⟩,(R Z4240 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24147 ok24147)
