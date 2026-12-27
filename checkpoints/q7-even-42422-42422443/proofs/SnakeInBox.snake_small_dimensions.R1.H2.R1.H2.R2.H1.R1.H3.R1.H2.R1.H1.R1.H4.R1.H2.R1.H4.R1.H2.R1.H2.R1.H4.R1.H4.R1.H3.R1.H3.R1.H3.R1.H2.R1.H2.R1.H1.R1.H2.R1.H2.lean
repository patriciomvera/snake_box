import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s10837 : Store4 := (node (node (node (node (node (lf 548869) (lf 100949364644899552838074382) (lf 16107217008) (lf 12617973936)) (node (lf 9731956877) (lf 8523604055) (lf 15302656100) (lf 9731956877)) (node (lf 15637881001) (lf 16175194287) (lf 9298240003512342544486) (lf 15637881001)) (node (lf 1414197357163462698) (lf 1024121) (lf 1022435873809694758) (lf 1414197357163462698))) (node (node (lf 172037) (lf 14832836805) (lf 1135009369605242938) (lf 172037)) (node (lf 810731505810817156) (lf 8707908163813707907236) (lf 139654889193596) (lf 810731505810817156)) (node (lf 8707655931444491223180) (lf 2007219) (lf 1022408384407977998) (lf 8707655931444491223180)) (node (lf 140200551833775) (lf 3473719) (lf 124809066823768) (lf 140200551833775))) (node (node (lf 1384583) (lf 103367511432038389123694614) (lf 131952938975276) (lf 1384583)) (node (lf 119857170497674) (lf 1049465172316979368) (lf 1035951072080609338) (lf 119857170497674)) (node (lf 3959857203) (lf 2023543) (lf 1022407285433204758) (lf 3959857203)) (node (lf 5436416071) (lf 3490135) (lf 1044959922616074328) (lf 5436416071))) (node (node (lf 13624254603) (lf 1126020867820175514) (lf 138550948364346) (lf 13624254603)) (node (lf 1368103) (lf 7315497005) (lf 1135030265225117774) (lf 1368103)) (node (lf 1396180759362191382) (lf 2056379) (lf 1044959918455324698) (lf 1396180759362191382)) (node (lf 13893214411) (lf 3424627) (lf 855768601662275606) (lf 13893214411)))) (node (node (node (lf 1335429) (lf 130855776862350) (lf 1106040) (lf 1335429)) (node (lf 1543675923) (lf 1843420) (lf 16913268860) (lf 1543675923)) (node (lf 11745468587) (lf 1974385) (lf 1144052852273938552) (lf 11745468587)) (node (lf 9224227824150620029098) (lf 3211529) (lf 127558583976040) (lf 9224227824150620029098))) (node (node (lf 1351813) (lf 1098999269854691524) (lf 1135024762768031830) (lf 1351813)) (node (lf 963870386017198214) (lf 108203214782563297027211302) (lf 1135030263077634094) (lf 963870386017198214)) (node (lf 11142328842320922066958) (lf 2056419) (lf 1022435872199081998) (lf 11142328842320922066958)) (node (lf 13356277955) (lf 3440955) (lf 1044959921273897028) (lf 13356277955))) (node (node (lf 1384581) (lf 1777753) (lf 131953073193006) (lf 1384581)) (node (lf 221199) (lf 1958125) (lf 9298239979323086733370) (lf 221199)) (node (lf 12148170915) (lf 7986798647) (lf 1022424877619511318) (lf 12148170915)) (node (lf 5973352521) (lf 3342681) (lf 828744804337893390) (lf 5973352521))) (node (node (lf 13624369291) (lf 68725718605901) (lf 13691191372) (lf 13624369291)) (node (lf 8486322021408760414342) (lf 16175177901) (lf 9298239994716249522262) (lf 8486322021408760414342)) (node (lf 105015777091735) (lf 1139548161054572732) (lf 124807321780260) (lf 105015777091735)) (node (lf 14698504387) (lf 3449251) (lf 104465953898518) (lf 14698504387)))) (node (node (node (lf 1204363) (lf 6107619411) (lf 1135001673023848492) (lf 1204363)) (node (lf 10403111059) (lf 843875) (lf 131956831289446) (lf 10403111059)) (node (lf 12550758563) (lf 132507124990128) (lf 1022424876948422668) (lf 12550758563)) (node (lf 139100906021045) (lf 3195149) (lf 15235219536) (lf 139100906021045))) (node (node (lf 581639) (lf 1098999269451923604) (lf 1135032459349426276) (lf 581639)) (node (lf 14563877015) (lf 62129454243941) (lf 9298122882434240004148) (lf 14563877015)) (node (lf 8781505959783715651726) (lf 8121131109) (lf 124806918995988) (lf 8781505959783715651726)) (node (lf 15369609413) (lf 3350935) (lf 124807858077766) (lf 15369609413))) (node (node (lf 1646737) (lf 15101272265) (lf 131953475846196) (lf 1646737)) (node (lf 778255) (lf 1958115) (lf 963882478497087564) (lf 778255)) (node (lf 103916265447573) (lf 17114783927) (lf 1044959918186889238) (lf 103916265447573)) (node (lf 14564270279) (lf 3195229) (lf 828747003361181710) (lf 14564270279))) (node (node (lf 918813498284261508) (lf 139103322218715) (lf 15034138710) (lf 918813498284261508)) (node (lf 7046766629) (lf 16980484269) (lf 1135039062526099568) (lf 7046766629)) (node (lf 101717107974313) (lf 1148555360443678910) (lf 1022438072698765348) (lf 101717107974313)) (node (lf 121509793849485) (lf 12080701492) (lf 891795195900248086) (lf 121509793849485)))) (node (node (node (lf 1597587) (lf 14698569923) (lf 1135006071070359604) (lf 1597587)) (node (lf 7748434236364146507923) (lf 1859747) (lf 138554572243056) (lf 7748434236364146507923)) (node (lf 97318390243469) (lf 111830139851395718072385586) (lf 1044959917515800588) (lf 97318390243469)) (node (lf 138551150198964) (lf 3424565) (lf 127558584041576) (lf 138551150198964))) (node (node (lf 1630343) (lf 52232775720983) (lf 138547391594616) (lf 1630343)) (node (lf 972878684850667668) (lf 132506789404901) (lf 1135030263614505014) (lf 972878684850667668)) (node (lf 797232803100295312) (lf 2072821) (lf 1022435872601735188) (lf 797232803100295312)) (node (lf 8486430125394151096454) (lf 3244369) (lf 15234482256) (lf 8486430125394151096454))) (node (node (lf 7379454317793767374980) (lf 104576584825608357357961242) (lf 138550679928886) (lf 7379454317793767374980)) (node (lf 99517413499043) (lf 1859755) (lf 1035940072535146572) (lf 99517413499043)) (node (lf 9002839869819446395028) (lf 1007675) (lf 1022424877887946778) (lf 9002839869819446395028)) (node (lf 15638143177) (lf 3391851) (lf 103363623239694) (lf 15638143177))) (node (node (lf 927820697673220230) (lf 16980353229) (lf 15034171482) (lf 927820697673220230)) (node (lf 12416524453) (lf 7449731119) (lf 1144052858850623612) (lf 12416524453)) (node (lf 101717040857240) (lf 8523849849) (lf 124807321796646) (lf 101717040857240)) (node (lf 1062970472097464460) (lf 1835141) (lf 828753601907441700) (lf 1062970472097464460))))) (node (node (node (node (lf 155659) (lf 130855776895174) (lf 16107233392) (lf 11811930192)) (node (lf 11879456911) (lf 8523604047) (lf 15436873830) (lf 11879456911)) (node (lf 3154485291) (lf 17114718439) (lf 1135033558257041510) (lf 3154485291)) (node (lf 1414197357163462682) (lf 1024113) (lf 1044959919260631078) (lf 1414197357163462682))) (node (node (lf 303109) (lf 14832836757) (lf 1135019265209892940) (lf 303109)) (node (lf 5838921751) (lf 9003074083391570215076) (lf 9298122878036193493036) (lf 5838921751)) (node (lf 8707709976289488486540) (lf 2023651) (lf 124806918946830) (lf 8707709976289488486540)) (node (lf 105015844192430) (lf 3506487) (lf 127558584090728) (lf 105015844192430))) (node (node (lf 1646727) (lf 119311441649815) (lf 11543707692) (lf 1646727)) (node (lf 119859250946194) (lf 1080992019110232232) (lf 8855473085556978401338) (lf 119859250946194)) (node (lf 3959873587) (lf 8121147479) (lf 1022408384944848918) (lf 3959873587)) (node (lf 5973286983) (lf 3211609) (lf 1044959922884509788) (lf 5973286983))) (node (node (lf 10403045515) (lf 9224362949183415074970) (lf 15034056780) (lf 10403045515)) (node (lf 56628540203047) (lf 16175177957) (lf 9298239990318203011150) (lf 56628540203047)) (node (lf 11437512780695877238806) (lf 2072701) (lf 1022408385884373028) (lf 11437512780695877238806)) (node (lf 14698520779) (lf 3539315) (lf 693636812295585814) (lf 14698520779)))) (node (node (node (lf 1138823) (lf 62127843434573) (lf 16912539772) (lf 1138823)) (node (lf 1812111379) (lf 1843416) (lf 17047486590) (lf 1812111379)) (node (lf 11611234467) (lf 7584161873) (lf 1022398488668962828) (lf 11611234467)) (node (lf 9224218816401005428890) (lf 3227913) (lf 15235252408) (lf 9224218816401005428890))) (node (node (lf 1613957) (lf 990910679371776148) (lf 1135026961791287386) (lf 1613957)) (node (lf 963870385950048390) (lf 9076870068535266394310) (lf 9298239972726016966702) (lf 963870385950048390)) (node (lf 105015240155279) (lf 1859795) (lf 1044959917650018318) (lf 105015240155279)) (node (lf 14161633475) (lf 3473723) (lf 124807857963078) (lf 14161633475))) (node (node (lf 1646725) (lf 189121973370952) (lf 11677925422) (lf 1646725)) (node (lf 778267) (lf 1941731) (lf 1135009369001230394) (lf 778267)) (node (lf 12550824099) (lf 7986667575) (lf 1022425977131155478) (lf 12550824099)) (node (lf 7047094345) (lf 3440987) (lf 846759202847375374) (lf 7047094345))) (node (node (lf 1206988890263601156) (lf 191323345494092) (lf 15034073166) (lf 1206988890263601156)) (node (lf 1384489) (lf 16980484325) (lf 1135024762164019286) (lf 1384489)) (node (lf 135802505339063) (lf 1139548160517701820) (lf 1022424878559035428) (lf 135802505339063)) (node (lf 1679437) (lf 3219847) (lf 101165136855062) (lf 1679437)))) (node (node (node (lf 1335435) (lf 1761491) (lf 95666438078510) (lf 1335435)) (node (lf 12013723795) (lf 1876195) (lf 15436021862) (lf 12013723795)) (node (lf 1417261) (lf 132507124957360) (lf 1022425976460066828) (lf 1417261)) (node (lf 139100906021037) (lf 3195157) (lf 124809066774616) (lf 139100906021037))) (node (node (lf 1171591) (lf 1098999269854576788) (lf 126452763656294) (lf 1171591)) (node (lf 12416393365) (lf 66527500755045) (lf 9298194940028278063156) (lf 12416393365)) (node (lf 132503030849709) (lf 8121131061) (lf 1022424877485293588) (lf 132503030849709)) (node (lf 8412634141899923931268) (lf 3547567) (lf 1044959921408114758) (lf 8412634141899923931268))) (node (node (lf 1384601) (lf 1008925627905540248) (lf 15033876534) (lf 1384601)) (node (lf 8338730055520019054755) (lf 1958091) (lf 9298122895628379537484) (lf 8338730055520019054755)) (node (lf 101716973625493) (lf 8121032793) (lf 1022408385213284378) (lf 101716973625493)) (node (lf 15638012103) (lf 3514795) (lf 693632414249074702) (lf 15638012103))) (node (node (lf 918828891648401540) (lf 16980353243) (lf 131955757547606) (lf 918828891648401540)) (node (lf 12416524455) (lf 15906480301) (lf 1144046261780856944) (lf 12416524455)) (node (lf 101717107974297) (lf 140204511772862) (lf 1044959919126413348) (lf 101717107974297)) (node (lf 121509793800333) (lf 12214919222) (lf 104465417060378) (lf 121509793800333)))) (node (node (node (lf 1597603) (lf 14698569875) (lf 1026920779524898870) (lf 1597603)) (node (lf 151734014066692) (lf 1876069) (lf 139654083887216) (lf 151734014066692)) (node (lf 103915728511117) (lf 2023669) (lf 1022398488803180558) (lf 103915728511117)) (node (lf 138551150198956) (lf 3522869) (lf 124807724630084) (lf 138551150198956))) (node (node (lf 1188989886728814596) (lf 48934106488855) (lf 139646903238776) (lf 1188989886728814596)) (node (lf 1269787) (lf 1080992019110461640) (lf 9298194941127789690934) (lf 1269787)) (node (lf 1080961229026295952) (lf 16980549813) (lf 124804502634516) (lf 1080961229026295952)) (node (lf 8486466154191170060422) (lf 3260753) (lf 127558583386192) (lf 8486466154191170060422))) (node (node (lf 9597722763) (lf 104576584825607806998102042) (lf 15033909306) (lf 9597722763)) (node (lf 125906229502117) (lf 1663147) (lf 9298239989218691383372) (lf 125906229502117)) (node (lf 9002857884217955877012) (lf 2072827) (lf 1022425977399590938) (lf 9002857884217955877012)) (node (lf 5302231115) (lf 3457387) (lf 78071634460686) (lf 5302231115))) (node (node (lf 7600842263877932630150) (lf 6376087639) (lf 131956025983066) (lf 7600842263877932630150)) (node (lf 15637749925) (lf 16175194343) (lf 9298194966416557129828) (lf 15637749925)) (node (lf 101717040758936) (lf 1040509) (lf 1022424878693253158) (lf 101717040758936)) (node (lf 1695823) (lf 1835015) (lf 101166882258980) (lf 1695823))))) (node (node (node (node (lf 1138821) (lf 1071970524325265550) (lf 1089656) (lf 108864269123654)) (node (lf 11879456909) (lf 15101296856) (lf 16107962480) (lf 11879456909)) (node (lf 3959791659) (lf 17114718415) (lf 1135039055815180400) (lf 3959791659)) (node (lf 1414197357163397146) (lf 991345) (lf 15235219632) (lf 1414197357163397146))) (node (node (lf 1155205) (lf 14564237461) (lf 123159127842894) (lf 1155205)) (node (lf 819738705199775878) (lf 57731273252903) (lf 1135030262943416364) (lf 819738705199775878)) (node (lf 8707709974640019669132) (lf 2023635) (lf 124807187382286) (lf 8707709974640019669132)) (node (lf 139650796044470) (lf 3522871) (lf 124807723745348) (lf 139650796044470))) (node (node (lf 1187973) (lf 1108004270019068102) (lf 138550008840236) (lf 1187973)) (node (lf 119859250946186) (lf 614443) (lf 1035930176930496570) (lf 119859250946186)) (node (lf 12282405043) (lf 8121147447) (lf 124806919012374) (lf 12282405043)) (node (lf 5436416069) (lf 3227993) (lf 127558583386206) (lf 5436416069))) (node (node (lf 11476787339) (lf 1126020317460381850) (lf 125358016593996) (lf 11476787339)) (node (lf 6715398561535624495238) (lf 16980517101) (lf 1135030265761988694) (lf 6715398561535624495238)) (node (lf 105015777091763) (lf 1139548161054703836) (lf 124806382256164) (lf 105015777091763)) (node (lf 13893198019) (lf 3252619) (lf 104465417027606) (lf 13893198019)))) (node (node (node (lf 1204359) (lf 1513254010252525640) (lf 17046741118) (lf 1204359)) (node (lf 10134659219) (lf 15101296856) (lf 131956697071716) (lf 10134659219)) (node (lf 12550774955) (lf 132507124990184) (lf 1022407284762116108) (lf 12550774955)) (node (lf 9224227823600260169882) (lf 3260681) (lf 124807724597316) (lf 9224227823600260169882))) (node (node (lf 188423) (lf 1098999269854691476) (lf 138553498574972) (lf 188423)) (node (lf 10268893333) (lf 9076870067985174806694) (lf 9297978767246163886132) (lf 10268893333)) (node (lf 131404458762415) (lf 1859763) (lf 1022401787740766228) (lf 131404458762415)) (node (lf 1613893) (lf 3506491) (lf 1022435875957178438) (lf 1613893))) (node (node (lf 1253521) (lf 189124053770312) (lf 138550143057966) (lf 1253521)) (node (lf 188431) (lf 1941707) (lf 1008923977966075980) (lf 188431)) (node (lf 1387172460461703204) (lf 17114783975) (lf 1022435872735952918) (lf 1387172460461703204)) (node (lf 7047159881) (lf 3490139) (lf 675618015739559950) (lf 7047159881))) (node (node (lf 1207006482449645572) (lf 15101305051) (lf 13825409102) (lf 1207006482449645572)) (node (lf 2751782949) (lf 15906676909) (lf 1135030266030424154) (lf 2751782949)) (node (lf 101717107859607) (lf 140204310388927) (lf 1022425978070679588) (lf 101717107859607)) (node (lf 51132727140421) (lf 3416479) (lf 103364160110614) (lf 51132727140421)))) (node (node (node (lf 1597579) (lf 1794259) (lf 1135002772535476270) (lf 1597579)) (node (lf 14161207443) (lf 1892579) (lf 138553901154406) (lf 14161207443)) (node (lf 97318390292621) (lf 132506990739632) (lf 124803965648908) (lf 97318390292621)) (node (lf 139100905971885) (lf 3408175) (lf 124809335210076) (lf 139100905971885))) (node (node (lf 1237127) (lf 1761367) (lf 1135033558861054054) (lf 1237127)) (node (lf 14563877013) (lf 66528037642343) (lf 9298086854736732602422) (lf 14563877013)) (node (lf 132503030833321) (lf 7852564533) (lf 1022425976996937748) (lf 132503030833321)) (node (lf 56630687948871) (lf 3260743) (lf 124809065988176) (lf 56630687948871))) (node (node (lf 1646745) (lf 52233044189211) (lf 131953610063926) (lf 1646745)) (node (lf 1351717) (lf 1958059) (lf 8486529206778466173004) (lf 1351717)) (node (lf 9002857885867424759972) (lf 13872496543863466164312) (lf 124806919045146) (lf 9002857885867424759972)) (node (lf 14564270277) (lf 3457383) (lf 104465416962062) (lf 14564270277))) (node (node (lf 5301985295) (lf 15101305037) (lf 14362280022) (lf 5301985295)) (node (lf 15637749927) (lf 7449927759) (lf 138553498501240) (lf 15637749927)) (node (lf 833265998702641304) (lf 140204511707326) (lf 124806382272550) (lf 833265998702641304)) (node (lf 130306960629901) (lf 12483354682) (lf 103366442303514) (lf 130306960629901)))) (node (node (node (lf 7158066364012550996100) (lf 14832836819) (lf 100064484589622) (lf 7158066364012550996100)) (node (lf 10268876947) (lf 57731139018789) (lf 16912449656) (lf 10268876947)) (node (lf 130304007577741) (lf 2007267) (lf 1022399588314824718) (lf 130304007577741)) (node (lf 140200551866551) (lf 3408183) (lf 127558584074344) (lf 140200551866551))) (node (node (lf 1187975) (lf 52232641372183) (lf 1144052852743716988) (lf 1187975)) (node (lf 6107389979) (lf 1080992019110461608) (lf 9298086856935755857978) (lf 6107389979)) (node (lf 1080961228892078224) (lf 2007269) (lf 1044959918052671508) (lf 1080961228892078224)) (node (lf 8486466157489704943750) (lf 3342673) (lf 1022438076188426328) (lf 8486466157489704943750))) (node (node (lf 10403029131) (lf 1126020867820241098) (lf 131953878499386) (lf 10403029131)) (node (lf 8412490009117514285188) (lf 9224444023323630321834) (lf 1008923978100293710) (lf 8412490009117514285188)) (node (lf 1396180759362289702) (lf 2089211) (lf 124804905173018) (lf 1396180759362289702)) (node (lf 6107537483) (lf 3285391) (lf 792718206879088662) (lf 6107537483))) (node (node (lf 927837190414786694) (lf 6376087631) (lf 14630715482) (lf 927837190414786694)) (node (lf 12416589993) (lf 17114734831) (lf 9298240002412830916708) (lf 12416589993)) (node (lf 101716906541208) (lf 1040505) (lf 1022425978204897318) (lf 101716906541208)) (node (lf 52232238784583) (lf 15301927012) (lf 882806693175001126) (lf 52232238784583))))) (node (node (node (node (lf 1204357) (lf 130855776895118) (lf 983047) (lf 108863999950918)) (node (lf 1204243) (lf 15101296856) (lf 1835128) (lf 1204243)) (node (lf 3959808043) (lf 17114718383) (lf 9372081028500401651824) (lf 3959808043)) (node (lf 105016045559963) (lf 3514795) (lf 124807724531780) (lf 105016045559963))) (node (node (lf 1220741) (lf 14832672917) (lf 1135020364721520718) (lf 1220741)) (node (lf 963853893275631750) (lf 108203214782563847118798886) (lf 9298122879135705120814) (lf 963853893275631750)) (node (lf 1360147563759878182) (lf 2023603) (lf 1022424877082640398) (lf 1360147563759878182)) (node (lf 139650796011694) (lf 3391803) (lf 124807723860036) (lf 139650796011694))) (node (node (lf 1253509) (lf 9076770979996205891734) (lf 15033810990) (lf 1253509)) (node (lf 221207) (lf 109412288176133264657432618) (lf 9298194943326812946490) (lf 221207)) (node (lf 12550840499) (lf 7986798679) (lf 124807187447830) (lf 12550840499)) (node (lf 7047028805) (lf 3277145) (lf 5682272792713718054926) (lf 7047028805))) (node (node (lf 13624270987) (lf 1810525) (lf 126457528238156) (lf 13624270987)) (node (lf 8486285992611741450374) (lf 16175177933) (lf 9298194958719975735382) (lf 8486285992611741450374)) (node (lf 105015777091751) (lf 1139548161054703804) (lf 124806919127076) (lf 105015777091751)) (node (lf 14698537163) (lf 3424633) (lf 103366442270742) (lf 14698537163)))) (node (node (node (lf 1335431) (lf 1513271052884082760) (lf 17046757502) (lf 1335431)) (node (lf 10403094675) (lf 827491) (lf 15301804132) (lf 10403094675)) (node (lf 12550791339) (lf 1085498367919587504) (lf 124806918930444) (lf 12550791339)) (node (lf 103916399665325) (lf 3326217) (lf 124807858815046) (lf 103916399665325))) (node (node (lf 319495) (lf 1098997070428668052) (lf 125353252028516) (lf 319495)) (node (lf 12416393367) (lf 1908841) (lf 9298086853637220974644) (lf 12416393367)) (node (lf 8781442908838841073806) (lf 9224480056518695862450) (lf 124806382125076) (lf 8781442908838841073806)) (node (lf 13758963909) (lf 3522875) (lf 1022438074980466758) (lf 13758963909))) (node (node (lf 1384593) (lf 15101272279) (lf 15033860148) (lf 1384593)) (node (lf 778263) (lf 1941675) (lf 8855401037858544992332) (lf 778263)) (node (lf 103916265447589) (lf 17114783959) (lf 124804636852246) (lf 103916265447589)) (node (lf 13490512069) (lf 3539291) (lf 792718206342217742) (lf 13490512069))) (node (node (lf 774698310208405636) (lf 123709890977997) (lf 138552290541646) (lf 774698310208405636)) (node (lf 7046766631) (lf 16980484301) (lf 1135033564967960678) (lf 7046766631)) (node (lf 9076626847213796245654) (lf 140204511772910) (lf 124805576261668) (lf 9076626847213796245654)) (node (lf 51132727140365) (lf 12080685108) (lf 104463671738390) (lf 51132727140365)))) (node (node (node (lf 1335443) (lf 14698602707) (lf 98964972961844) (lf 1335443)) (node (lf 14161240211) (lf 1859779) (lf 16107110512) (lf 14161240211)) (node (lf 103915728511141) (lf 679987) (lf 1022435872064864268) (lf 103915728511141)) (node (lf 103916332548268) (lf 3457327) (lf 15235219550) (lf 103916332548268))) (node (node (lf 1368199) (lf 52232775721031) (lf 1135039056419192944) (lf 1368199)) (node (lf 14564139161) (lf 66528037642341) (lf 9298122883533751631926) (lf 14564139161)) (node (lf 132503030833297) (lf 16980549861) (lf 124804502519828) (lf 132503030833297)) (node (lf 98530627489893313900199942) (lf 3457359) (lf 124809334456400) (lf 98530627489893313900199942))) (node (node (lf 1646761) (lf 104576584825608357357961290) (lf 12214796342) (lf 1646761)) (node (lf 55528894341157) (lf 1859787) (lf 8855473095452583051340) (lf 55528894341157)) (node (lf 9002857885867424759956) (lf 1007707) (lf 124807187480602) (lf 9002857885867424759956)) (node (lf 15638012101) (lf 3539303) (lf 101164599984142) (lf 15638012101))) (node (node (lf 783705509597364358) (lf 16980386013) (lf 138552827412566) (lf 783705509597364358)) (node (lf 11879653541) (lf 7449927727) (lf 139653010145400) (lf 11879653541)) (node (lf 101717040857256) (lf 1148555360443678910) (lf 124807187578918) (lf 101717040857256)) (node (lf 1062970472097464516) (lf 14362402902) (lf 104463940173850) (lf 1062970472097464516)))) (node (node (node (lf 106501) (lf 14564352149) (lf 1135007170581987382) (lf 106501)) (node (lf 12147957909) (lf 128108474179749) (lf 17046683768) (lf 12147957909)) (node (lf 8707709976289488486564) (lf 2007251) (lf 1022401787338113038) (lf 8707709976289488486564)) (node (lf 140200551866543) (lf 3424567) (lf 124807724646468) (lf 140200551866543))) (node (node (lf 1253511) (lf 103367511432038939215151126) (lf 15033794604) (lf 1253511)) (node (lf 102264984453258) (lf 8855486620552901755048) (lf 9298122885732774887482) (lf 102264984453258)) (node (lf 3691421747) (lf 2007221) (lf 1022401787874983958) (lf 3691421747)) (node (lf 1646665) (lf 3473751) (lf 124809066037336) (lf 1646665))) (node (node (lf 11476770955) (lf 1126020867820241050) (lf 12483231802) (lf 11476770955)) (node (lf 8412526037914533249156) (lf 7315693645) (lf 9298122896727891165262) (lf 8412526037914533249156)) (node (lf 1396180759362289686) (lf 2056411) (lf 1022435873004388378) (lf 1396180759362289686)) (node (lf 6107553867) (lf 3482023) (lf 828747003898052630) (lf 6107553867))) (node (node (lf 927837190347636870) (lf 6376054863) (lf 138553095848026) (lf 927837190347636870)) (node (lf 15637815465) (lf 16175194319) (lf 1135032458745413732) (lf 15637815465)) (node (lf 1531963) (lf 1040497) (lf 124805710479398) (lf 1531963)) (node (lf 44535523106831) (lf 15436144742) (lf 1044936279760633894) (lf 44535523106831))))))
set_option maxRecDepth 524288 in
private def p10837 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12020e2c1c70b5207142dd43e58ac60f942b945a585260a6432a415b82ee056c0bd456381e203bc2b141c78396071c2d245ff88ce0acc23245b1801600f40384589891e15820a9c15301f101ee02d807a8aeb162407785748923013c026817c891f123c1c284908a9f185c01f808e89bb02b404680a081f30a4c14c80f8805b00c4016854a892716641a9859289230a4c14a84910566123209bc13706210f7614982950c6a0f742c243f186920e9407185fe87df0fbc1f88058811f009c047448f85260a5424784970562124a15fc293052a010c02082be889b120c158848485070a0c26e40f981f2037a225c5b10b7e08ec2a7408f811e01743114449863a0d921e7c3cf0c5e060a1c6c38d04950ab607980e884f30ce413c42ab810a183a07ac2ad01ea0aaa0fac44b070207d2223c22f03e608b218ac2e5032219120a6c0d702990c4e18a82c906250c661a78372815302bc05441f5888e11340fa844905e70b942f9421385fa0e520fac385089505360a6813f063107c61ae8351028a0cba0d8c2f303610256109825281270254049832e829707d40f882dc8223052c088818a8ccb007c01680890cc70e241c9809a8cc3022c04d42c38586197e17182c08cbb015c02a817a8cb7013412943d7860a0f5a32cc35106e5195e02e80708cab03dc06f414d827e0532059c0b302a205f2329c1c90b75056e059815a8b0316b42c082a50b8106a60e781a88233046406e46518256020c09c464d821a1934190818a8c9f05040c1464b81460d2c325464d85e2064c1b3464b827e057a1bbc351033a0dda0c6c2d50319192619d864785e20d9a322c33b06cd0e1e1a88307070d18b6084812287370424098412781c6049a19ec62d02b906c619e81b0847f028c1a5823e816302c4054431987360c62321c051036519060a381568c7f061c061463d821a187a31dc05f0c1d0f8e0f183e284e70af4166827286070d34181836e81eb03d4072463980c601da31bc0af014918d608082be8c1302cc0504189821e062210ac21504b90fae183839487d30c1c1ba43e785d617ca177c305072909e6177827906c9095e108826903ba095a1f1c26f04b90f7e169836e87bb03fc15f4217842e09721e9c08300f906a60d481ba87a30c141b7418586b20612032c03300c9086e1af821a86e30d741b8438786ba0e1a1ddc3590c1101ae00f806a80db007c036409b8042026a0dbc031036d0a9e14882a6876b0f741dd43b387ba0ed21cdc3b307350f061e983c0858f0f7c16343c987d20f9a1ccc3e907310ec61d883c8877b0ec41de438f87d60f4218cc3e3063100ee1c7803a87130e2401d418186b206020c1c3590305096e1ab825a84af0d5c12b425986ae09621ecc35d07b118ae1ad862a8c4b0d743124627860e189a1cac35d072901be042806e837300e40dc40ab806a02aa30fc3610c3d185e013861681cb00dc07240e7806e039a074c03701d106ee01c81ba837b00e40de437386ba0dca1bac35d06e90dde1ae837681bb00a406e426186be098212fc35f04bd06361b0818c84bb0d7c12e426386be098a15ec35f05790da61ad836880e3009403840d38532034a050c027014101ee019807a855b0a5415640a7806a029a054c035015101f6019807c80ef00cc03b4079806601e2039c02500e5029601a80a485570a5415540df8052037a0d9c02b036506261b0818883170d840c542a185260a82151c29305450dae1ad836a86cf0d6c1b3436586b60d921b7c35d06dd019603b806500ce0b721ebc1e1040d0e9614882f70692038c153420985fe082214ec13f051e0bdc1a480e3053a057415783a5054e0ecc1eb4621820e1882304c1070c110dc60ce8370876f0f7c1db460b828205322ffc62d0bf117f608286208bf304fc0ae458385aa0c42256c60b06310f96076858287c30bfc1864045808a012409c437185fa0dc214ec029005617e42ff829d0bf90e2e1f2838b00750e4e1f58392878b05040a184ac873f0fa41cf4335866a0fa41f08318874f0f941e2439187d60e421cec3a7073918ce126838d80760e341e343af839209341078233878a0f941dc40c5816e0162061c0c50022030a0c2c185075e096a115c22b063e08ca1d7c3af07660f3a318c35d069a0c0c1b841638696058a139c35f04e517ce1ad85f2857b085415e462f87660eba316c3a107ab0f7c1ea462186b218820b1c0a302c518ae17283668c530e3401d423f842208fa313c361033e0dd21edc2e706190b1e1ed82c68c4b0bf41b743ed86c2043c0cf830706ee0c9c0c643d985fa0dd21e6c2ff0c3102ae04880aa85530a441544395869e0dba1c3c1a106e106ae163812707b20fb41ca4097870e0f32034c0690356025c00e4623852e0a6400e462182860602139c33904e60d922f9c27706720d9203fc07f00fa018c04185e5018e17ca1cbc3df072d0e361ee838c837306a40dc406f804a046c037461f828e062230ec0270166016230dc33f02ad18661b0810d05b9185e04780a08c2b078c16e4613852a0d741a6832e8c23061c05f460f804a01ba306c35b05d60cdc1b3460b87c20fa41d4426586be182a10dc21b04c9182e0f3825c82f30d7c0bc41b181b60a4c0d882a2874f0fb41d34609828206020bcc1e7042e09920bbc17900a605da10dc2190436007215ec27304b90aee15d80570579) (ReplayFast.packedGroup 6 0xa6414b831d00aa014c01f804d036613e4116809d0c12153c00e817980b61554064852282b70a4c14b806103ae06cc0f58247052a07840ad8039037206a404781fb050e08d40bc81c30b6e157423c82550b71070e0e4820d0466092a0adc06103ae070c0ad81010b1d070e0f08061048e01840eb81c302b604042c841c3838600c4149829700c2075c0d981eb052a141c184820f07720e9c160829f049603ac11a823b0716079c011854083c30a4c14b806103ae06cc12382d70656078404782630abe16f4143847904aa16fa0f0c5b5006600e415f81e10a5216b40ff828d0849136626a85190a2e1434078838c805f00c4017857c89af16ec0f7851889ab008c00f850c80f70b4416b820300f511362e0844d0b650ade149829509ae136415b84d4810300cc01582d705260b2c14b81d5044202dc0d9808103f1112e080861c8893075c11c444786fa102219ec16d055908f61958293052e0c7428481b284730b4414982cb052a0aec30783108123112c04882370472152a048c5ad047a153202ec293052e01740f986430ae5009601a80910049091e1958293052e0c740eb8446838b0c8c19580350072091a076c293052a17fa031c2cb089101862d3806101961562030c5a700c214cc01380cf01a21524293803500c5009614c8297004a0cf2030c0610b1901ae095863880c3161c03085270b3e169406485490bae1562030c0610afe166a030c06107260e4428880ed022601aa076c0fd0ca2167a030c061055a059c2cf4061804215ec01780ed071206fc149829500c20712076c0ed0ad6161c08b859a8b4b03342938083025618e4063855882af0cb418e811702ae16922bfc05b00dd0a9606380c90a39073615285aa839715fc0e681cb0b6915fe32985c0854b16ec152857e855b0a5414c82ac8937126c245462183b2183e07f815a8937183c179849a888f111c0d9422f86560c7411746158aa2031c2b0460f894217ce1c0849e824703740a781228a3f033428f452b819214aa263c2d105960c42121c295052e090c0dd40818102016224dc49b059617cc263449b893616a61c28486822f0a4c14c811701ee0372284c1d50459018e04880628a0f0a4c14a82ba89ff0df424344c7898a141c28444c58706130a1cac43b070210f2102c37d06f610e20f0c2ff007200cc0f0820483a3074410142bd872a0af2261c381092d04a60b182190251099608381848357099419283d082bb0d240ae415b852a0a4c16040f382aa03cc0ad4103820606aa19ec05d00390bee19f80490052009c023833c84b7084405e825a81eb0bec07a44c185d218b2154c0c30cae043409142418552090212bc27b04ad0ede15a82b109fd0b961828202840f13041db85f3076e0b9410384c2876f131c1c084c4840f0e1426241e5840e07942d44201876e080227bc383070a127227ac37b06fa1272278c4f109ea0dec27b45e583aa00ac01980830189046e08d860e8603028c2f4412f825e0df4245412186020424099812087bf0c042f2412f87020df4250837d05e617aa090c121025d0b9e1738310811302241d9431f86be18520aec14302ba1882138c2710c7a0d9418f831b07bd18f616482cd0c570dbc192825c8bd70e1424d44e9870a13a2283c3850a0d0bae17e83da858f0bac16342b985720a822f2c2e902660c422eac2f106720d9a27cc33f045208b40d784f88587040416144f9813e01621dfc3390c550cee192836e863f0c7c1b2415d81c60ea41cf815c85530aa41df412182d604820edc359020a076c2f5419586760bc40ca8366824f040c0934217842e0e56169839483cf02b40f342838bca03342ea41ab85220bdc07181aa85030a0414144f186fa0e0427c431f863e0972256c38109e10d2e1a8819d06e506160ef80bd04fa0612087c191021d06260cf8188858f00ac01482a2821f067c087414985f205220d3c301034d05260ed82c682630d640a185fd069612b2085c1670261034e0a4810b01a5006600a8019017d185617386148bdb014c02681388bd70b8416345d981fa04e22ebc0910c5d172e2eb85ed01a2172a2ebc0cf019a1762282c5d70bd603442e44503821a051c0c7818a89fb063c31e43e3809e01340bd43cd8a0a13f41598500874b0adc281405f80be01c21cdc48100ba0492039c08500e50e5e091816b07350cf60bd815885530f5415442dd85d20c4210cc3970741043e087861e83cf023405341e3843207a412e40d381b2034a088c2e703c60f8c19582dc8027004c08840c181c60cf415983a4802f0ba40f383cc8027004c00b80c0800300c4000407f806601fa161c1d905850a7e07d829e8c9b064c326411981ee04621b8c35106e106de02d81b680f7020403d41b9839e06e22ebc0cd019e175a305c3330c1518b6099862c8cab0d44312464584220612062c0fd01890a7e0eb829e8c1f0214307463580a2196a307c05d0c1d18be0578169014909361a9824c853f0a7c1604617816e05ea2d4c1d303750c2e185820e8ae707cc038426b841e0e0c135416b80b60204038416582d605941974563860a0dd204ac04d00a20252035c06b0007000c04d406182020b0202fc05f00c20b721d9c0210cc504de1748136836f02043074001876618a400081b681bf0cec19b80de8903047c092808500e1113611d855080c7018c31141c7889a)) (q (ReplayFast.packedGroup 6 0xeec08383ab004e0f6c1f08423084e0b7c0a4402780ba10e4024804702fa001420a806d08420eec1d4814106b20abc01382130851009e1e4833300ba009c0158343005e0d541088249085610b4136822a80db01740028415001201241b880e5083e0a741818434808b0014014811301ae01142fd405d80ba0fe2035c36505e2065a02ec05d0809018618182c080bb0bcc1c2840080b708141be837f092e0bcc243403b851e0a442188435006f0b8c014802b057100c617182a0800b00c401b800500760bcc028c37f092d00ee1028004806f121c018c37d000b0014206402f851e0cd2002c005060e0e1c016c2fb064e0dba002c3870c4e00b40038047014a01240be802f000e001405f81990bce031c2fa402f84ee0fe2016c30706de009c015831b064a08c2012c3cf04b1008620d8021083d008e097843a80430cdc163401f86a20f4200ec1150c7500460ec8238800700040d6822e80030004001858480030b2c00f806100020884112823d05ae07e401080250046004401881c100390096001800100c20b4416c8295053203ac2ba808101d2042c073401d803a022c0448561004a1542011c2d10596000c00f830f091d0046030800103aa16cc121801080430b441658003003e0c3c24785ba803f018400081d507ba000c263401d8006018400082250a5d000e03080010442089411e82d70596000c0fc40118b8a033c2a840038006046c042806100020754112802b05a20b5c195832d002200cc02d86230132090c10180788023000c08d808500c200040ea802b0022031429180c900c20004042802b03aa0314001811b0aa9004601a8011054a147a008c51d019214fa001c08500c200040ea802b0b16179406280350a8e0334292400180c2112400080eb00de018400e82d105b20a4c16582950532000c078801103e6007c156816701ce15a407c80dd0232053c1cb401f85260a642ba811907c90046000800301de01bc0088001000603c403780eb003e0b6414982cb0532159409180f8803f0a5414c80e7055a059c2b482930532037408b84c1091d004600f85750a86031c2a980cd0a4200442bc401f867a15d419e83e5022e15da001c00100de000c07c814f0b390046041806a80070f9415681670b450006030801d044e000429c806f000600b4030801d0396022c2af801100ba145a008c001039614e40378003005a00841c483930cca026c2a680870c5e1682001c061003a00042da81cb05260a5414b81b9039e07ec0d9827503d607cc106801f07720fec1c5400180de072c047807b000200b400f808c8003007403081cb00de023c14b8293000207ac11381b300aa0144016805d02d601c400880030042022c1c6855b046a08ec053853e800714b4064851a8003007403081cb00f6023c00080030046089c29a4023844e14dc0fe853a8007007403081cb00de01ec047802d00420e2401d839107260ef4001802303e60e343198037041e0c2415a82b680470c2c28a4003800601b200fc0210046007c04e850a805b00bc19e802c8003000401b820d07720e9c1264037806e16aa000c24b078e070c00085aa811f018400e8293052a0a5c0dc81cf035207ec0d9823503d607cc13a824b03860ec428a801f07f600ea03dc06105260a5414b85bb00f606e40e781a903f606cc11a81eb038501ee030801d00f614640e585b30062007c1c4839300de089c1c6853d046a113404d80af010e029a03dc5b30062018400e81cb044e14f4010838d071211341c980250cc21582037c061003a01ec03781cb05260a5c11385930a1e14c40f980210366073c2c78031071a0e2411d83930a8a198401285548117022c1d9407b8b3203c42c28567044e055a037c593003e072c24984070c65007600e82d7059607e4037807b0b7a145c0f7828d08c501ee037806105260a5c165801d05ae07e40d981cf03ae06fc11e807b04960f0c1e3838f076a02841da80ed011e007c0f785af006218a4078859502a615c2047c5130062023c26c40ed85260a5423384650562083a050c06105260a5c16582d703f206cc0eb81bf0b86135c135407b80de018414982970596007416b81f90366073c0eb81bf00ae08f411a807b03ce113203dc2cb05ae07e403d80f1013a02842ca81ef01da11a2050c2950532054c1f2856d01d208ec0b68540813b023c286407b85960b5c0fc807b011a007c26a808f82a6143a03dc03100f6101a046c629078e093203dc5af0a2607bc076406f80c20a4c14b82cb003a0b5c0fc81b3039e075c0df823d0b6a14542dd85ab003e00c40378037071901be078859102a615ba01bc2370b710076195831d045a056c00e8025011e16c40f581c5007200dc149829507fe0ff41fb8581039a113415982b1075d007604e806102b60284037815102b600742ab82d105960184187808501fa05440648525006606dc30e8133039e01ea00ec15b0b12056c1498295003a0a1c0e3401d80c200ac14c82970c2a00d4046801c80df01840ad802b05320a5c09a806f0392123c01a808d0ac2007600e805b0a5501be168832d05260b2c14c831d061e04640aa817900dd04d60ad809d00c2028626e80a10392004401582d105b20a4c1658299061e04d40378119055606bc24041c9891e185209ac011001a0b44165830f0556021409a8058813b0184015832b0526) (ReplayFast.packedGroup 6 0x9c10b80e9006e0dbc1698214806f0c6c1a8817700bd009e130825f05a60cea011c067042e0c0c0d5808706be189417e83d900460c6c192834106a2097c01383c50176060c1d583a9073e017c258805109ce13ac26f84b70bf20224148815d05ea038406a84a703b600dc251405f81760f140c183a9073e0c0c0d581e3042e06f402f84af0c9612d202fc0bb078a060c1d4839f00be06d4259864b0975019e18181ab03c6085c0de835f097a081c25f81b501d6132431283d906360c94013805f80d61812012c2fd0125004e033801308b601bc227814100be11c413980af08f201e4133827b0049019e2ea806680df0654033c01308b610fc082805f08e209cc13c847900f2118c13d806e802709cc27f848b069613fc245805f08e2114c0518013033e043c1f68177015617a2009c45304f2118c009843f05c211e40ee84ff09160d5c0fa810301bd017e07282bd05de09e406082ef08d6084c1f5807103ea180c03a80a10bb500561a7808c80130054076400180be00040044051899a014426984d1070a0bcc267405187021342013c09102ed005613b833906ca0bc4164836907ce0bcc127801504e2029c23d8473092e1104246834306620a3c1088357004e11740c8837708a2053422a4027842204c40138454802b0bcc02840118022019c1a886250989004626280110516094413680b100ce0f64313801500da18fc2e54015860600540278083018d019e1b1806280230a2c1b184c504da030c058801100da069402381a302560c0c06683110626066c1618600802b01f403b801500ce026204dc08f018d01ce174807280a301442f5849e8027064c00982f1021a19341cd8045009e03dc154404b870a11ca00ec4f70986126200dc04b08ed006600c801a8003000400e405f8002017a016c0010059024e000831e802f000400b409180020592046c00101250196000806480e7000430c404b870211d200dc015003607a40254003862e000a031c0d109ea17ca030c09f0171004606b80cb0119002608e807280070d1c12040018012000c00081ad01390026048800300020c8c16882d706560a4c165829500c2004412e836f00c60c34004849b01e207b42dd837901350246059800306460b44165836f00c60c34048849a81670044030c32900060182048c29505260aec00181110b85000e001810b06460b44165831d06de041a001c0fb000602cc04880cf0216124c2434091819e03ec001810b05960c7430781d302260d9c191832b048a0b441b7849b090e079c048837909c9044e16b80fb05a2183c0e982030646033c195824506de126c001810b01660a042cb40cf8446000e07d810b00060c8c16882cb06de0c3406740038c42000a085c28b021603ea088c37b0135042e168862106460dbc16882cb061a042a07dc32305a203ea085c051093503ee1b7849b05960c4402840b381fa02ca078c37b01e100ae07d802a820f0d9c27840c982f61802063c2fd0201031606280c9018e1722080c3130cbe0c4207cc21309e10216167858280bf021402f801d810a00740a540f186fe136a077c2f7024d03b613b82848137026c1e640eb870a132a074c4e909d5039e24385a90959039627f848a80c30c8c03040df8606120a067c487070a033a06ec2cd05a60c32030c31d065a0cac03040db828a186a06bc0d7011b02342f040d7818e17ba068c0d109390226044864e81a30df425040cf86fa13ca066c2fd05b903162ef80cd0ba1023e0ec831281130ea41cc860a80db022403680cf011d0306235827d08f102f6223840e814302841f483d2814f029c2d4827709ed02960528372815f01ac19c8198814f0a242d4406b80d60662052c375064e0632050c12b07a5027616582d703ed026618281d1013100b6248802d07c5026e1db83a509f502660dd82e4811f03442e3408d818e033c2fb407b811201ea045c1d904a5022606480c701961732040c0e304fe06d4040408785b60b54315408180ea0be40b1812907420b14100407b8b9e03342ee407988b602f423c4071890a118c105846a804b0844012406f83ba1912036c5e3019a174a034c0a3007501861978229035a0002010c0fb0202008202ec381090d01461be805080b703dc0154059831e036c0d8810d05da0e6c2814005800a01a2025c005043501260028058808f0bf40d3404581be0d9a01dc34502bd00de1748120806309ec11f402f867e1902016c33f03e100ae19f815480530d24060402386be0442010c33f02b1002624e846904d211f2003c1050301001600383830702125c010865500420024002402180b6008a003c05d00b610f400384370caa001402e805b087a001c21b800985fa00b2003c05d00110016002805d000e10dc004c3850871001e2628005800a105c02e800507021062002c05d00b60e54014802b000e00c4024804702fa00841c083030866002400280e708260bf4217829d083a009e1a8836e800f0124023817d00420e041578007004e10ba003c0050826011c0038009005200ac02482e3006e0a8c073843306360c841f8802f0839009e024804b05360182010c049008e05f402e8005000e0024014802b082a009c21882e3006e0a8415180e7086a0abc18d832107e20084017c16f0426029a013c05d0076001420a82fd0092011c0be804508220ba4036842106b2))) (q (q (ReplayFast.packedGroup 5 0x82014c35100ae0d3c05583d9014e0c0422a401780aa0f64243801700ae0d441a68341033e0e040148039007a00d4013c0a301c603bc10c8160802f015402b8351069a0d042438027033e0e0401c803d014600d400182f701c600dc0b0801707420e8c02883d5078200c41a982a680170ba409b80650015015e1a780188007038c17b80028097029c02584968013002403140558012039a029c0090939014600484ec809b002423f404980121112023c00908b1011600484608087002424a4041801211ba01fc009093100f600484b88073002427740378012138201ac009095100ce00484e2805f0024255402b80121402014c0090949009e00483d901cd0076004801c804b0bf417380ff05d5008e0138024804301fc141400d85fe007c1ef802880130024009400b87c207941044005801a002c0268055000a021401780610066187c023800b001a00140298055062a040418180368017002c00680388017051c002831300160dc4064400b80ae013c0058020801b051c0028313011e008c05a800b009e087c1b080850c3e0cfc01e86008017002c006802a804700140478147010a187c189833f06c2186c01080b70016008c04a803c80470014042861f06c200d401f8022806b051c00283130042185c30d4005800a01041118315051203e41448005008202d40a38035062a18d404580dd09e20bf40c48073027101061458012800b051c30d8035067e010417e818906e2010c0bd865d0bda01641748005061a184c1604043828e186c01a85030bda05ea020c31500c500fe10e8288807b024430b4039862a00de14584f0800b051c19f8073000a036407980d2805f051c0c5861f0bae02b4017403581fa016a019c17102e6002a014c1a306e900460088288804f09bc0434023867e024406d401b84e2008a009c05d0025000e04080a304fe06d400140138026122200cc01b08ea012c1798470801f09ec12d400180020062006c00108950016000800480170124000c051004e102c1ad803f007a00e40078041008600cc00583f3001a0bc401a860d0c8e0654022836b0c020ff418d840907de000409f81f5027600a407a83fe8003042408f8125025a000201ac00d0016009c205803f008206540ba400d8082002c01f817b0066009c205803d0c020efc09e400b80a2102400583f5033a00da005c17f00660144013840b001a002c223840f034202fc02f864900cd00ce028800d00161844019803500d9019e01e8033006a010409c807a80bf00fc0198035008205f40624051817a10241ec8385080500de1be840e804f0e04204401582d202a431b80150349008e136802300ce) (ReplayFast.packedGroup 3 0x5e312801c80230074004801300060e0400582fd0426006422181050022008c01282e708fa194410883d7030a11b2008c38108d218941c0835108ae17f41d6809704ae11f413682888017117c1c0804480070fa432c86310632158c1ec8003009500161a78017014e004401f8021002e0d3c008819f06da015c1a8834d06820d74002800b03ea011c0248027008500160108017069e0d4414580b1033e0d34014800502ee1412002c02106a20d3c00b828b016200140c3806c8053028403e804f0135008601080a48007029c24b838108aa00bc0198003005500861a783510ac6189c0148325005a05dc27e85d90156)) (q (ReplayFast.packedGroup 2 0x44029800b0002007c00680470092050c0518007073a00ea000c00900260074109801900060d74008805300160104007827f009a006c32a833f060600040238043037a028c0da8607002a17c2007c1df000608440078265079607d41cf81a1008e050c0344011802200841ef801c8043002400181a306a2) (ReplayFast.packedGroup 0 0x12000400280168003002400e82130032))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10837 : (runProg 5 (evenMask 217) (s10837,get4 s10837 0) p10837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  intro h15 h16 h32 h64 h78 h79 h96 h104 h106 h111 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u14 := (R u32 (R u16 (R u15 Z761 15) 16) 32)
  have u12 := (R u32 (R u16 (R u15 Z764 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z766 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z768 15) 16) 32)
  have u31 := (R u64 (R u32 (R u16 Z1616 16) 32) 64)
  have u30 := (R u64 (R u32 (R u16 Z1622 16) 32) 64)
  have u28 := (R u64 (R u32 (R u16 Z1625 16) 32) 64)
  have u24 := (R u64 (R u32 (R u16 Z1626 16) 32) 64)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s10837 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z2003,(R (R Z4034 u14 14) u78 78),(R (R (R Z7633 u24 24) u28 28) u30 30)⟩,⟨(R u68 Z361 68),(R u15 Z2420 15),(R (R (R Z4883 u14 14) u48 48) u78 78),(R u68 Z361 68)⟩,⟨(R u68 Z1016 68),(R u117 Z2836 117),Z5864,(R u68 Z1016 68)⟩,⟨(R (R Z1469 u30 30) u31 31),(R u64 (R u32 Z3277 32) 64),Z6430,(R (R Z1469 u30 30) u31 31)⟩⟩,⟨⟨(R u4 (R u1 Z37 1) 4),(R u106 Z2173 106),Z4414,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z487 u78 78),Z2609,(R (R Z4903 u14 14) u78 78),(R Z487 u78 78)⟩,⟨Z1125,(R u121 Z2934 121),Z6050,Z1125⟩,⟨Z1597,Z3577,(R Z6582 u31 31),Z1597⟩⟩,⟨⟨(R u68 Z162 68),Z2215,(R (R Z4764 u14 14) u78 78),(R u68 Z162 68)⟩,⟨(R (R Z647 u78 78) u79 79),(R Z2716 u124 124),(R Z5567 u48 48),(R (R Z647 u78 78) u79 79)⟩,⟨(R u57 Z1242 57),Z2999,Z6178,(R u57 Z1242 57)⟩,⟨(R u4 Z1825 4),Z3722,Z6682,(R u4 Z1825 4)⟩⟩,⟨⟨(R u65 Z208 65),(R Z2345 u111 111),(R (R Z4824 u14 14) u78 78),(R u65 Z208 65)⟩,⟨Z917,(R u53 Z2763 53),(R Z5736 u48 48),Z917⟩,⟨(R (R Z1366 u28 28) u31 31),(R u121 (R u117 Z3149 117) 121),Z6286,(R (R Z1366 u28 28) u31 31)⟩,⟨(R u117 Z1900 117),Z3837,(R Z7179 u31 31),(R u117 Z1900 117)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z2028 u104 104) u111 111),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u65 Z22 65)⟩,⟨(R u1 Z389 1),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R (R (R Z4887 u14 14) u48 48) u78 78),(R u1 Z389 1)⟩,⟨(R u117 Z1053 117),Z2859,(R Z5872 u124 124),(R u117 Z1053 117)⟩,⟨Z1495,Z3352,(R Z6486 u24 24),Z1495⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u106 Z2183 106),Z4614,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z544 u79 79),Z2639,(R Z5296 u48 48),(R Z544 u79 79)⟩,⟨(R Z1155 u31 31),(R u121 Z2939 121),Z6082,(R Z1155 u31 31)⟩,⟨(R u65 Z1689 65),Z3593,Z6622,(R u65 Z1689 65)⟩⟩,⟨⟨(R u68 Z166 68),Z2242,(R (R Z4780 u14 14) u78 78),(R u68 Z166 68)⟩,⟨(R u16 (R u15 Z707 15) 16),(R u117 Z2737 117),Z5582,(R u16 (R u15 Z707 15) 16)⟩,⟨(R u121 Z1270 121),(R u57 Z3014 57),Z6202,(R u121 Z1270 121)⟩,⟨(R u4 Z1836 4),Z3732,(R Z6906 u28 28),(R u4 Z1836 4)⟩⟩,⟨⟨(R u65 Z219 65),Z2356,(R (R (R Z4846 u14 14) u78 78) u124 124),(R u65 Z219 65)⟩,⟨Z967,(R u117 Z2783 117),Z5812,Z967⟩,⟨Z1373,(R Z3207 u128 128),(R Z6366 u31 31),Z1373⟩,⟨(R u117 Z1914 117),Z3861,(R (R Z7239 u28 28) u31 31),(R u117 Z1914 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z2095 57),Z4182,(R u65 Z28 65)⟩,⟨(R u65 Z424 65),(R u57 (R u53 Z2518 53) 57),(R (R Z4894 u14 14) u78 78),(R u65 Z424 65)⟩,⟨(R u117 Z1067 117),(R (R Z2909 u104 104) u128 128),Z5998,(R u117 Z1067 117)⟩,⟨Z1533,Z3373,(R (R Z6510 u28 28) u104 104),Z1533⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u106 Z2187 106),Z4686,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z581 68),Z2667,Z5388,(R u68 Z581 68)⟩,⟨Z1179,(R u57 Z2948 57),(R Z6126 u28 28),Z1179⟩,⟨(R u106 Z1755 106),Z3613,(R Z6642 u111 111),(R u106 Z1755 106)⟩⟩,⟨⟨(R u68 Z170 68),(R u106 Z2279 106),(R (R Z4795 u14 14) u78 78),(R u68 Z170 68)⟩,⟨(R u16 (R u15 Z714 15) 16),(R u117 Z2742 117),(R Z5677 u124 124),(R u16 (R u15 Z714 15) 16)⟩,⟨Z1326,(R u121 Z3038 121),Z6226,Z1326⟩,⟨(R u68 Z1853 68),Z3743,(R Z6921 u28 28),(R u68 Z1853 68)⟩⟩,⟨⟨(R Z276 u78 78),Z2377,(R (R (R Z4869 u14 14) u48 48) u78 78),(R Z276 u78 78)⟩,⟨(R u4 Z986 4),(R u117 Z2788 117),(R Z5848 u48 48),(R u4 Z986 4)⟩,⟨Z1422,(R Z3259 u128 128),Z6386,Z1422⟩,⟨Z1959,(R (R Z3988 u14 14) u78 78),(R Z7275 u111 111),Z1959⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z2126 121),Z4306,(R u65 Z32 65)⟩,⟨Z436,(R u121 (R u117 Z2551 117) 121),(R (R Z4899 u14 14) u78 78),Z436⟩,⟨Z1114,(R u57 Z2929 57),Z6022,Z1114⟩,⟨(R (R Z1549 u78 78) u96 96),Z3566,(R Z6526 u28 28),(R (R Z1549 u78 78) u96 96)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z2196,(R Z4722 u124 124),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z595 u80 80),Z2693,(R Z5492 u48 48),(R Z595 u80 80)⟩,⟨(R Z1229 u96 96),(R u121 (R u106 Z2978 106) 121),Z6150,(R Z1229 u96 96)⟩,⟨Z1814,Z3691,(R (R Z6662 u104 104) u111 111),Z1814⟩⟩,⟨⟨(R u68 Z174 68),Z2318,(R (R Z4811 u14 14) u78 78),(R u68 Z174 68)⟩,⟨Z895,(R u117 Z2748 117),(R Z5699 u124 124),Z895⟩,⟨Z1338,(R u57 (R u53 Z3123 53) 57),Z6262,Z1338⟩,⟨(R u68 Z1864 68),Z3803,(R (R Z6998 u30 30) u111 111),(R u68 Z1864 68)⟩⟩,⟨⟨(R Z329 u79 79),(R u106 Z2391 106),(R (R (R Z4876 u14 14) u48 48) u78 78),(R Z329 u79 79)⟩,⟨(R u68 Z1010 68),(R u53 Z2822 53),(R Z5852 u48 48),(R u68 Z1010 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R u64 Z3265 64),(R Z6414 u31 31),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z1974 u104 104),(R (R (R Z4022 u14 14) u48 48) u78 78),(R Z7490 u28 28),(R Z1974 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z2024 u104 104) u111 111),(R (R Z4036 u14 14) u78 78),(R (R (R Z7675 u24 24) u104 104) u111 111)⟩,⟨(R u68 Z366 68),(R u15 Z2421 15),(R (R (R Z4884 u14 14) u48 48) u78 78),(R u68 Z366 68)⟩,⟨(R u53 Z1027 53),(R u117 Z2843 117),(R Z5866 u124 124),(R u53 Z1027 53)⟩,⟨(R (R Z1470 u30 30) u31 31),(R u64 (R u32 Z3279 32) 64),Z6442,(R (R Z1470 u30 30) u31 31)⟩⟩,⟨⟨(R u4 (R u1 Z38 1) 4),(R u106 Z2175 106),Z4506,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u15 Z512 15),Z2611,Z5163,(R u15 Z512 15)⟩,⟨Z1126,(R u121 Z2936 121),(R Z6058 u28 28),Z1126⟩,⟨(R (R Z1600 u79 79) u96 96),Z3578,(R Z6594 u31 31),(R (R Z1600 u79 79) u96 96)⟩⟩,⟨⟨(R u68 Z163 68),Z2224,(R (R (R Z4765 u14 14) u78 78) u124 124),(R u68 Z163 68)⟩,⟨(R (R Z648 u78 78) u79 79),(R Z2717 u124 124),Z5577,(R (R Z648 u78 78) u79 79)⟩,⟨(R u57 Z1248 57),(R u57 Z3002 57),Z6182,(R u57 Z1248 57)⟩,⟨(R u4 Z1827 4),Z3726,Z6694,(R u4 Z1827 4)⟩⟩,⟨⟨(R u65 Z212 65),Z2346,(R (R (R Z4842 u14 14) u48 48) u78 78),(R u65 Z212 65)⟩,⟨Z935,(R u117 Z2780 117),Z5748,Z935⟩,⟨(R Z1367 u31 31),Z3158,Z6350,(R Z1367 u31 31)⟩,⟨(R u117 Z1905 117),Z3841,(R Z7185 u111 111),(R u117 Z1905 117)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2033,(R (R Z4044 u14 14) u78 78),(R u65 Z24 65)⟩,⟨(R u1 Z392 1),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R (R (R Z4888 u14 14) u48 48) u78 78),(R u1 Z392 1)⟩,⟨(R u117 Z1056 117),(R u64 Z2876 64),Z5958,(R u117 Z1056 117)⟩,⟨Z1498,Z3353,(R (R Z6494 u28 28) u30 30),Z1498⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u106 Z2184 106),Z4642,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z545 u79 79),Z2660,Z5308,(R Z545 u79 79)⟩,⟨Z1163,(R u121 Z2942 121),Z6094,Z1163⟩,⟨(R u65 Z1703 65),Z3594,(R Z6630 u104 104),(R u65 Z1703 65)⟩⟩,⟨⟨(R u68 Z167 68),(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u68 Z167 68)⟩,⟨(R u16 (R u15 Z709 15) 16),(R u117 Z2738 117),(R Z5584 u124 124),(R u16 (R u15 Z709 15) 16)⟩,⟨(R u121 Z1279 121),(R u57 Z3015 57),Z6206,(R u121 Z1279 121)⟩,⟨(R u4 Z1837 4),Z3737,(R Z6907 u30 30),(R u4 Z1837 4)⟩⟩,⟨⟨(R (R Z249 u8 8) u14 14),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z4852 u14 14) u48 48) u78 78),(R (R Z249 u8 8) u14 14)⟩,⟨Z970,(R u117 Z2784 117),(R Z5814 u124 124),Z970⟩,⟨Z1374,(R Z3208 u128 128),Z6370,Z1374⟩,⟨Z1924,Z3868,(R (R Z7245 u28 28) u111 111),Z1924⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 (R u106 Z2112 106) 121),(R Z4242 u124 124),(R u65 Z29 65)⟩,⟨(R u65 Z427 65),(R u121 (R u117 Z2538 117) 121),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u65 Z427 65)⟩,⟨Z1076,(R (R Z2910 u104 104) u128 128),Z6002,Z1076⟩,⟨Z1535,Z3413,(R Z6514 u28 28),Z1535⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u106 Z2188 106),(R Z4698 u124 124),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z586 68),Z2668,Z5410,(R u68 Z586 68)⟩,⟨Z1212,(R u57 Z2950 57),Z6138,Z1212⟩,⟨Z1761,Z3620,Z6646,Z1761⟩⟩,⟨⟨(R u68 Z171 68),(R Z2293 u124 124),(R (R (R Z4806 u14 14) u48 48) u78 78),(R u68 Z171 68)⟩,⟨Z859,(R u117 Z2744 117),Z5678,Z859⟩,⟨Z1328,(R u64 Z3069 64),Z6242,Z1328⟩,⟨(R u68 Z1854 68),Z3763,(R Z6929 u111 111),(R u68 Z1854 68)⟩⟩,⟨⟨(R Z280 u78 78),(R u106 Z2380 106),(R (R Z4872 u14 14) u78 78),(R Z280 u78 78)⟩,⟨(R u68 Z1004 68),(R u117 Z2789 117),(R Z5849 u48 48),(R u68 Z1004 68)⟩,⟨Z1423,(R (R Z3260 u111 111) u128 128),Z6394,Z1423⟩,⟨Z1968,(R (R Z3992 u14 14) u78 78),(R (R Z7334 u24 24) u31 31),Z1968⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2128 121),Z4346,(R u65 Z33 65)⟩,⟨(R (R (R Z462 u12 12) u14 14) u42 42),Z2560,(R (R Z4900 u14 14) u78 78),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨Z1116,(R u121 Z2930 121),Z6030,Z1116⟩,⟨(R (R Z1550 u78 78) u96 96),Z3570,(R Z6538 u30 30),(R (R Z1550 u78 78) u96 96)⟩⟩,⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),Z2198,(R Z4726 u124 124),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨Z599,(R Z2713 u124 124),Z5501,Z599⟩,⟨(R Z1233 u96 96),(R u121 Z2979 121),(R Z6158 u111 111),(R Z1233 u96 96)⟩,⟨Z1815,Z3692,(R Z6666 u104 104),Z1815⟩⟩,⟨⟨(R u65 Z202 65),Z2321,(R (R (R Z4819 u14 14) u48 48) u78 78),(R u65 Z202 65)⟩,⟨Z908,(R u117 Z2751 117),Z5703,Z908⟩,⟨Z1339,(R u121 (R u117 Z3136 117) 121),Z6266,Z1339⟩,⟨(R u53 Z1874 53),Z3806,(R (R Z7024 u104 104) u111 111),(R u53 Z1874 53)⟩⟩,⟨⟨Z330,(R u15 Z2414 15),(R (R Z4879 u14 14) u78 78),Z330⟩,⟨(R u68 Z1012 68),(R u117 Z2833 117),Z5855,(R u68 Z1012 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R u64 (R u32 Z3268 32) 64),Z6418,(R (R Z1445 u96 96) u124 124)⟩,⟨Z1977,(R (R (R Z4023 u14 14) u48 48) u78 78),(R (R Z7501 u24 24) u28 28),Z1977⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2026 u104 104),(R (R (R Z4038 u14 14) u78 78) u124 124),(R (R Z7690 u28 28) u30 30)⟩,⟨(R u68 Z372 68),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z4885 u14 14) u48 48) u78 78),(R u68 Z372 68)⟩,⟨(R u53 Z1032 53),(R u117 Z2846 117),(R Z5869 u124 124),(R u53 Z1032 53)⟩,⟨(R (R Z1471 u30 30) u31 31),(R u64 (R u32 Z3282 32) 64),(R (R Z6450 u24 24) u28 28),(R (R Z1471 u30 30) u31 31)⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),(R u106 Z2177 106),(R Z4528 u48 48),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z540 u79 79),Z2623,(R Z5176 u48 48),(R Z540 u79 79)⟩,⟨Z1127,(R u121 Z2937 121),(R Z6062 u30 30),Z1127⟩,⟨(R (R Z1602 u79 79) u96 96),Z3579,(R Z6606 u104 104),(R (R Z1602 u79 79) u96 96)⟩⟩,⟨⟨(R u68 Z164 68),(R Z2236 u111 111),(R (R Z4766 u14 14) u78 78),(R u68 Z164 68)⟩,⟨(R (R Z649 u78 78) u79 79),(R u53 Z2735 53),(R Z5578 u124 124),(R (R Z649 u78 78) u79 79)⟩,⟨(R u121 Z1265 121),(R u57 Z3003 57),(R Z6190 u28 28),(R u121 Z1265 121)⟩,⟨(R u4 Z1831 4),Z3727,(R Z6702 u111 111),(R u4 Z1831 4)⟩⟩,⟨⟨(R u65 Z213 65),(R Z2347 u111 111),(R (R Z4843 u14 14) u78 78),(R u65 Z213 65)⟩,⟨Z964,(R u117 Z2781 117),(R Z5800 u48 48),Z964⟩,⟨Z1368,(R Z3205 u128 128),(R Z6354 u24 24),Z1368⟩,⟨(R u117 Z1909 117),Z3854,(R (R Z7229 u24 24) u31 31),(R u117 Z1909 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2052 u8 8) u48 48),(R (R Z4046 u14 14) u78 78),(R u65 Z25 65)⟩,⟨(R u65 Z415 65),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R Z4890 u14 14) u78 78),(R u65 Z415 65)⟩,⟨(R u117 Z1058 117),(R (R Z2906 u104 104) u128 128),Z5974,(R u117 Z1058 117)⟩,⟨Z1499,Z3355,(R Z6502 u28 28),Z1499⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R u106 Z2185 106),(R Z4666 u48 48),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z574 68),Z2665,Z5325,(R u68 Z574 68)⟩,⟨Z1164,(R u121 Z2943 121),Z6106,Z1164⟩,⟨Z1712,Z3595,Z6634,Z1712⟩⟩,⟨⟨(R u68 Z168 68),(R (R (R Z2268 u12 12) u42 42) u48 48),(R (R Z4782 u14 14) u78 78),(R u68 Z168 68)⟩,⟨(R u16 (R u15 Z710 15) 16),(R u117 Z2740 117),(R Z5673 u48 48),(R u16 (R u15 Z710 15) 16)⟩,⟨(R (R Z1310 u28 28) u30 30),(R u121 Z3036 121),Z6214,(R (R Z1310 u28 28) u30 30)⟩,⟨(R u4 Z1838 4),Z3739,(R Z6914 u111 111),(R u4 Z1838 4)⟩⟩,⟨⟨(R (R Z250 u8 8) u14 14),(R u106 Z2375 106),(R (R (R Z4856 u14 14) u78 78) u124 124),(R (R Z250 u8 8) u14 14)⟩,⟨(R u4 Z973 4),(R u117 Z2786 117),(R Z5821 u48 48),(R u4 Z973 4)⟩,⟨Z1375,Z3255,Z6374,Z1375⟩,⟨Z1935,Z3875,(R (R Z7254 u30 30) u111 111),Z1935⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 (R u106 Z2115 106) 121),Z4246,(R u65 Z30 65)⟩,⟨(R u65 Z428 65),(R u121 (R u117 Z2544 117) 121),(R (R Z4896 u14 14) u78 78),(R u65 Z428 65)⟩,⟨Z1105,(R (R Z2911 u104 104) u128 128),(R Z6006 u104 104),Z1105⟩,⟨Z1544,Z3538,(R Z6518 u28 28),Z1544⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z2189,Z4702,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z587 68),Z2671,Z5462,(R u68 Z587 68)⟩,⟨Z1221,(R u57 Z2955 57),Z6142,Z1221⟩,⟨Z1782,Z3647,(R Z6654 u104 104),Z1782⟩⟩,⟨⟨(R u68 Z172 68),Z2299,(R (R Z4809 u14 14) u78 78),(R u68 Z172 68)⟩,⟨Z864,(R u117 Z2745 117),Z5693,Z864⟩,⟨Z1336,(R Z3076 u28 28),(R Z6250 u28 28),Z1336⟩,⟨(R u68 Z1859 68),Z3789,(R (R Z6973 u24 24) u31 31),(R u68 Z1859 68)⟩⟩,⟨⟨(R u15 Z301 15),(R u106 Z2385 106),(R (R (R Z4873 u14 14) u78 78) u124 124),(R u15 Z301 15)⟩,⟨(R u68 Z1006 68),(R u53 Z2818 53),(R (R Z5850 u48 48) u124 124),(R u68 Z1006 68)⟩,⟨(R Z1441 u96 96),(R (R Z3261 u111 111) u128 128),(R Z6402 u24 24),(R Z1441 u96 96)⟩,⟨Z1970,(R (R Z3996 u14 14) u78 78),(R (R Z7343 u28 28) u30 30),Z1970⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u106 Z2163 106),(R Z4358 u124 124),(R u65 Z34 65)⟩,⟨(R u106 Z470 106),Z2576,(R (R (R Z4901 u14 14) u78 78) u124 124),(R u106 Z470 106)⟩,⟨Z1118,(R u121 Z2932 121),Z6034,Z1118⟩,⟨Z1592,Z3574,(R Z6562 u30 30),Z1592⟩⟩,⟨⟨(R u68 Z160 68),Z2207,Z4730,(R u68 Z160 68)⟩,⟨(R u15 Z615 15),(R Z2714 u124 124),Z5540,(R u15 Z615 15)⟩,⟨(R Z1234 u96 96),(R u121 (R u106 Z2980 106) 121),Z6162,(R Z1234 u96 96)⟩,⟨Z1817,Z3696,Z6674,Z1817⟩⟩,⟨⟨(R u65 Z206 65),(R Z2342 u111 111),(R (R Z4822 u14 14) u78 78),(R u65 Z206 65)⟩,⟨Z913,(R u117 Z2752 117),(R Z5718 u48 48),Z913⟩,⟨(R (R Z1363 u28 28) u31 31),(R u121 (R u117 Z3142 117) 121),(R Z6270 u104 104),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u53 Z1879 53),Z3823,(R Z7176 u24 24),(R u53 Z1879 53)⟩⟩,⟨⟨(R Z332 u79 79),(R u15 Z2416 15),(R (R (R Z4880 u14 14) u78 78) u124 124),(R Z332 u79 79)⟩,⟨(R u68 Z1013 68),(R u117 Z2834 117),Z5858,(R u68 Z1013 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R u64 (R u32 Z3271 32) 64),Z6422,(R (R Z1446 u96 96) u124 124)⟩,⟨Z1982,(R (R Z4028 u14 14) u78 78),(R Z7580 u28 28),Z1982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2027 u104 104) u111 111),(R (R (R Z4039 u14 14) u78 78) u124 124),(R (R Z7715 u28 28) u111 111)⟩,⟨Z387,(R (R (R Z2502 u80 80) u104 104) u111 111),(R (R (R (R Z4886 u14 14) u48 48) u78 78) u124 124),Z387⟩,⟨(R u53 Z1038 53),(R u117 Z2847 117),Z5871,(R u53 Z1038 53)⟩,⟨Z1476,Z3337,(R Z6462 u24 24),Z1476⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R u106 Z2180 106),Z4546,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z541 u79 79),Z2635,Z5283,(R Z541 u79 79)⟩,⟨(R (R Z1151 u24 24) u31 31),(R u121 Z2938 121),Z6070,(R (R Z1151 u24 24) u31 31)⟩,⟨(R (R Z1604 u79 79) u96 96),Z3591,(R Z6618 u111 111),(R (R Z1604 u79 79) u96 96)⟩⟩,⟨⟨(R u68 Z165 68),Z2239,(R (R (R Z4777 u14 14) u48 48) u78 78),(R u68 Z165 68)⟩,⟨(R u16 (R u15 Z706 15) 16),(R u53 Z2736 53),Z5579,(R u16 (R u15 Z706 15) 16)⟩,⟨(R u121 Z1268 121),(R u57 Z3013 57),(R Z6194 u30 30),(R u121 Z1268 121)⟩,⟨(R u4 Z1834 4),Z3729,Z6901,(R u4 Z1834 4)⟩⟩,⟨⟨(R u65 Z214 65),Z2348,(R (R Z4844 u14 14) u78 78),(R u65 Z214 65)⟩,⟨Z966,(R u117 Z2782 117),Z5809,Z966⟩,⟨Z1372,(R Z3206 u128 128),(R Z6358 u28 28),Z1372⟩,⟨(R u117 Z1911 117),Z3860,(R (R Z7238 u28 28) u30 30),(R u117 Z1911 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z2056 u8 8) u48 48),(R (R Z4048 u14 14) u78 78),(R u65 Z26 65)⟩,⟨(R u65 Z418 65),(R u57 (R u53 Z2512 53) 57),(R (R (R Z4891 u14 14) u78 78) u124 124),(R u65 Z418 65)⟩,⟨(R u117 Z1064 117),(R Z2908 u104 104),(R Z5986 u28 28),(R u117 Z1064 117)⟩,⟨Z1531,Z3359,(R Z6506 u28 28),Z1531⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u106 Z2186 106),(R Z4682 u124 124),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z580 68),Z2666,Z5371,(R u68 Z580 68)⟩,⟨Z1178,(R u121 Z2945 121),(R Z6122 u24 24),Z1178⟩,⟨(R u106 Z1749 106),Z3596,Z6638,(R u106 Z1749 106)⟩⟩,⟨⟨(R u68 Z169 68),(R u106 Z2269 106),(R (R (R Z4792 u14 14) u48 48) u78 78),(R u68 Z169 68)⟩,⟨(R u16 (R u15 Z712 15) 16),(R u117 Z2741 117),Z5676,(R u16 (R u15 Z712 15) 16)⟩,⟨Z1325,(R u121 Z3037 121),(R Z6222 u111 111),Z1325⟩,⟨(R u68 Z1848 68),Z3741,(R Z6920 u24 24),(R u68 Z1848 68)⟩⟩,⟨⟨(R Z275 u78 78),Z2376,(R (R Z4857 u14 14) u78 78),(R Z275 u78 78)⟩,⟨(R u4 Z980 4),(R u117 Z2787 117),(R Z5845 u48 48),(R u4 Z980 4)⟩,⟨Z1391,(R (R Z3258 u111 111) u128 128),(R Z6378 u104 104),Z1391⟩,⟨Z1939,(R (R Z3986 u14 14) u78 78),(R (R Z7262 u31 31) u111 111),Z1939⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z2121 121),(R Z4302 u124 124),(R u65 Z31 65)⟩,⟨(R u65 Z431 65),(R u121 (R u117 Z2550 117) 121),(R (R (R Z4898 u14 14) u78 78) u124 124),(R u65 Z431 65)⟩,⟨Z1113,(R u57 Z2928 57),Z6010,Z1113⟩,⟨(R (R Z1547 u78 78) u96 96),Z3540,(R (R Z6522 u28 28) u111 111),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z2194,Z4714,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z592 68),Z2677,Z5479,(R u68 Z592 68)⟩,⟨Z1224,(R u121 Z2977 121),(R Z6146 u104 104),Z1224⟩,⟨Z1787,Z3684,(R Z6658 u104 104),Z1787⟩⟩,⟨⟨(R u68 Z173 68),Z2316,(R (R (R Z4810 u14 14) u78 78) u124 124),(R u68 Z173 68)⟩,⟨Z882,(R u117 Z2747 117),Z5698,Z882⟩,⟨Z1337,(R u57 (R u53 Z3122 53) 57),(R Z6254 u30 30),Z1337⟩,⟨(R u68 Z1860 68),Z3792,(R (R Z6989 u28 28) u111 111),(R u68 Z1860 68)⟩⟩,⟨⟨(R Z328 u79 79),(R u106 Z2386 106),(R (R Z4874 u14 14) u78 78),(R Z328 u79 79)⟩,⟨(R u68 Z1008 68),(R u53 Z2819 53),(R (R Z5851 u48 48) u124 124),(R u68 Z1008 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z3263 u111 111),(R Z6410 u30 30),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z1971 u104 104),(R (R Z4016 u14 14) u78 78),(R (R Z7367 u31 31) u111 111),(R Z1971 u104 104)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u106 Z2166 106),Z4362,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u106 Z482 106),Z2602,(R (R (R Z4902 u14 14) u78 78) u124 124),(R u106 Z482 106)⟩,⟨Z1124,(R u121 Z2933 121),Z6038,Z1124⟩,⟨Z1594,Z3575,(R Z6570 u31 31),Z1594⟩⟩,⟨⟨(R u68 Z161 68),Z2212,(R (R (R Z4761 u14 14) u48 48) u78 78),(R u68 Z161 68)⟩,⟨(R (R Z646 u78 78) u79 79),Z2715,Z5557,(R (R Z646 u78 78) u79 79)⟩,⟨(R u57 Z1239 57),(R u121 (R u106 Z2982 106) 121),Z6170,(R u57 Z1239 57)⟩,⟨Z1818,Z3721,(R Z6678 u111 111),Z1818⟩⟩,⟨⟨(R u65 Z207 65),(R Z2344 u111 111),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u65 Z207 65)⟩,⟨Z914,(R u53 Z2759 53),Z5723,Z914⟩,⟨(R (R Z1364 u28 28) u31 31),(R u121 (R u117 Z3148 117) 121),Z6274,(R (R Z1364 u28 28) u31 31)⟩,⟨(R u53 Z1885 53),Z3830,(R Z7177 u28 28),(R u53 Z1885 53)⟩⟩,⟨⟨(R Z333 u79 79),(R u15 Z2419 15),(R (R Z4881 u14 14) u78 78),(R Z333 u79 79)⟩,⟨(R u68 Z1015 68),(R u117 Z2835 117),(R Z5860 u124 124),(R u68 Z1015 68)⟩,⟨Z1447,(R u64 (R u32 Z3273 32) 64),(R Z6426 u104 104),Z1447⟩,⟨Z1984,(R (R Z4032 u14 14) u78 78),(R Z7586 u28 28),Z1984⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10837 ok10837)
