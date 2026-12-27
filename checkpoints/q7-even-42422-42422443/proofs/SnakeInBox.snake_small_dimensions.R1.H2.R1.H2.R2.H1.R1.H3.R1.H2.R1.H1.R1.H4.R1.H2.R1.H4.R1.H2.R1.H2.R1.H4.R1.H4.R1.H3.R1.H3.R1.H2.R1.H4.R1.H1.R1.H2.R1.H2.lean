import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s36654 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326247) (lf 6493893502061884063756) (lf 90117)) (node (lf 1297089471455625232) (lf 112159246647372) (lf 7010510435711887654948) (lf 1297089471455625232)) (node (lf 104465954111648) (lf 94566053969964) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332690051161) (lf 1035953265466703956) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1253521) (lf 3359063) (lf 6051252710184853962766) (lf 1253521)) (node (lf 12416589993) (lf 8456503301) (lf 7969876242132420296752) (lf 12416589993)) (node (lf 5167996939) (lf 837768493180338228) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642281) (lf 1022395190134030348) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879587985) (lf 3187075) (lf 7969849205141493235732) (lf 11879587985)) (node (lf 8781505959783715651726) (lf 117658348077110) (lf 8117540284307098763344) (lf 8781505959783715651726)) (node (lf 1071978771065127054) (lf 7516880950) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13577312604388730732592) (lf 1022438071759241238) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 50031738707979) (lf 95666438012974) (lf 7305649331493499338784) (lf 50031738707979)) (node (lf 31339772698647) (lf 783720899605282860) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 102263037886522) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884496544902398014) (lf 1022431476434206768) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1138823) (lf 3473717) (lf 7674566187574735667212) (lf 1138823)) (node (lf 55528894341157) (lf 125353251864660) (lf 990882084149493796) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 1026916379263418414) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843875) (lf 117655261151318) (lf 843875) (lf 843875))) (node (node (lf 11476770955) (lf 3162463) (lf 8117360104038119899150) (lf 11476770955)) (node (lf 12550758563) (lf 126452897808486) (lf 8117450199120411656248) (lf 12550758563)) (node (lf 44535388872717) (lf 98963563380788) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 972854491970469900) (lf 909355) (lf 909355))) (node (node (lf 7748434236364146507923) (lf 10603986951) (lf 7305631311597431685142) (lf 7748434236364146507923)) (node (lf 11879686313) (lf 102265185566778) (lf 11879686313) (lf 11879686313)) (node (lf 5704933443) (lf 126450683084854) (lf 5704933443) (lf 5704933443)) (node (lf 2023635) (lf 1022439171539320858) (lf 2023635) (lf 2023635))) (node (node (lf 102815008776331) (lf 1026919680013271092) (lf 7305703374689027883040) (lf 102815008776331)) (node (lf 11511308765289616048152) (lf 963864884029079596) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103971162662587912732344344) (lf 112157702914124) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227913) (lf 990893081346408504) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1220741) (lf 3244349) (lf 8191147079233580695564) (lf 1220741)) (node (lf 30239724199971) (lf 1026938371845161046) (lf 6789194543922755797030) (lf 30239724199971)) (node (lf 13490512067) (lf 95663954755630) (lf 13490512067) (lf 13490512067)) (node (lf 134705812644005) (lf 8486529214475047567450) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11611021453) (lf 3424615) (lf 8117540248023215046670) (lf 11611021453)) (node (lf 130304007577765) (lf 94568603877420) (lf 972891874627551292) (lf 130304007577765)) (node (lf 114912724033677) (lf 98964100350004) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986468854513834) (lf 1022431474152505358) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10256777044238889312262) (lf 918828890909671468) (lf 972859988790181910) (lf 10256777044238889312262)) (node (lf 12550824083) (lf 10604183636) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076869) (lf 8043699252721969889338) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 972865487086747680) (lf 2023543) (lf 2023543))) (node (node (lf 87971266199692) (lf 125353251864630) (lf 891800691847692320) (lf 87971266199692)) (node (lf 94905178124557991190806554) (lf 8412634126500250615852) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357895706) (lf 1035940071327137868) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195157) (lf 124809468690492) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598023) (lf 3293511) (lf 8560172032700990390284) (lf 598023)) (node (lf 3288670247) (lf 119854284357639) (lf 8191327237512327004198) (lf 3288670247)) (node (lf 5973352521) (lf 95665968119854) (lf 5973352521) (lf 5973352521)) (node (lf 135805324288167) (lf 126452293746784) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214731791) (lf 3441009) (lf 8191075026037589147668) (lf 2214731791)) (node (lf 91277957943850287122169870) (lf 95668115734574) (lf 8560226103384309628990) (lf 91277957943850287122169870)) (node (lf 16040730823) (lf 102262098051126) (lf 16040730823) (lf 16040730823)) (node (lf 8523751535) (lf 1022431474555158548) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825475609) (lf 94566053412869) (lf 8560289131788860375062) (lf 3825475609)) (node (lf 99517816152213) (lf 126454441230432) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 963872581281824826) (lf 52232641372183) (lf 52232641372183)) (node (lf 66527500640313) (lf 1022413883576811558) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122608365592731) (lf 102263507779642) (lf 8560172043696106668064) (lf 122608365592731)) (node (lf 69823216705583) (lf 981879283209945132) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853197) (lf 1026938369496236116) (lf 14832853197) (lf 14832853197)) (node (lf 3244321) (lf 1022438074980466758) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155655) (lf 3522861) (lf 8117234002149041668108) (lf 155655)) (node (lf 1335331) (lf 112159246712908) (lf 792723698397610020) (lf 1335331)) (node (lf 13356277955) (lf 6862999539014284247086) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 126451354222676) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1646745) (lf 3211609) (lf 720654009731645454) (lf 1646745)) (node (lf 3154485291) (lf 1035953265466703877) (lf 7969930285327948841008) (lf 3154485291)) (node (lf 13758980291) (lf 837768494790950964) (lf 13758980291) (lf 13758980291)) (node (lf 128108541542600) (lf 1022405085738827788) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1204243) (lf 3383707) (lf 8117540251321749930004) (lf 1204243)) (node (lf 62125695688749) (lf 126454441230390) (lf 8560280156475442823248) (lf 62125695688749)) (node (lf 62127843418129) (lf 117654187327542) (lf 62127843418129) (lf 62127843418129)) (node (lf 974947) (lf 1022407285701640218) (lf 974947) (lf 974947))) (node (node (lf 1270064576834265098) (lf 95666572345390) (lf 8191093047033168429088) (lf 1270064576834265098)) (node (lf 93696104730989123407855638) (lf 7527082324569524437036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 1026922978078392378) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195139) (lf 1022439173015715888) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3211577) (lf 8560009903114404757516) (lf 1204363)) (node (lf 99517413499043) (lf 7516880901) (lf 8560145024297365651492) (lf 99517413499043)) (node (lf 125907840311491) (lf 8043618181331607306286) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 1026938370301657174) (lf 1892579) (lf 1892579))) (node (node (lf 13624270987) (lf 3440993) (lf 972855590743670798) (lf 13624270987)) (node (lf 26941055131661) (lf 126452293746693) (lf 8191327247407931654200) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 963869282746941492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 614443) (lf 1022398488803180558) (lf 614443) (lf 614443))) (node (node (lf 10182836929063844724740) (lf 10604290160) (lf 8191075027137100775446) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 981896879556739148) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 1035953265466703926) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 792721501991600160) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868939) (lf 98964972961844) (lf 8191147090228696973344) (lf 120409073868939)) (node (lf 1531963) (lf 94566053494828) (lf 1531963) (lf 1531963)) (node (lf 119311374549144) (lf 963882476886474828) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178765) (lf 104460248924220) (lf 3178765) (lf 3178765)))) (node (node (node (lf 122887) (lf 3547567) (lf 8191183108030599725068) (lf 122887)) (node (lf 88859811084653856798556166) (lf 117656804786262) (lf 8560118003799113007142) (lf 88859811084653856798556166)) (node (lf 15503777987) (lf 95665565368366) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229092) (lf 1035947768579670106) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1171471) (lf 3228009) (lf 5903633724897170210836) (lf 1171471)) (node (lf 1062946280693907620) (lf 94568604106796) (lf 990910671452045372) (lf 1062946280693907620)) (node (lf 130305886822541) (lf 1026919679140855860) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194605) (lf 1044959917650018318) (lf 7584194605) (lf 7584194605))) (node (node (lf 7895918115861830975622) (lf 981879285692973100) (lf 8117423158830949711894) (lf 7895918115861830975622)) (node (lf 31339638579221) (lf 1026938373388664918) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 918836586081779770) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 1044959918857977888) (lf 8121147447) (lf 8121147447))) (node (node (lf 120956615032972) (lf 8926462006) (lf 999887084515196960) (lf 120956615032972)) (node (lf 104466155454618) (lf 963864884029325356) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610245001371) (lf 8486529206778466173004) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326229) (lf 891817186468347966) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335897) (lf 3457357) (lf 8191327223218675843084) (lf 335897)) (node (lf 3825541157) (lf 119855828156506) (lf 8117396151526836600880) (lf 3825541157)) (node (lf 14027399367) (lf 95665565597742) (lf 14027399367) (lf 14027399367)) (node (lf 8781695141208057757862) (lf 1035953266137808996) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473613) (lf 3391859) (lf 7969732111551181389844) (lf 3288473613)) (node (lf 105015240155303) (lf 837768497341087796) (lf 8191345265104976052286) (lf 105015240155303)) (node (lf 16040730767) (lf 963882476215304246) (lf 16040730767) (lf 16040730767)) (node (lf 8523735087) (lf 1022401787874983958) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805780631) (lf 94566926499884) (lf 7969732114849716273178) (lf 10805780631)) (node (lf 828761849185206420) (lf 1035953269224816740) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110882003) (lf 963872582892437562) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543862660726840) (lf 1022424878693253158) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 122608365592719) (lf 102263642112058) (lf 8191246169420499304480) (lf 122608365592719)) (node (lf 12819226783) (lf 981879285223211052) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 117656200593492) (lf 1826911) (lf 1826911)) (node (lf 3359011) (lf 1022438075651555408) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 286731) (lf 3178801) (lf 7969669056758351577100) (lf 286731)) (node (lf 11208532131) (lf 117656804573268) (lf 828752495416639524) (lf 11208532131)) (node (lf 14161600707) (lf 810743597954924590) (lf 14161600707) (lf 14161600707)) (node (lf 53332555735073) (lf 8456634452) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1006739467) (lf 3342681) (lf 8117288046444081840142) (lf 1006739467)) (node (lf 3959775243) (lf 125351842578439) (lf 8560262124484747264048) (lf 3959775243)) (node (lf 1794251) (lf 918833286473154612) (lf 1794251) (lf 1794251)) (node (lf 128108541313192) (lf 1022418279878557708) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5570207763) (lf 3506559) (lf 8117261029244364079126) (lf 5570207763)) (node (lf 62125695672337) (lf 918836589168787514) (lf 8560289170271767347292) (lf 62125695672337)) (node (lf 12396716465226405969936) (lf 117656200593462) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811059) (lf 84669039607834) (lf 811059) (lf 811059))) (node (node (lf 14698143899) (lf 98961684070407) (lf 7674593220167616217120) (lf 14698143899)) (node (lf 1515577) (lf 810742497369554988) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 102262635364410) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326211) (lf 855785090914435128) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3359035) (lf 7674584201973245181964) (lf 1597587)) (node (lf 125905692598437) (lf 8926462036) (lf 8560172045895129923620) (lf 125905692598437)) (node (lf 1026932878448541828) (lf 837765196658720814) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139018789) (lf 117655798153302) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42332338626571) (lf 3375461) (lf 8117423154432903200782) (lf 42332338626571)) (node (lf 33538124849165) (lf 8926511216) (lf 936853181466918972) (lf 33538124849165)) (node (lf 100344827939109294114897932) (lf 981883681256456244) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941707) (lf 1022407284896333838) (lf 1941707) (lf 1941707))) (node (node (lf 12147925139) (lf 10604306552) (lf 7305658333195195957270) (lf 12147925139)) (node (lf 3959873587) (lf 112160790216780) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 126451354222646) (lf 14698569923) (lf 14698569923)) (node (lf 8121131093) (lf 87967574491168) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832378011) (lf 98965107228724) (lf 7305739403486046912544) (lf 14832378011)) (node (lf 34638576115755) (lf 837764095133827116) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564262040) (lf 963882478899740748) (lf 14564262040) (lf 14564262040)) (node (lf 3293453) (lf 108858295500860) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1171591) (lf 3227973) (lf 972854491232043020) (lf 1171591)) (node (lf 127005338427555) (lf 117656804900950) (lf 1044926379994873894) (lf 127005338427555)) (node (lf 1646665) (lf 981880382721572910) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 119855224062042) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387275) (lf 3359083) (lf 6051252713483388846100) (lf 96216999387275)) (node (lf 1062946280693858444) (lf 95668115259438) (lf 1044957166320730172) (lf 1062946280693858444)) (node (lf 8707800064226900869260) (lf 1035926878798266420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941733) (lf 1022408384810631188) (lf 1941733) (lf 1941733))) (node (node (lf 1253401) (lf 1026915281966759980) (lf 8191246163922941165590) (lf 1253401)) (node (lf 31339638464533) (lf 117658348404822) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 981886979388637242) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798679) (lf 90166597746724) (lf 7986798679) (lf 7986798679))) (node (node (lf 105014166282391) (lf 102263507550266) (lf 7969849211738563002400) (lf 105014166282391)) (node (lf 33539064504365) (lf 1035922479140995116) (lf 33539064504365) (lf 33539064504365)) (node (lf 990912328639266970) (lf 1035940071998275660) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 1044959920871243838) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187975) (lf 3260753) (lf 7969660050658608447502) (lf 1187975)) (node (lf 7046897705) (lf 126450683084805) (lf 972874282441343024) (lf 7046897705)) (node (lf 14564270277) (lf 98962489393204) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243941) (lf 125352782200932) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436219409) (lf 3539315) (lf 7231952420594004721684) (lf 5436219409)) (node (lf 131403519221903) (lf 98966650486836) (lf 8117540277710028996676) (lf 131403519221903)) (node (lf 16040845511) (lf 112157702848566) (lf 16040845511) (lf 16040845511)) (node (lf 62129856913489) (lf 1022413882503069718) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12416393365) (lf 95666571755566) (lf 8117504225823265783834) (lf 12416393365)) (node (lf 1098977826827436180) (lf 126454441312358) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110881943) (lf 8486484160886587736122) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007675) (lf 1022439172344627238) (lf 1007675) (lf 1007675))) (node (node (lf 8191210140627843104910) (lf 112159246417996) (lf 8191291205416773091360) (lf 8191210140627843104910)) (node (lf 12819308705) (lf 94566053838892) (lf 12819308705) (lf 12819308705)) (node (lf 69825364451415) (lf 119854284357716) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227941) (lf 1022438076188426328) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 6789122472035066576908) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 119855827861588) (lf 8560118002699601379364) (lf 12013854883)) (node (lf 46734412161093) (lf 95663149203502) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600452128) (lf 981902374027870294) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 2885902347) (lf 3473755) (lf 7969732108252646506510) (lf 2885902347)) (node (lf 11611234443) (lf 125353252077668) (lf 1044936275599523896) (lf 11611234443)) (node (lf 1679437) (lf 963869282075836468) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 1022421578413490188) (lf 893003) (lf 893003))) (node (node (lf 14161191059) (lf 102265185689658) (lf 6493974572352735019030) (lf 14161191059)) (node (lf 11216124826914660876304) (lf 102265185370170) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912656949392) (lf 119854284357686) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007267) (lf 1022425977399590938) (lf 2007267) (lf 2007267))) (node (node (lf 14698111115) (lf 981883683873701940) (lf 6789194540624220913696) (lf 14698111115)) (node (lf 66524279119897) (lf 810742498980167724) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426865737) (lf 981896874993287244) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 1022431476971077688) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3506491) (lf 8191102043237306908684) (lf 172037)) (node (lf 8412526037914533249156) (lf 9060728916) (lf 8117540260117842952228) (lf 8412526037914533249156)) (node (lf 12027736542807803314182) (lf 918829989548884014) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678058756990325784612) (lf 1035947767908532314) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 81000834017446539126980612) (lf 3506533) (lf 8117459183229922230286) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 9060728952) (lf 990899676335603772) (lf 97318390292645)) (node (lf 112713566560397) (lf 981883683269722164) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 78071969841166) (lf 1958059) (lf 1958059))) (node (node (lf 47832447000599) (lf 810742499852582956) (lf 7674674279463350894614) (lf 47832447000599)) (node (lf 12550840499) (lf 10603987028) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369477) (lf 8456634422) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852433461) (lf 1022424878290599968) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805747853) (lf 6442893317) (lf 8191183119025716002848) (lf 10805747853)) (node (lf 94905178124558541550665770) (lf 837764097147093036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909840411) (lf 981896876469731404) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 118753900298300) (lf 3260687) (lf 3260687)))) (node (node (node (lf 57349) (lf 3162439) (lf 7674701295563557027852) (lf 57349)) (node (lf 1035923583082487942) (lf 1026940570868416602) (lf 7969876236634862157862) (lf 1035923583082487942)) (node (lf 7047028807) (lf 1026916379263762478) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798886) (lf 125352379449440) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11745353871) (lf 3506539) (lf 7010483405318030360596) (lf 11745353871)) (node (lf 26941189316623) (lf 963865988372807726) (lf 7969885257028256448574) (lf 26941189316623)) (node (lf 14027415751) (lf 981886979388424246) (lf 14027415751) (lf 14027415751)) (node (lf 1941677) (lf 124804502355988) (lf 1941677) (lf 1941677))) (node (node (lf 5972893719) (lf 1035922479140667399) (lf 8117540252421261557782) (lf 5972893719)) (node (lf 93091568007182266614972436) (lf 119857371545690) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 65427317923927) (lf 102262098264122) (lf 65427317923927) (lf 65427317923927)) (node (lf 16577773782) (lf 1022425978070679588) (lf 16577773782) (lf 16577773782))) (node (node (lf 105014032031895) (lf 102263507648570) (lf 7674728328156437577760) (lf 105014032031895)) (node (lf 173726931255340) (lf 8043744281021662281772) (lf 173726931255340) (lf 173726931255340)) (node (lf 53332555817037) (lf 112158642667596) (lf 53332555817037) (lf 53332555817037)) (node (lf 3195163) (lf 1022438074846249028) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1187973) (lf 3424597) (lf 7969669057857863204878) (lf 1187973)) (node (lf 15637749927) (lf 7516979207) (lf 7969849220534656024624) (lf 15637749927)) (node (lf 15638143177) (lf 98964502659124) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227497) (lf 126452293894246) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14026940559) (lf 3424633) (lf 8560117993903508357140) (lf 14026940559)) (node (lf 105015105872015) (lf 98966650732596) (lf 8117504250012521594950) (lf 105015105872015)) (node (lf 1071978771065159878) (lf 119852807913526) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13577312605488510992464) (lf 1022425977131155478) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14564139161) (lf 95666437881902) (lf 6493992592248802672672) (lf 14564139161)) (node (lf 31339772796951) (lf 10604232816) (lf 31339772796951) (lf 31339772796951)) (node (lf 118211661586583) (lf 1026922976333529146) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975096895) (lf 96763667513392) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 158331889188880) (lf 1026932874152804428) (lf 8560262115688654241824) (lf 158331889188880)) (node (lf 12416589985) (lf 1026915281496997932) (lf 12416589985) (lf 12416589985)) (node (lf 122610245099679) (lf 126450683084884) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211559) (lf 1044959922616074328) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3375405) (lf 7674485122781442850828) (lf 155653)) (node (lf 1297089471455625232) (lf 112158239719429) (lf 7969741127546529169444) (lf 1297089471455625232)) (node (lf 4765294659) (lf 94566456623148) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051153) (lf 125351842578516) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1384593) (lf 3424599) (lf 6125039686479826386958) (lf 1384593)) (node (lf 15637815465) (lf 8926511200) (lf 8560172052492199690288) (lf 15637815465)) (node (lf 6107521091) (lf 8412553066105004310580) (lf 6107521091) (lf 6107521091)) (node (lf 108807456308923179341512744) (lf 1022398488668962828) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14027071633) (lf 3219847) (lf 7969930269934786052116) (lf 14027071633)) (node (lf 8781505959783715618958) (lf 119857371365430) (lf 8191327260602071187536) (lf 8781505959783715618958)) (node (lf 1071978770662473870) (lf 8053751862) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 974965) (lf 1022439171270885398) (lf 974965) (lf 974965))) (node (node (lf 1270046982567772170) (lf 95665028186119) (lf 7674584212968361459744) (lf 1270046982567772170)) (node (lf 34638307581975) (lf 783720901618548780) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 8486529196882861523002) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14093884496544365527102) (lf 972874283179769904) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204359) (lf 3522869) (lf 7969714092754625363980) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 125351037140999) (lf 7674701308757696561188) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 1035923578652377134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811075) (lf 117655798022230) (lf 811075) (lf 811075))) (node (node (lf 13624254603) (lf 3318163) (lf 7674674275065304383502) (lf 13624254603)) (node (lf 12550758539) (lf 126451891093509) (lf 7969930289725995352120) (lf 12550758539)) (node (lf 51132727140365) (lf 98964100251700) (lf 51132727140365) (lf 51132727140365)) (node (lf 811083) (lf 1022435872064864268) (lf 811083) (lf 811083))) (node (node (lf 1220629) (lf 10604306528) (lf 7674566193072293806102) (lf 1220629)) (node (lf 11879686289) (lf 102265185615930) (lf 11879686289) (lf 11879686289)) (node (lf 5704933395) (lf 7516979254) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 1044959918455324698) (lf 2023603) (lf 2023603))) (node (node (lf 120407194820747) (lf 1035926877187244037) (lf 7674638256163890004000) (lf 120407194820747)) (node (lf 12416622761) (lf 981879282806997036) (lf 12416622761) (lf 12416622761)) (node (lf 103972048106303450790821912) (lf 112158239785036) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260681) (lf 999900278990553144) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1351813) (lf 3277117) (lf 8560081960708442816524) (lf 1351813)) (node (lf 56628540137507) (lf 1035945570965700694) (lf 8117360117232259432486) (lf 56628540137507)) (node (lf 118210990497987) (lf 1026916379263664174) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108474179749) (lf 1026940569324912730) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13758505101) (lf 3457383) (lf 8191327224318187470862) (lf 13758505101)) (node (lf 130304007577741) (lf 963864888861179948) (lf 990906273405468732) (lf 130304007577741)) (node (lf 121510062301325) (lf 98964503003188) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 1022435872199081998) (lf 1941613) (lf 1941613))) (node (node (lf 118208171548823) (lf 918828887084204039) (lf 990874387568099350) (lf 118208171548823)) (node (lf 837768498751226002) (lf 10604232788) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 51133264076821) (lf 918836585008037946) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523817079) (lf 1022435873407041568) (lf 8523817079) (lf 8523817079))) (node (node (lf 990879889287708812) (lf 126450682740741) (lf 936836688792485920) (lf 990879889287708812)) (node (lf 105015911276699) (lf 918828889500385324) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584816600607743361050) (lf 112157703012428) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227925) (lf 127550328954940) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204817) (lf 3342663) (lf 8117459182130410602508) (lf 204817)) (node (lf 3825541159) (lf 119855828041818) (lf 8560262118987189125158) (lf 3825541159)) (node (lf 7047094345) (lf 1026916380605972526) (lf 7047094345) (lf 7047094345)) (node (lf 128108608413863) (lf 8053981280) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473615) (lf 3457393) (lf 8560009907512451268628) (lf 3288473615)) (node (lf 91277957943849737030778894) (lf 95668115800110) (lf 8117540274411494113342) (lf 91277957943849737030778894)) (node (lf 14027382927) (lf 102262634922038) (lf 14027382927) (lf 14027382927)) (node (lf 7584210991) (lf 972858890016981012) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972959257) (lf 94566926450732) (lf 6493974574551758274586) (lf 5972959257)) (node (lf 101716973625493) (lf 10604118112) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 8412679170193105797178) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466164312) (lf 1022418281623388198) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014031999119) (lf 102262098051079) (lf 7674737335355692335136) (lf 105014031999119)) (node (lf 69823216672815) (lf 8412697176895033917484) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853197) (lf 1035945568885194836) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 1022439174492110918) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286727) (lf 3359023) (lf 8191020978444014092300) (lf 286727)) (node (lf 2617548835) (lf 112158642372613) (lf 7969786163542802956324) (lf 2617548835)) (node (lf 13624713411) (lf 7896017207143898185774) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 126451891093588) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1646761) (lf 3227993) (lf 7305631307199385174030) (lf 1646761)) (node (lf 3959791659) (lf 1035953267547095140) (lf 8117504237917893689392) (lf 3959791659)) (node (lf 14698520779) (lf 837768495193604148) (lf 14698520779) (lf 14698520779)) (node (lf 128108541542568) (lf 1022407284762116108) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1543675923) (lf 3408255) (lf 8191327227616722354196) (lf 1543675923)) (node (lf 62125695688745) (lf 10604118070) (lf 8191345279398627213400) (lf 62125695688745)) (node (lf 62128917192777) (lf 1026938369496236086) (lf 62128917192777) (lf 62128917192777)) (node (lf 974931) (lf 1022408385213284378) (lf 974931) (lf 974931))) (node (node (lf 10671579283) (lf 837768495663366196) (lf 8560027928508030550048) (lf 10671579283)) (node (lf 93696104703966975552176150) (lf 810742496564248620) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 1035930176393625658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 1044959919931719728) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3227961) (lf 6789140486433576091660) (lf 1335435)) (node (lf 125905692565667) (lf 8926396500) (lf 7674728330355460833316) (lf 125905692565667)) (node (lf 918844288368394372) (lf 837765194645454894) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 1026938370838528086) (lf 1859779) (lf 1859779))) (node (node (lf 11476885643) (lf 3473761) (lf 990869989521588238) (lf 11476885643)) (node (lf 33538393350181) (lf 126452897923174) (lf 8191345261806441168952) (lf 33538393350181)) (node (lf 100344237589254090412032012) (lf 963869283820683316) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 109412288176133264657432618) (lf 1022399588314824718) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182981044251920580612) (lf 10604118023) (lf 8560009908611962896406) (lf 10182981044251920580612)) (node (lf 3959857203) (lf 112160790020172) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 125351842578486) (lf 14698602707) (lf 14698602707)) (node (lf 1108019663920054450) (lf 1022413883174158368) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8043618172539877081226) (lf 98964099989511) (lf 8560081971703559094304) (lf 8043618172539877081226)) (node (lf 34638710399003) (lf 94566456148012) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564376728) (lf 8412679180088710447180) (lf 14564376728) (lf 14564376728)) (node (lf 3195149) (lf 124807320944700) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3490115) (lf 855760899175579660) (lf 188423)) (node (lf 88859811120682653817520134) (lf 117655797940229) (lf 855775192826740774) (lf 88859811120682653817520134)) (node (lf 127008023044291) (lf 95665968021550) (lf 127008023044291) (lf 127008023044291)) (node (lf 8707908163813707907236) (lf 1035947769116541018) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1215980696489771014) (lf 3260777) (lf 6789077440436839301140) (lf 1215980696489771014)) (node (lf 8707655931444491223180) (lf 94568604172332) (lf 999917870841004092) (lf 8707655931444491223180)) (node (lf 130306960629901) (lf 1026919679543509044) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693645) (lf 1022399588717477908) (lf 7315693645) (lf 7315693645))) (node (node (lf 963853893275631750) (lf 981879285827190828) (lf 8191210135125922136086) (lf 963853893275631750)) (node (lf 33538661834789) (lf 1035945572643422294) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762089264516544363790356) (lf 918836586618650682) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523800679) (lf 1022408385884373028) (lf 8523800679) (lf 8523800679))) (node (node (lf 120957017686156) (lf 8053506055) (lf 7231979448788838760480) (lf 120957017686156)) (node (lf 104466155389082) (lf 981879282807242796) (lf 104466155389082) (lf 104466155389082)) (node (lf 999920078253867210) (lf 1026932872743518284) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162391) (lf 1022431477373730878) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598041) (lf 3490125) (lf 8191345237617185357836) (lf 598041)) (node (lf 7046766629) (lf 125351037239301) (lf 8560118009296671146032) (lf 7046766629)) (node (lf 14564270279) (lf 95665968250926) (lf 14564270279) (lf 14564270279)) (node (lf 9076843046387410583718) (lf 1035953266674679908) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957261) (lf 3424627) (lf 8560027921910960783380) (lf 5435957261)) (node (lf 97318524477583) (lf 918833290633904180) (lf 8560289153779092930622) (lf 97318524477583)) (node (lf 14966939847) (lf 981896874993221686) (lf 14966939847) (lf 14966939847)) (node (lf 1958119) (lf 1022405086409916438) (lf 1958119) (lf 1958119))) (node (node (lf 12416393367) (lf 94566456066055) (lf 7674638252865355120666) (lf 12416393367)) (node (lf 1098979476296319140) (lf 125354929684580) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441748119) (lf 963872583295090746) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496542763149099064) (lf 1022425978204897318) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7010483411371519295630) (lf 112155823800325) (lf 8560181050895361425440) (lf 7010483411371519295630)) (node (lf 105015911243935) (lf 1026915279752134700) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332690034775) (lf 119853210615892) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391779) (lf 1022439175163199568) (lf 3391779) (lf 3391779))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 8191029985643268849676) (lf 548875)) (node (lf 11476967587) (lf 119852807913477) (lf 7231952429390097743908) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 810743598491795502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 8456699988) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1812045835) (lf 3359067) (lf 8191075022739054264334) (lf 1812045835)) (node (lf 11745468587) (lf 125353386180708) (lf 8191345257408394657840) (lf 11745468587)) (node (lf 1663115) (lf 918833287546896436) (lf 1663115) (lf 1663115)) (node (lf 128108407095464) (lf 76972458213388) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1812127763) (lf 3539327) (lf 8191048005539336503318) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 102265185271866) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396716473473078722576) (lf 119853210615862) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 679987) (lf 124804905009178) (lf 679987) (lf 679987))) (node (node (lf 12550627475) (lf 98965106884660) (lf 7969741125347505913888) (lf 12550627475)) (node (lf 66524279136309) (lf 8412526040109193527340) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 102263038017594) (lf 66526963769431) (lf 66526963769431)) (node (lf 3416479) (lf 1022421581366280248) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 3391803) (lf 7969732107153134878732) (lf 1597603)) (node (lf 125906229502117) (lf 9060679764) (lf 8117459195324550135844) (lf 125906229502117)) (node (lf 1026932878649892996) (lf 918829987132964910) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 64328208785445) (lf 117656200806486) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 42334217707533) (lf 3391845) (lf 7305793436785970806798) (lf 42334217707533)) (node (lf 90673421238059478307651620) (lf 8456634375) (lf 972881979022753852) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 8412697181293080428596) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941675) (lf 1022408384407977998) (lf 1941675) (lf 1941675))) (node (node (lf 12147957909) (lf 10604290174) (lf 8191102048734865047574) (lf 12147957909)) (node (lf 3691405347) (lf 112160790265932) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 126451891093558) (lf 14698569875) (lf 14698569875)) (node (lf 8121131061) (lf 124805307662368) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403094669) (lf 8926167094) (lf 7674674284960909033504) (lf 10403094669)) (node (lf 34638576115739) (lf 8412553061706957799468) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794139) (lf 981896875395989580) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 124807857881148) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1237127) (lf 3260741) (lf 990868890009960460) (lf 1237127)) (node (lf 783718705347707014) (lf 119855693693018) (lf 7969849215037097885734) (lf 783718705347707014)) (node (lf 4899528773) (lf 981880383795314734) (lf 4899528773) (lf 4899528773)) (node (lf 65427989127207) (lf 119855224127578) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11745239183) (lf 3391851) (lf 6493974571253223391252) (lf 11745239183)) (node (lf 1433647) (lf 837765198806204462) (lf 7674728344649111994430) (lf 1433647)) (node (lf 8707854109071898132620) (lf 98964100481076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 1022413882368851988) (lf 15906676941) (lf 15906676941))) (node (node (lf 1677910037) (lf 1026915279751708679) (lf 7969930271034297679894) (lf 1677910037)) (node (lf 33538661720085) (lf 119857371414618) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400518164) (lf 102261024522298) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798647) (lf 124805576097828) (lf 7986798647) (lf 7986798647))) (node (node (lf 122606352326807) (lf 102263641767994) (lf 8117423164328507850784) (lf 122606352326807)) (node (lf 1423171021246464044) (lf 94565516869676) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 999919527894007962) (lf 1035940072535146572) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293463) (lf 1022425980218163268) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253511) (lf 3342673) (lf 5903633721598635327502) (lf 1253511)) (node (lf 11342766245) (lf 126450683084807) (lf 999895880608219184) (lf 11342766245)) (node (lf 15638012101) (lf 1026919677798301748) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755045) (lf 125352782266468) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731956877) (lf 3252619) (lf 7969822183543728963604) (lf 9731956877)) (node (lf 105015105904807) (lf 1026919681690992692) (lf 8191327254005001420868) (lf 105015105904807)) (node (lf 14966907023) (lf 112158239719478) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913457) (lf 82470016352278) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14563877013) (lf 837765197128482862) (lf 8560226083593100328986) (lf 14563877013)) (node (lf 1098979476296204436) (lf 126454441377894) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311441649815) (lf 981886980865081402) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007261) (lf 1044959919260631078) (lf 2007261) (lf 2007261))) (node (node (lf 8191210140627843072142) (lf 963882479503720524) (lf 8560226086891635212320) (lf 8191210140627843072142)) (node (lf 1564857) (lf 94566456492076) (lf 1564857) (lf 1564857)) (node (lf 1576329145255452762) (lf 119854821228628) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3260709) (lf 999917871176597592) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 720652910220017676) (lf 1138821)) (node (lf 12013887651) (lf 8926265428) (lf 882795691481989156) (lf 12013887651)) (node (lf 55530505183301) (lf 963865983540707374) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738332016672) (lf 981902374564741206) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 5033385995) (lf 3490139) (lf 8117315068041846112270) (lf 5033385995)) (node (lf 11745452195) (lf 125353386295396) (lf 7969849224932702535736) (lf 11745452195)) (node (lf 44535388921925) (lf 981883680853753908) (lf 44535388921925) (lf 44535388921925)) (node (lf 909411) (lf 1022424876948422668) (lf 909411) (lf 909411))) (node (node (lf 10403111059) (lf 10604306516) (lf 6789122477532624715798) (lf 10403111059)) (node (lf 11879702701) (lf 1026922980225876026) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 119854821228598) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 1022431474957811738) (lf 2007251) (lf 2007251))) (node (node (lf 14698373275) (lf 98964972765236) (lf 792721499374354464) (lf 14698373275)) (node (lf 11511025036863824265240) (lf 810742499382820908) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426865689) (lf 112156629172300) (lf 66526426865689) (lf 66526426865689)) (node (lf 3383707) (lf 972878681226281016) (lf 3383707) (lf 3383707)))) (node (node (node (lf 303109) (lf 3522875) (lf 6789194529629104635916) (lf 303109)) (node (lf 8412526040113556504708) (lf 981902375571374166) (lf 8191327236412815376420) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 918829989951537198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 119854284406874) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887797121270329483268) (lf 3539301) (lf 8560181040999756775438) (lf 9887797121270329483268)) (node (lf 97318390292621) (lf 94568603631660) (lf 1044942872669356092) (lf 97318390292621)) (node (lf 121509793849485) (lf 1026919677798645812) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859787) (lf 124804099702798) (lf 1859787) (lf 1859787))) (node (node (lf 10256632912558071889926) (lf 810742499986800684) (lf 7969822184643240591382) (lf 10256632912558071889926)) (node (lf 12148170915) (lf 125354929586260) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369429) (lf 8456699958) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007269) (lf 891800693793931296) (lf 2007269) (lf 2007269))) (node (node (lf 14832378005) (lf 8926265398) (lf 8560118000500578123808) (lf 14832378005)) (node (lf 94905178124558541550665754) (lf 918828887621337132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 50033349713947) (lf 981896877006602316) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 124809065988156) (lf 3293455) (lf 3293455)))) (node (node (node (lf 139271) (lf 3211591) (lf 7969849200743446724620) (lf 139271)) (node (lf 1035923583015338118) (lf 1035947767908483077) (lf 7969885243834116915238) (lf 1035923583015338118)) (node (lf 5436416069) (lf 1035923578652721198) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563297027211302) (lf 125352782102624) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 6420178585566483398790) (lf 3285391) (lf 7674566191972782178324) (lf 6420178585566483398790)) (node (lf 34637904994319) (lf 981880386882322478) (lf 8117459209618201296958) (lf 34637904994319)) (node (lf 14966989003) (lf 102261024309302) (lf 14966989003) (lf 14966989003)) (node (lf 15906480301) (lf 1022421578950361108) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797333) (lf 94565516541957) (lf 8191327228716233981974) (lf 2214797333)) (node (lf 93091568025196665124454420) (lf 119857371611226) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775720983) (lf 102262635135034) (lf 52232775720983) (lf 52232775720983)) (node (lf 66528440295481) (lf 1022431475628900388) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 122606218076311) (lf 102261024309255) (lf 7969876233336327274528) (lf 122606218076311)) (node (lf 1564735) (lf 963864884700430380) (lf 1564735) (lf 1564735)) (node (lf 51133398294605) (lf 112158642733132) (lf 51133398294605) (lf 51133398294605)) (node (lf 3277083) (lf 1022439174357893188) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253509) (lf 3473749) (lf 8117243010447808053262) (lf 1253509)) (node (lf 11879653541) (lf 9060614240) (lf 8117423173124600873008) (lf 11879653541)) (node (lf 8560262142083443769540) (lf 7527109350565335220276) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738633) (lf 8456700016) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715085) (lf 3449251) (lf 972858889278554132) (lf 10805715085)) (node (lf 7010555477762724118670) (lf 102265185058870) (lf 8117540278809540624454) (lf 7010555477762724118670)) (node (lf 999913480043151502) (lf 6443139126) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13577312605488510992432) (lf 1022431474689376278) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7969822190145161576596) (lf 95663954444295) (lf 6789140497428692369440) (lf 7969822190145161576596)) (node (lf 34638441930791) (lf 10604232824) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976533143) (lf 1035930175722487866) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826438225983) (lf 124806381404208) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1297089471455625232) (lf 1026932874287022156) (lf 8191345248612301635616) (lf 1297089471455625232)) (node (lf 1515697) (lf 1035922479812231212) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 7516979284) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 1022439175968505948) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548869) (lf 3440941) (lf 7969633027961332547596) (lf 548869)) (node (lf 1319071) (lf 112159112495180) (lf 8117315080136474017828) (lf 1319071)) (node (lf 5570601027) (lf 94566456688684) (lf 5570601027) (lf 5570601027)) (node (lf 53332690051105) (lf 125352379449428) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1646737) (lf 3490135) (lf 6493974567954688507918) (lf 1646737)) (node (lf 15637881001) (lf 8456503303) (lf 7969885249331675054128) (lf 15637881001)) (node (lf 6107521035) (lf 8486340042399976734772) (lf 6107521035) (lf 6107521035)) (node (lf 108807751456828358694338600) (lf 1022399588180606988) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14027202705) (lf 3416479) (lf 8117504222524730900500) (lf 14027202705)) (node (lf 8781505959233624260750) (lf 10603986998) (lf 8560262142076933308496) (lf 8781505959233624260750)) (node (lf 1712209) (lf 8456405046) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 1044959918186889238) (lf 958563) (lf 958563))) (node (node (lf 1270064574753816586) (lf 95666438078510) (lf 7969732118148251156512) (lf 1270064574753816586)) (node (lf 65425170161703) (lf 810742494550982700) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061571222) (lf 1026922977138868282) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457101795695841518534718) (lf 1022435874480783408) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335431) (lf 3359031) (lf 8117288045344570212364) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 125353386082388) (lf 7969849213937586257956) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 95665565122606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811043) (lf 117656200675414) (lf 811043) (lf 811043))) (node (node (lf 10403045515) (lf 3375457) (lf 7969822180245194080270) (lf 10403045515)) (node (lf 6862972516324592599178) (lf 126452763656294) (lf 8117504242315940200504) (lf 6862972516324592599178)) (node (lf 51132458639373) (lf 98964502904884) (lf 51132458639373) (lf 51132458639373)) (node (lf 811051) (lf 1022439170599796748) (lf 811051) (lf 811051))) (node (node (lf 46732801122323) (lf 126454441230341) (lf 7969714098252183502870) (lf 46732801122323)) (node (lf 797232803100295312) (lf 112160789921868) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107619411) (lf 8053850166) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 1022407286104293408) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 98964972896308) (lf 7969786161343779700768) (lf 120409073901723)) (node (lf 12416622745) (lf 94564442882092) (lf 12416622745) (lf 12416622745)) (node (lf 103972048137830297584074776) (lf 112158642438220) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3293449) (lf 1022439173552586808) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3309885) (lf 7231952416195958210572) (lf 1613957)) (node (lf 56628540203047) (lf 117656670568534) (lf 8560081975002093977638) (lf 56628540203047)) (node (lf 15503794375) (lf 1035923578652622894) (lf 15503794375) (lf 15503794375)) (node (lf 134705543946405) (lf 1026940569861783642) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13758734477) (lf 3178857) (lf 8560262105793049591822) (lf 13758734477)) (node (lf 130303739076749) (lf 981879287370694700) (lf 999913472794427452) (lf 130303739076749)) (node (lf 130306155323533) (lf 8486529193584326639668) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 1022438071222370318) (lf 7584194661) (lf 7584194661))) (node (node (lf 118208171532435) (lf 94566926155820) (lf 999881586957058070) (lf 118208171532435)) (node (lf 1482805) (lf 981902377114878038) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 8412634134196832010298) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 1022438072430329888) (lf 8121147495) (lf 8121147495))) (node (node (lf 120957017735316) (lf 8926396470) (lf 972865486348320800) (lf 120957017735316)) (node (lf 105015911211163) (lf 918828890037256236) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825607806998102042) (lf 112158239883340) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277077) (lf 127558583386172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335889) (lf 3375437) (lf 7969930265536739541004) (lf 335889)) (node (lf 7046766631) (lf 119855828107354) (lf 828759092486406192) (lf 7046766631)) (node (lf 7047159881) (lf 1026916381008625710) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394310) (lf 8456634464) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957263) (lf 3482023) (lf 738671706776043540) (lf 5435957263)) (node (lf 97318524510375) (lf 95668115849262) (lf 8191327250706466537534) (lf 97318524510375)) (node (lf 16040845521) (lf 102263037575222) (lf 16040845521) (lf 16040845521)) (node (lf 8523735143) (lf 1022435872601735188) (lf 8523735143) (lf 8523735143))) (node (node (lf 5973155865) (lf 94566053412871) (lf 7969714100451206758426) (lf 5973155865)) (node (lf 134702591025317) (lf 10604183648) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 8486466146488078221370) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466164280) (lf 91266109374502) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606218043535) (lf 102263507845178) (lf 7969885240535582031904) (lf 122606218043535)) (node (lf 12819325103) (lf 981879284283686956) (lf 12819325103) (lf 12819325103)) (node (lf 1810651) (lf 117655261069396) (lf 1810651) (lf 1810651)) (node (lf 3293473) (lf 1044959921408114758) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 548871) (lf 3440943) (lf 5903633720499123699724) (lf 548871)) (node (lf 2885984291) (lf 112158642372615) (lf 8191147092427720228900) (lf 2885984291)) (node (lf 14161584323) (lf 810743596881182766) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800657) (lf 126452293746772) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7379454317793767374980) (lf 3277145) (lf 7674566188674247294990) (lf 7379454317793767374980)) (node (lf 3959808043) (lf 1035953267681312868) (lf 8117540266714912718896) (lf 3959808043)) (node (lf 13758980235) (lf 918833285667848244) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 1022408384273760268) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812111379) (lf 3441023) (lf 8191345242015231868948) (lf 1812111379)) (node (lf 62125695688721) (lf 10604183606) (lf 8560280160873489334360) (lf 62125695688721)) (node (lf 62128917192721) (lf 1035945568885194806) (lf 62128917192721) (lf 62128917192721)) (node (lf 974899) (lf 1022413882771505178) (lf 974899) (lf 974899))) (node (node (lf 10671579275) (lf 918833288956182580) (lf 6494001599448057430048) (lf 10671579275)) (node (lf 93696104730989123407757334) (lf 7896017206044386557996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 1035930176930496570) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 101161714024504) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3277113) (lf 738667308729532428) (lf 1597579)) (node (lf 125906229436579) (lf 7516880903) (lf 7969876235535350530084) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 8412553062806469427246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 1026938371241181270) (lf 1859747) (lf 1859747))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 7674701296663068655630) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 8053981189) (lf 8560280143281303289912) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 963869284357554228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958125) (lf 1022401787338113038) (lf 1958125) (lf 1958125))) (node (node (lf 10182981059645284720644) (lf 10604306544) (lf 7969732112650693017622) (lf 10182981059645284720644)) (node (lf 3557187619) (lf 1026932875830526028) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 125352379449398) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 828750299010629664) (lf 2007157) (lf 2007157))) (node (node (lf 10805797013) (lf 98965107179572) (lf 828750296393383968) (lf 10805797013)) (node (lf 33539064487963) (lf 7527109346167288709164) (lf 33539064487963) (lf 33539064487963)) (node (lf 119311374549144) (lf 963882477960216652) (lf 119311374549144) (lf 119311374549144)) (node (lf 3244301) (lf 107758783856700) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3178821) (lf 882782497342455820) (lf 319495)) (node (lf 88859811120685952419553286) (lf 117656670634070) (lf 972868784883204134) (lf 88859811120685952419553286)) (node (lf 15503909063) (lf 963865984212058158) (lf 15503909063) (lf 15503909063)) (node (lf 9003056068993060733092) (lf 1035947769519194202) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9961448974183116652550) (lf 3309929) (lf 7969669061156398088212) (lf 9961448974183116652550)) (node (lf 1062946280693907596) (lf 94568604221484) (lf 1044953867785797692) (lf 1062946280693907596)) (node (lf 8707854109071898132676) (lf 1035926877858742324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 1022405086275698708) (lf 7315693613) (lf 7315693613))) (node (node (lf 963857191877664902) (lf 94564442800135) (lf 8191237156723686408214) (lf 963857191877664902)) (node (lf 33538930286629) (lf 117658348290134) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632852) (lf 918836587021303866) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800663) (lf 1022413883442593828) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521357615255) (lf 8926511158) (lf 7305766425083811184672) (lf 88521357615255)) (node (lf 102816283967642) (lf 94564443127852) (lf 102816283967642) (lf 102816283967642)) (node (lf 999920078253867162) (lf 1026932873280389196) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211543) (lf 972881979761164350) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598057) (lf 3178833) (lf 8560280119092047478796) (lf 598057)) (node (lf 3825606697) (lf 125351037239303) (lf 882802288551755824) (lf 3825606697)) (node (lf 15638012103) (lf 95665968316462) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 1035953267077333092) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 3473779) (lf 7010510426915794632724) (lf 3288604689)) (node (lf 131403519221927) (lf 98966650388532) (lf 7969930296323065118788) (lf 131403519221927)) (node (lf 13624729743) (lf 112156629106742) (lf 13624729743) (lf 13624729743)) (node (lf 16040911023) (lf 1022407285433204758) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563877015) (lf 810743599364210734) (lf 8117459189826991996954) (lf 14563877015)) (node (lf 1098979476296319124) (lf 125354929750116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610110881991) (lf 981886979791339578) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040507) (lf 1022431475763118118) (lf 1040507) (lf 1040507))) (node (node (lf 8191075032088930599054) (lf 112159112200268) (lf 7969930276531855818784) (lf 8191075032088930599054)) (node (lf 105015844126878) (lf 1035922479141093420) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825498701915) (lf 1026940568519524436) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178789) (lf 1044959922079203408) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 6051252709085342334988) (lf 286739)) (node (lf 12013838499) (lf 119855693643860) (lf 7969822192339821985828) (lf 12013838499)) (node (lf 1613893) (lf 810743598894448686) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 981902372954128470) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885787659) (lf 3391835) (lf 8560009904213916385294) (lf 2885787659)) (node (lf 11611234467) (lf 125353252028516) (lf 882806686598266936) (lf 11611234467)) (node (lf 14698504387) (lf 918833288083767348) (lf 14698504387) (lf 14698504387)) (node (lf 909421) (lf 124803965485068) (lf 909421) (lf 909421))) (node (node (lf 10134659219) (lf 126452897726469) (lf 6051252714582900473878) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 963872585442574394) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027432137) (lf 1026940568519524406) (lf 14027432137) (lf 14027432137)) (node (lf 111830139851395718072385586) (lf 1022421579353014298) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698111123) (lf 963869282075574277) (lf 8117315077937450762272) (lf 14698111123)) (node (lf 66524279136297) (lf 8486313016404165951532) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769429) (lf 102263038083130) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 1022424879901212728) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 8191093036038052151308) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 8926511188) (lf 7969930278730879074340) (lf 6641602578041397330052)) (node (lf 1630279) (lf 8043699246124900122670) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 117656200872022) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887652990688889487364) (lf 3424613) (lf 8560172033800502018062) (lf 9887652990688889487364)) (node (lf 90673421184014633310388236) (lf 9060728944) (lf 990896377800671292) (lf 90673421184014633310388236)) (node (lf 114912724082829) (lf 981883682330198068) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 1022413881966198798) (lf 1958115) (lf 1958115))) (node (node (lf 810731505810817156) (lf 10604306558) (lf 7969786155846221561878) (lf 810731505810817156)) (node (lf 3691405331) (lf 117658348077140) (lf 3691405331) (lf 3691405331)) (node (lf 981902380672499858) (lf 126452293746742) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852564565) (lf 855771896774901792) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832328853) (lf 9060384822) (lf 7969822190140798730272) (lf 14832328853)) (node (lf 34638576050203) (lf 837764096207568940) (lf 34638576050203) (lf 34638576050203)) (node (lf 52233044189211) (lf 8412697194487219961932) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211535) (lf 114355853721660) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1368199) (lf 3293509) (lf 999876089398919180) (lf 1368199)) (node (lf 8486285992611741450374) (lf 119855827910746) (lf 8117423167627042734118) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 981880384332185646) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 1035953265466703968) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10671480971) (lf 3441003) (lf 6789122476433113088020) (lf 10671480971)) (node (lf 34637904994347) (lf 918829992099020846) (lf 7969876249829001691198) (lf 34637904994347)) (node (lf 8707854107422429315212) (lf 98964503134260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1022418280415428628) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214797335) (lf 1026915282100977708) (lf 8117504223624242528278) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 1026940572411920474) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1026922976333430842) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1022421580024102948) (lf 7986667575) (lf 7986667575))) (node (node (lf 122608365609119) (lf 963872580610506757) (lf 8191210140623480274976) (lf 122608365609119)) (node (lf 173726931304500) (lf 94566053740588) (lf 173726931304500) (lf 173726931304500)) (node (lf 1810525) (lf 1035940072937799756) (lf 1810525) (lf 1810525)) (node (lf 3326231) (lf 1022431477776384068) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384583) (lf 3375445) (lf 7305586271203111387150) (lf 1384583)) (node (lf 11879653543) (lf 7516979205) (lf 1044931877553012784) (lf 11879653543)) (node (lf 14564335817) (lf 98963563135028) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642343) (lf 126451891175526) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715087) (lf 3375481) (lf 8117396136133673811988) (lf 10805715087)) (node (lf 96218744414351) (lf 98966650617908) (lf 8560262135479863541828) (lf 96218744414351)) (node (lf 16040648847) (lf 112158642372662) (lf 16040648847) (lf 16040648847)) (node (lf 62129722499121) (lf 124804636573718) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12416458905) (lf 95666437783598) (lf 8117540254620284813338) (lf 12416458905)) (node (lf 34638441930803) (lf 126454441427046) (lf 34638441930803) (lf 34638441930803)) (node (lf 135804250415255) (lf 981886981401952314) (lf 135804250415255) (lf 135804250415255)) (node (lf 1941725) (lf 828759095103651888) (lf 1941725) (lf 1941725))) (node (node (lf 8191210140077751713934) (lf 981896878013235276) (lf 8117540257918819696672) (lf 8191210140077751713934)) (node (lf 1564849) (lf 1026915280557473836) (lf 1564849) (lf 1564849)) (node (lf 1576329145255452758) (lf 119855223881812) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3309861) (lf 1022439175700070488) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 7231844329804901122060) (lf 1204357)) (node (lf 8338730055520019054755) (lf 6443139079) (lf 936838887815741476) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 981880382318624814) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 981902374967394390) (lf 1859683) (lf 1859683))) (node (node (lf 9597722763) (lf 3539291) (lf 7674638246268285353998) (lf 9597722763)) (node (lf 12550791339) (lf 126451354222597) (lf 8560145035292481929272) (lf 12550791339)) (node (lf 44535388921869) (lf 98962489638964) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007727) (lf 1022425976460066828) (lf 1007727) (lf 1007727))) (node (node (lf 12013723795) (lf 117658348478550) (lf 720658407778156566) (lf 12013723795)) (node (lf 11879702697) (lf 1035930179480633402) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 119855223881782) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 972862188551864346) (lf 2007219) (lf 2007219))) (node (node (lf 102815008776339) (lf 98962489376775) (lf 7010555469509138186272) (lf 102815008776339)) (node (lf 94300641405253634983526424) (lf 837764092583657516) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526963769417) (lf 1026932871938080844) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 1022435875017654328) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3178813) (lf 7969786150348663422988) (lf 565253)) (node (lf 8412526040113757855876) (lf 117654187327493) (lf 8191345250811324891172) (lf 8412526040113757855876)) (node (lf 12027736550504451858438) (lf 963865983540953134) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 130307766132933) (lf 119854821277786) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11610988683) (lf 3359079) (lf 7969930266636251168782) (lf 11610988683)) (node (lf 95119232770189) (lf 837764099294576684) (lf 972886377069330492) (lf 95119232770189)) (node (lf 121510062301381) (lf 1035926877187604532) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859755) (lf 1022424877082640398) (lf 1859755) (lf 1859755))) (node (node (lf 10256777027746147745798) (lf 94566925910060) (lf 8117396137233185439766) (lf 10256777027746147745798)) (node (lf 12148170899) (lf 126454441230420) (lf 12148170899) (lf 12148170899)) (node (lf 51132995625029) (lf 918836584202731578) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007221) (lf 1022425977802244128) (lf 2007221) (lf 2007221))) (node (node (lf 14832377997) (lf 6442893319) (lf 855771894291857440) (lf 14832377997)) (node (lf 94905178124558541550600218) (lf 7896125292435443646508) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961290) (lf 981896877409255500) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326223) (lf 120952923586620) (lf 3326223) (lf 3326223)))) (node (node (node (lf 204807) (lf 3227975) (lf 7674728317161321299980) (lf 204807)) (node (lf 1384489) (lf 119854284357637) (lf 7969930279830390702118) (lf 1384489)) (node (lf 5973286981) (lf 95665028595758) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777095) (lf 126451354222688) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187857) (lf 3375473) (lf 7969714097152671875092) (lf 1187857)) (node (lf 34637770711055) (lf 95668115603502) (lf 7969930293024530235454) (lf 34637770711055)) (node (lf 14027415695) (lf 1026922976333217846) (lf 14027415695) (lf 14027415695)) (node (lf 1957999) (lf 1022424877485293588) (lf 1957999) (lf 1957999))) (node (node (lf 3825410069) (lf 94566926385196) (lf 8191345243114743496726) (lf 3825410069)) (node (lf 101716973740197) (lf 119857371660378) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 102263037788218) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077785) (lf 1022439172210409508) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 105014032031887) (lf 102263641866298) (lf 8117450185926272122912) (lf 105014032031887)) (node (lf 34638576148527) (lf 963864886311043116) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332555767885) (lf 981902372551442516) (lf 53332555767885) (lf 53332555767885)) (node (lf 3178785) (lf 1044959921273897028) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384581) (lf 3490133) (lf 8191029986742780477454) (lf 1384581)) (node (lf 12416524453) (lf 8926462048) (lf 8560145030894435418160) (lf 12416524453)) (node (lf 1663051) (lf 7896044232040197341236) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 124807724097604) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879456909) (lf 3473785) (lf 990873288056471572) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 112160789856310) (lf 8191327255104513048646) (lf 8781505959783715651750)) (node (lf 1071971074081079438) (lf 125351037141046) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13577312605488510795824) (lf 972859989528608790) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269787) (lf 1026916381478387758) (lf 738678303845810208) (lf 1269787)) (node (lf 34638441930775) (lf 783720896786710572) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068439) (lf 102262098362426) (lf 135804653068439) (lf 135804653068439)) (node (lf 14093884496544902529118) (lf 1022424879364341808) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 158336117121048) (lf 1035940071326973957) (lf 8560280130087163756576) (lf 158336117121048)) (node (lf 1515681) (lf 1035922480349102124) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 8053850196) (lf 14967038111) (lf 14967038111)) (node (lf 3260711) (lf 1044959923018727518) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90119) (lf 3457325) (lf 8117206980551277395980) (lf 90119)) (node (lf 1319065) (lf 112158239719431) (lf 6789194542823244169252) (lf 1319065)) (node (lf 97322144410151951708749891) (lf 810743594062610478) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332690018385) (lf 125352782102612) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1384601) (lf 3178841) (lf 6789122473134578204686) (lf 1384601)) (node (lf 1400875) (lf 9060728928) (lf 8560181059691454447664) (lf 1400875)) (node (lf 1679563) (lf 837768494254080052) (lf 1679563) (lf 1679563)) (node (lf 128108608659657) (lf 1022401787203895308) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7674638256168252850316) (lf 3359103) (lf 8560226080294565445652) (lf 7674638256168252850316)) (node (lf 1450033) (lf 125354929586230) (lf 8191345275000580702288) (lf 1450033)) (node (lf 62128917192781) (lf 981902372551442486) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 1022405086678351898) (lf 958547) (lf 958547))) (node (node (lf 1270064576834265106) (lf 95666438127662) (lf 8117306070738196004896) (lf 1270064576834265106)) (node (lf 93696104730989123407855654) (lf 6862999537914772619308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 1026922977675739194) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 1022438073504071728) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3424567) (lf 8191075021639542636556) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 126450682986501) (lf 8117423166527531106340) (lf 88255274414891845003001860)) (node (lf 97926681115943859833552900) (lf 95665967775790) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876195) (lf 8486529212276024311894) (lf 1876195) (lf 1876195))) (node (node (lf 11476787339) (lf 3408225) (lf 936826793187835918) (lf 11476787339)) (node (lf 1417261) (lf 126452897874022) (lf 8117540271112959230008) (lf 1417261)) (node (lf 59928551661581) (lf 8043744285419708792884) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007659) (lf 1044959917515800588) (lf 1007659) (lf 1007659))) (node (node (lf 46732801155093) (lf 126454441500774) (lf 8117288050842128351254) (lf 46732801155093)) (node (lf 1466419) (lf 963882481047224396) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 8456503350) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 1022408385615937568) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 98964099989509) (lf 8117360113933724549152) (lf 120409073868947)) (node (lf 101716906541208) (lf 1026915279751790636) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564376776) (lf 8043744298613848326220) (lf 14564376776) (lf 14564376776)) (node (lf 3326217) (lf 1044959920468590648) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3350935) (lf 7969822179145682452492) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 117655261069319) (lf 8117396146029278461990) (lf 88858040197222780681601030)) (node (lf 14430036163) (lf 95665028497454) (lf 14430036163) (lf 14430036163)) (node (lf 9003074085041039229124) (lf 1026940570264436826) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7527046280383705464964) (lf 3211625) (lf 8560280120191559106574) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 94568603975724) (lf 1044949469739221052) (lf 792728653582860428)) (node (lf 121509793800333) (lf 1026919678603984948) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 1022439170734014478) (lf 7584194637) (lf 7584194637))) (node (node (lf 711652314142883974) (lf 963864884028997637) (lf 7969849206241004863510) (lf 711652314142883974)) (node (lf 31339638579237) (lf 117658348159062) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995510293) (lf 8486421110491804434490) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 1022439171941974048) (lf 8121147479) (lf 8121147479))) (node (node (lf 120957017735308) (lf 7516635143) (lf 990879885126238240) (lf 120957017735308)) (node (lf 104466155454634) (lf 918828890439909420) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610245066907) (lf 112158642536524) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293461) (lf 1022424880303865918) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598033) (lf 3440973) (lf 8117540246923703418892) (lf 598033)) (node (lf 3288670245) (lf 119855693938778) (lf 7231952435987167510576) (lf 3288670245)) (node (lf 13490512069) (lf 1035923579323858990) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394278) (lf 8456700000) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 3359091) (lf 7231862348601457147924) (lf 2214731789)) (node (lf 97318524510351) (lf 98966650142772) (lf 8560262132181328658494) (lf 97318524510351)) (node (lf 14966988943) (lf 112155823800374) (lf 14966988943) (lf 14966988943)) (node (lf 7449927727) (lf 1044959918052671508) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893333) (lf 94567060668460) (lf 8117288053041151606810) (lf 10268893333)) (node (lf 134702591025301) (lf 10604232800) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511405016791359471638) (lf 963872582355566650) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543863466033208) (lf 124805710315558) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 122608365592727) (lf 102263507894330) (lf 8117459193125526880288) (lf 122608365592727)) (node (lf 12819325087) (lf 981879284820557868) (lf 12819325087) (lf 12819325087)) (node (lf 1810637) (lf 117655797940308) (lf 1810637) (lf 1810637)) (node (lf 3326241) (lf 1022435876628267088) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155659) (lf 3457327) (lf 6051207673089068548108) (lf 155659)) (node (lf 87650737709102135901454371) (lf 112159246762060) (lf 8560081973902582349860) (lf 87650737709102135901454371)) (node (lf 13624729795) (lf 8412526041208705155118) (lf 13624729795) (lf 13624729795)) (node (lf 53332555800609) (lf 8053981268) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1138699) (lf 3293529) (lf 7969714093854136991758) (lf 1138699)) (node (lf 3959775267) (lf 125353251962980) (lf 8191327243009885143088) (lf 3959775267)) (node (lf 1663171) (lf 7896125296833490157620) (lf 1663171) (lf 1663171)) (node (lf 1049465172316979368) (lf 1022413881831981068) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3422724115) (lf 3473791) (lf 8560280123490093989908) (lf 3422724115)) (node (lf 62125695672361) (lf 10604232758) (lf 8560289168072744091736) (lf 62125695672361)) (node (lf 12396644407632368042000) (lf 117655797940278) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811091) (lf 1022418280818081818) (lf 811091) (lf 811091))) (node (node (lf 12550660251) (lf 98964972666932) (lf 6789149504627947126816) (lf 12550660251)) (node (lf 93696104730988573316399126) (lf 8043591158634331406380) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 1035930177333149754) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 124806918275128) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3309881) (lf 7305649320498383061004) (lf 1335443)) (node (lf 99517413531813) (lf 9060614228) (lf 8117450188125295378468) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 837765196256067630) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1035945570093285462) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3514795) (lf 7969849201842958352398) (lf 1155085)) (node (lf 33538393350157) (lf 8053981191) (lf 882809985133166652) (lf 33538393350157)) (node (lf 100344827939107644646129676) (lf 963869284760207412) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941731) (lf 1022405085873045518) (lf 1941731) (lf 1941731))) (node (node (lf 10268876947) (lf 10604290168) (lf 8191093041535610290198) (lf 10268876947)) (node (lf 3557187603) (lf 112160790151244) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 125352782102582) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 1022418281220735008) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805797005) (lf 98964973010996) (lf 7010591498306157215776) (lf 10805797005)) (node (lf 33539064422427) (lf 837764094328520748) (lf 33539064422427) (lf 33539064422427)) (node (lf 119311374549144) (lf 963882478497087564) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260685) (lf 124807723647036) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3195205) (lf 936825693676208140) (lf 581639)) (node (lf 96218610196643) (lf 117656804851798) (lf 990883183661121574) (lf 96218610196643)) (node (lf 8486466154191170060422) (lf 963865985822670894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 119854821408858) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1215997189231337478) (lf 3342697) (lf 8191029990041315360788) (lf 1215997189231337478)) (node (lf 1062944631225090188) (lf 810743601041932334) (lf 999920069864292412) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 1035926878395613236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 1022407285298987028) (lf 7315497005) (lf 7315497005))) (node (node (lf 963857191810515078) (lf 1026915279751708677) (lf 8117459187627968741398) (lf 963857191810515078)) (node (lf 33538930286613) (lf 117658348355670) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974708232082422267924) (lf 963872580610719802) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800631) (lf 1022418281489170468) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521357582479) (lf 9060728886) (lf 7674701306558673305632) (lf 88521357582479)) (node (lf 855786745484361882) (lf 1026915279752036396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253801626) (lf 1026932873683042380) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227927) (lf 1022435875420307518) (lf 3227927) (lf 3227927)))) (node (node (node (lf 79791760605869320014184452) (lf 3244369) (lf 7674512145478718750734) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 125353386082400) (lf 936845484885508144) (lf 7046832169)) (node (lf 14027399365) (lf 981883680853508148) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 125352379547748) (lf 1908841) (lf 1908841))) (node (node (lf 5436088337) (lf 3506547) (lf 7674638249566820237332) (lf 5436088337)) (node (lf 105015240155279) (lf 981883685417205812) (lf 8560226106682844512324) (lf 105015240155279)) (node (lf 14966939791) (lf 1026932871938015286) (lf 14966939791) (lf 14966939791)) (node (lf 1958063) (lf 1022408384944848918) (lf 1958063) (lf 1958063))) (node (node (lf 10805780629) (lf 95666437537838) (lf 7969930273233320935450) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 125354929799268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653084887) (lf 8412697184591615311930) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007707) (lf 972868785621631014) (lf 1007707) (lf 1007707))) (node (node (lf 8191210140627843104918) (lf 112155823800327) (lf 8117504229121800667168) (lf 8191210140627843104918)) (node (lf 12819308721) (lf 94565516967980) (lf 12819308721) (lf 12819308721)) (node (lf 69825498701911) (lf 1035947767908483156) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195173) (lf 990910671921840216) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3260721) (lf 6493974566855176880140) (lf 548883)) (node (lf 11476983971) (lf 119852807913479) (lf 8117396144929766834212) (lf 11476983971)) (node (lf 55531042021443) (lf 837765192095285294) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944728738600517664) (lf 8412697199984778100822) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1812062219) (lf 3440987) (lf 7674584203072756809742) (lf 1812062219)) (node (lf 12550774955) (lf 125353386246244) (lf 972878680487854136) (lf 12550774955)) (node (lf 14698504331) (lf 918833288486420532) (lf 14698504331) (lf 14698504331)) (node (lf 893027) (lf 855760901658624012) (lf 893027) (lf 893027))) (node (node (lf 10403094675) (lf 10604306486) (lf 6125039690877872898070) (lf 10403094675)) (node (lf 11216124826914795094032) (lf 981886983952089146) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14027432081) (lf 1035947767908483126) (lf 14027432081) (lf 14027432081)) (node (lf 2023669) (lf 1022424877887946778) (lf 2023669) (lf 2023669))) (node (node (lf 12550627467) (lf 981883683739484212) (lf 8560036935707285307424) (lf 12550627467)) (node (lf 66524279136281) (lf 810742498443296812) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287332377) (lf 963882476215369804) (lf 53332287332377) (lf 53332287332377)) (node (lf 3482023) (lf 1022425979412856888) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106501) (lf 3473723) (lf 8117315066942334484492) (lf 106501)) (node (lf 8412490009117514285188) (lf 8456404999) (lf 8117504231320823922724) (lf 8412490009117514285188)) (node (lf 12027664485213765386246) (lf 918829987938271278) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 107598678076773038304280612) (lf 1026940568519573594) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887797105876965343236) (lf 3457381) (lf 7969885230639977381902) (lf 9887797105876965343236)) (node (lf 90673421238057828838834188) (lf 8926511224) (lf 1044939574134423612) (lf 90673421238057828838834188)) (node (lf 121509793849541) (lf 981883682867068980) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958091) (lf 1022418280012775438) (lf 1958091) (lf 1958091))) (node (node (lf 1237015) (lf 783720902088310828) (lf 8191147084731138834454) (lf 1237015)) (node (lf 3959840787) (lf 119857371365460) (lf 3959840787) (lf 3959840787)) (node (lf 51133264076883) (lf 8053981238) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852564533) (lf 1022421579755667488) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832328845) (lf 119855827861558) (lf 8117396142730743578656) (lf 14832328845)) (node (lf 32439015923739) (lf 837764096744439852) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278171) (lf 8486484170782192386124) (lf 51133398278171) (lf 51133398278171)) (node (lf 3244303) (lf 124808529051708) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1630343) (lf 3342661) (lf 1044912086343712780) (lf 1630343)) (node (lf 1035920284480454790) (lf 1026940570734198874) (lf 8560145025396877279270) (lf 1035920284480454790)) (node (lf 5973286983) (lf 981880384734838830) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798918) (lf 125351842578528) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11745222795) (lf 3457387) (lf 720657308266528788) (lf 11745222795)) (node (lf 34637904994343) (lf 95668115505198) (lf 8117450202418946539582) (lf 34637904994343)) (node (lf 8707854109071898083468) (lf 98964503199796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941709) (lf 81370504724500) (lf 1941709) (lf 1941709))) (node (node (lf 3825410071) (lf 1035922479140667397) (lf 8191291199919214952470) (lf 3825410071)) (node (lf 93091568025198314593337364) (lf 1035947771666677850) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775721031) (lf 1035930175722389562) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 1022424878559035428) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421577519247) (lf 102261024309253) (lf 8560145022098342395936) (lf 87421577519247)) (node (lf 173726931304492) (lf 94566456393772) (lf 173726931304492) (lf 173726931304492)) (node (lf 53332555817045) (lf 112158240014412) (lf 53332555817045) (lf 53332555817045)) (node (lf 3162395) (lf 1022435875822960708) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1646727) (lf 3391829) (lf 7674521152677973508110) (lf 1646727)) (node (lf 12416524455) (lf 8926396512) (lf 7674701315354766327856) (lf 12416524455)) (node (lf 15638077641) (lf 98964100005940) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 126452293828710) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456911) (lf 3408249) (lf 8191183112428646236180) (lf 11879456911)) (node (lf 105015105904783) (lf 98966650683444) (lf 8191345268403510935620) (lf 105015105904783)) (node (lf 16040845455) (lf 117653516222518) (lf 16040845455) (lf 16040845455)) (node (lf 62129454063665) (lf 1022424877619511318) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563942553) (lf 95666572001326) (lf 8191327230915257237530) (lf 14563942553)) (node (lf 31339772796967) (lf 10604183664) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976631447) (lf 981886981804605498) (lf 122609976631447) (lf 122609976631447)) (node (lf 16376496348) (lf 1022418282294476848) (lf 16376496348) (lf 16376496348))) (node (node (lf 1318945) (lf 112159246516300) (lf 8191327234213792120864) (lf 1318945)) (node (lf 1564833) (lf 1026915281094344748) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 125351037239380) (lf 14967070935) (lf 14967070935)) (node (lf 3162407) (lf 999917872787210328) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 7305631306099873546252) (lf 1335429)) (node (lf 1351717) (lf 9060483156) (lf 972867685371576356) (lf 1351717)) (node (lf 55531042086981) (lf 95663954509870) (lf 55531042086981) (lf 55531042086981)) (node (lf 827491) (lf 1026938369496318038) (lf 827491) (lf 827491))) (node (node (lf 10403029131) (lf 3244381) (lf 7969786151448175050766) (lf 10403029131)) (node (lf 11745452171) (lf 126451354222599) (lf 7969876246530466807864) (lf 11745452171)) (node (lf 51132727140421) (lf 1026919677798547508) (lf 51132727140421) (lf 51132727140421)) (node (lf 909387) (lf 1022431474018287628) (lf 909387) (lf 909387))) (node (node (lf 14161207443) (lf 10603986949) (lf 7010483406417541988374) (lf 14161207443)) (node (lf 11879702673) (lf 102265185501242) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 125351037239350) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 1022435873004388378) (lf 2023651) (lf 2023651))) (node (node (lf 120407194820755) (lf 1026919677798285317) (lf 7231916398394055458848) (lf 120407194820755)) (node (lf 11511308765289750265880) (lf 94563637575724) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769369) (lf 1035940071327039564) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211529) (lf 990893079735795768) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3195197) (lf 8117360102938608271372) (lf 1155205)) (node (lf 1368103) (lf 117654187327495) (lf 8560280132286187012132) (lf 1368103)) (node (lf 12027736550504384708614) (lf 981880382318870574) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307766132901) (lf 119855223930970) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13758472331) (lf 3408231) (lf 8117504219226196017166) (lf 13758472331)) (node (lf 97318390243469) (lf 918828892587393068) (lf 990900775847247932) (lf 97318390243469)) (node (lf 130306155323589) (lf 98963563479092) (lf 130306155323589) (lf 130306155323589)) (node (lf 1663147) (lf 1022425976594284558) (lf 1663147) (lf 1663147))) (node (node (lf 84023517546404981246148614) (lf 837764097616855084) (lf 8191183113528157863958) (lf 84023517546404981246148614)) (node (lf 12550824099) (lf 10604118100) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 7896125300132025040954) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547829) (lf 1022431475360464928) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832279693) (lf 9060483126) (lf 882793492458733600) (lf 14832279693)) (node (lf 94905178115550791936065562) (lf 918828888426643500) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961242) (lf 1026932871938179148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178773) (lf 122052435230780) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335879) (lf 3260743) (lf 8117450174931155845132) (lf 335879)) (node (lf 2751782949) (lf 119855693824090) (lf 8117540261217354580006) (lf 2751782949)) (node (lf 7047028805) (lf 95665565466670) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777063) (lf 126451891093600) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1140973581) (lf 3408241) (lf 8117288049742616723476) (lf 1140973581)) (node (lf 91277957943850287122169894) (lf 1035923582410866734) (lf 8117504245614475083838) (lf 91277957943850287122169894)) (node (lf 14966988999) (lf 1035930175722176566) (lf 14966988999) (lf 14966988999)) (node (lf 7584211047) (lf 1022425976996937748) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972893717) (lf 94565516541959) (lf 8560280124589605617686) (lf 5972893717)) (node (lf 101716973740181) (lf 125354929586272) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641470535) (lf 8043744288718243676218) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528305946681) (lf 1044959919126413348) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 122606218076303) (lf 1026922978548154426) (lf 8191237162221244547104) (lf 122606218076303)) (node (lf 69823216705591) (lf 963864886713696300) (lf 69823216705591) (lf 69823216705591)) (node (lf 1567305453124878412) (lf 117654187327572) (lf 1567305453124878412) (lf 1567305453124878412)) (node (lf 3211553) (lf 1022435875957178438) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646725) (lf 3539285) (lf 8117261024846317568014) (lf 1646725)) (node (lf 15637749925) (lf 9060679776) (lf 7305793455477668479024) (lf 15637749925)) (node (lf 6107537483) (lf 8043618184630142189620) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642313) (lf 127558583541864) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14026940557) (lf 3506553) (lf 1044916484390223892) (lf 14026940557)) (node (lf 8781442908838841073806) (lf 10603888694) (lf 8191345269503022563398) (lf 8781442908838841073806)) (node (lf 1071978771065159822) (lf 126450682986550) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13577312605488242360368) (lf 1022435872735952918) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 50031738707987) (lf 1035923578652311557) (lf 7231862355198526914592) (lf 50031738707987)) (node (lf 65425170178103) (lf 6862972516317008347180) (lf 65425170178103) (lf 65425170178103)) (node (lf 135804116066455) (lf 102262635233338) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902529086) (lf 1022425978875985968) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 158336117121040) (lf 112157702848519) (lf 8560289137286418513952) (lf 158336117121040)) (node (lf 1450145) (lf 1035922480751755308) (lf 1450145) (lf 1450145)) (node (lf 122610177982622) (lf 8456503380) (lf 122610177982622) (lf 122610177982622)) (node (lf 3309863) (lf 5903597691702104670220) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p36654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fde4848892a64f06a424b932727ed1e0e3b68782a7ef0a8c0d483cca7a7175c65140c981922bda456c74f0f011e663cc88aca7a3046c0a753cf8dc21d3c3be40c987ce032435f880f831e0f2a064c0c90f2f063c9e940c9831e03223cac58f0ac9032614e8c13279e32dc3b7868b19ae1ba463b874f07c61e14486890f0f2a1e5c413880f07ce0a746098cd718ee0f8c3a786e9050e0f24193820503de07c409b80c907120b842d5c391060e10022d3c5a7011216aa9e7c9ad135206942e98729263e0f32345c9ad135217a49e786bf05420a8c66b8cc10bda2bdc65b81a50d151e6e0d293d08b13224c3cd88dd0df9160e2c487210b054fd6374876d0e9e0f8c3bf53cf95ee063c9e783caa7e7124c2478034a7e3063c57b53ef8eda1d2c372877e8cb7188432d53ed8c521bac22687570cd94fae13c82730c914fa6314862d04a94f9e991877ca7cb12b49d288650e1e4f8e3cd88d10d55226e3cc889aa7c3241444a53df892e4f7624a8034891b12342448034a7b71df499ad33511294f6636c82c8a7af230448653d58c5618b401a53d387ce0f2a9e8c52b0bf2174a434c8e510d14f3e1f38af6a79b4c8446e480b8d924ee437d880b2797242446e537f8db64dfa9e4c51f0bb616f29e3c6e1278b1db43bf53c38c4e1cec368864887d7036414e83eb06014f0631386d526fd4efe60993bd87c631da9ddc3df18ed230647d88c0a7730a2418482dea76f1ae41e348d391a61aaa9dac74f18ed4ece355889911ca235a9d8c0c5059d4ebe19883b8a75b0a3419883c0a75714742b153a78d6a1ab49d3477d8eda1df29d4c5050df14e9e39d8648a74b16f425693a39126242443253a191ca203a9cfc80f11ca243a9cec11502694e6e1cf806f105a4e6646d87a285db015432f82ed04a90dce0218273042208e21b4c3690e3a0dca9cbc15b021a04a40fe93958f824e4e48187de831314ac2e641878312003c0c3539181ce07e29c7c339078d15be39187290b0115a62b4856f0e554e2e9c591e508aa47b29c6d38d233209c48d5538d84da09bc8dd538b88ae11848f15389808205c4046536d8cc611b49b65387842208dc11a873f06d94e161088236a70309d413982c8878b4e048f0845b23e50bce17983c52707085c152538188c6117c8ec537f852e1b029bec17908f24dca9bdc6eb26f3121c3605377807e0b1426280c6a6db01549b65375802200041558222a6e7015413b808ca6e309b41cd536f8366435a9b2c26700220004155822326ca0c4a9b6c2570066113a9b5c05708da02329b4c1b906e146761f983fb23394d9e23b8690a6cb204c3f7c9030fdd4d861399360a6c7004400082230d9a089a9b0c0550422095a9afd1a505d2474242cc90110b14d7614b82cf036e0f329adc47701194d661f3931aa6af14742c78562a6ab1bbc28141a3833e068c01a4831921220c29a8c76d06621d3c1e0933b0efd4d0e9a28614a66f242445253358f26242a993c7290ba54c7e15082a30d171a2c2e9531d888e00d298dc297079539d636c82cc9c93187c39b86cd266d34c62f1934c8c8f0ce41b841d59cee0754396873d1cea333470487430b2a4d0c3cd88f50ece0e4c69841d583aa1b6473b87770baa17942f3931b1c1239246e888930a3e1e6c43a88f50c8d4c660f782ef03d92dc6057821f059d07565b881d51c9239a62f2934c83ab4c7c9a1879b11ea21d45b88e770eda17b40ea931b1c12225428f8793121639a41ed93510f0139a698d88970f2a23ac44a87931216179c6e88e090eda4c646c5931d0c8e1b447348d310c3e1cd4198874f0e294c763b6872d0e7a1cec73a8ccd1cd21d0c19593348c8f39d43a187310b2a15243b18415083e19bc73483bd8c4e191a0eac1d5077a362a54fc3c907961c74419c6b30eed0ef65b8818f1cee17b473a83e7264e0f220eace7716e22fec98f935712161e4c41985ed0eda2a7c145931d07b607541e88e75199a1d0c39e83e90eee319c36b93291ba107561ed92cf07720ef40ea81e903ce0cc419b8181238e42ac8a180e102aa04ec06587cf11e61eda98ece7716e22fec9ab890b0f2622549aa8e77263e17b43b692b507a2333439e87770dae374423f931ca6af17b43b68e750e861e041ed931926aa362a98cc76d26324d4a9aac3df1a614c7e5b89355263e39229aac5d5032238242ee93471ba14d4e0c783c8a6a31d3c698534f81b207c29a1ce7711264c6c5b893431c924d360c89349a6924d2e9998776a6931ac42fd85cea68f1b5c24587770e3617429a1c907112639dc3b685ed1cea4c7c70487430a3e1df434f85bca6371db42f28e490bda4c6c9a15345a64222929a1c5d50bca179c7248dd108fe16f29a0c52b0bee4cfe24885caa67b14ac2fb84910ba54cee4859339920a20ca99bc2210c754cd630f8714a6671c6c998c4910ba14cbe2398690a65b1654995c3930ecd21b63d9890110d94ca63b6878112161e4c44a847f0d9e4c9438785bca64f39dc3a1876d06724c646988ccd120e0e4c399879b11ea38242ca8766a64b1db437482890efe4c8e355890b11a7241446953219212241a98fc5d71c114c762de931b8a3e382298ccd310e9e0cfc55087810efa0f6c1f186dd16e2319c14e80d9060a0c0413a8256a62f174439483cca62b17742a453138ba21a2e298853300691a26344808b0d15) (ReplayFast.packedGroup 6 0x936026824c825700e40954439809e10e221dc04f087510de0278436887f013c21f443d809e10f23c0c76d0f0119663108658841f24141074877920a21da459c90511651fa648487e88f4b24243d248bd921222f2440c9091101209648488248f1b236c3c6485391b6214a3fec8db0ff91fce46d87f28f5f236c3d748af91b6232a40bc8db102d1ee646d87b890e3236c438485f91b6217a3c5c8f30f15217647988c890a323cc42847fb91e61fea3e7c8f30f9d1f0e47987c2909323cc42e48239092208a404c8491011101e4578406910b22bc442487d915e21f2435c8af10d523564729402919f239447148b591f623e240fc8fb103d21e647d887890af23ec45a4847908e215a466c847119d2246423889090c7211c43148a391462332422c8a31089206645188188fff228c3ff47f591461fd23c4c9030f11213e481884e907f240c41f47d992061f623c3c9010f0d228648088a08fef24043fb471591e21c52425c8ef0e291fae47687148fd3239c38a46ab91b21aaa3d3c8d50d55101e4258406841f1fac10747a58fd2083a037c7a700dd1e7e3d2806e8f3b1e7c03747918f3a01ba00cc79100311e363c680188f1f1e3c00c478b8f1600623c4c789003151d620f86cb0e6a12bc05782cf043e18ea1dcc77107710f063b883c087771dc41dd43bf8ee20efa3c2c76d0f0917063b785c08b8b1dbc2e245bd8ede16f22dfc76f0b7d170e3b785c28c6f187c31b46398c3e18e231dc61f0c7551863159460a867014ca1953fb8db64fea176c27505d94fae31393eaa73b01049ce53d9852e4f621f5c6ef07d54f4602993d0a70b09cc9c242f381560bca9b6c27926d94dde07f9376a6cf0a149b3425380aa094a12ac05504a9095e02a825684b7015412d444f80ae113a12cc05504b108de0218236a68f17849a3421d8c5a0872209c62b082519b6314866c8293014c0a4414b80a6052a0a7c053029d0536029814c81b7014406d40c7807e031a09ac0410269051e02981468c93189c324464d8c4e1932335c6290cd519a631486688ccf18a433346658c52199211ac043046908f6021823c8473010c11c423b808608ea216c045085910ae022842a88630114218442f808a10ba219c0450865192e313864a8c9f189c3274025808600929f4c05527d11e1e3c380188153036c05380a90d811046227862b08221caaa39c6bd05460a8439594718a5a14bc01a546f8d7a1aec05693d4a8db072c0e2809f018d51ae3728658a8d31b3411082b2a8cf4c4491e863125ed51968ee8631230d518e24980d50159518623584710825009603a80250471517e99088b0a8bb18843738753048a19629cdc15d2735516e410880791ca201aa2cc5250be216faa2bc5f10ef9515602080430c8d514e1aa88b7916e23944105451916a23ec40248eb91f6146c475544f84423d4aa26c25f1ee550eea1d806ea89701bca1d80ba9127224c48488a50c294e8e9d184a8a893239445b47b3809224043d980ca90e71b9432b47a191e61e8403747e790e607ec42387e6a88f144c437c86f00dd505e0379417044551160b5808c85d30ba412a5443910e1f2e48087ca91d324144748714a88315143d1c7a300dd50fe0fd9427a84e1f3aa1ec8890f83240c3e0543ba8461e7aa1cc7e1040550de40c88a30f7550d6085813ca86705b40a3539383f21eae9c987aa904f23ec41354318e6e50be47d88eb91d61c5240ec9051039222e479888aa85b1f74a15c9010f6550a60fd888b284f23cc3f054258e961b9427f84fd0bd210d43c293d70cad508e48187aaa84305dc080808ca83f040c046541d8bda385aa0dc4150a91295e52c8a570119506643a854ca82f1fbc3cf47a38f4604ac46d87c490df1e84479886e8fe323cc3f8541381f20232a06c17901194f2e9de85d10d8214cc298829927770a5401a53b5831e4c6a9d7c341067e123241dc83b1092227299bc77107be22b295cd3371125220e47d888291a31aac37c93cb11a1241e082808c91af212441d48c391ca230a3bfc77107be4eba064ccd3281a1dfc3688cc90c3e243c47288d719ae1b844838cb7019232243b686c308fe1aac14586d917311dfe66b92b90dc21db49da877ea57303249dd8c88920f335c36c8b9919a61b843688cc90dae32543ba94130d861ac4651841f0e6a4ae46608507282e242448394190bd217bc2e5852b195950669da877ca82f187c45888650c760ac425852b999923254651841f13524ae4219846f2586141c66054158eda1dfc38683b8a827328c36b8c950bba3302a08c5250bd616f2a06c6d719294fc60cd9400a7bf1d2c372877ca77b1aec39285d0a62f124436053138dde1b02064d3f10192500460940c981922bda44ac48709991a2e239808c8193032434585fb196d1e4e98983cd262e0cfc1a093de8d17032434585250bfa32b2345c68b277a1ba43b68c770e9e1e144858793112a50342df85bd08fe32541f3817d0bce2a7a3ebc9010fad5036a068cc0a81f1f8c9ccd39900dd50362ea89ad13524f4c65b81a526264c5c9e98cb7091632542ee8ca2a6271afc15082a3262520ae479882aa817223c417c8a3105d50262928564a80f198c34754058dc21df2a01c8d70d554f76394833f06824f742e95401853a0f941e553ff853a1b029fec0d909fd4fe636d93f8a7f70a5c9fcc0c50599)) (q (ReplayFast.packedGroup 6 0x1acc35f84d2abd311dc28c55e786c604d2af2c4790d21578e39f864ea2a3218c3ea450182460d442a2836f193d13ee27d85009033013c0259150862b1e7c40c8314ab7b56f43f655e1820a1462aefc4c30a315776ae38518abb704ec00a8246abb3574c09554d38bc6534aaebc6ad0d6e134a5eecbdd0b2a164c5e44bdd97aa163c5ee55d58db65472ae9c8470f9138be3388e2eaba3025c3d955cf88b21e82ae6c6b10d7e0b22ae5c6d92b931cf43bb55c7896a131436055c584d200ec02581572731570e0af810b0aba04faae0c48709a556fe46187eaab7b1fdc12455bb81e6560aadcc643085d56de085812aab6b042cacf55b3842a08e2320c641047156c61398252ab5f190c34955ad80d6019c03682230fea1f1c3d895ab8252003c05a553f80d6019c00880152a7d56a63f895a78f5a02d2a9fc0b52a7e04aaad2c4bd0855568e086812aab431024215559f91e256763e6959b8f8204aaaccc00f016d565e3fa87c6ab2b0e04105824a8f5302443d45593a8461ed2aa4c1292a9204f2ac8c09101991ea606587b5284602da0c2c093016a06143eb87a8a82b1dc4ac788d5106e243ca0a558f8e121c44ac6d3c526760ee2aafd4712abe16040a2931cab1709ec11c5545a7e65512ac4c27d046d561e0aa956f02261edc3e7813c8d1701143454017a73201bc3e88863027e005c21b544788c2184c0779446ab0b190c2195583813a031aac0c54910ee23daabfc8b50ec955f639a87370e5e328aabdd2cb2582182c8e255798bde17c471b55778ede1db472955758fd223d2ab9c113027555c607180e1234555be04b80caaadb0b64067556b81de039484255698f9e04eaab3c039007a00ec87355658a8604aaab1d1a7251a184c9455561aac2335c39c8e12aac31cc43998ca4aabf51c42c2537588ce4dd2aaec8b51219556e1058222aab30afc11b55579dce0d4c7af55558ee61cec21784cca83b38b4a0e8e1eaaa71e0c9a28618aaa31c741e6554f8a3a1532aa6c1690299552e09495498f821f32aa3c307015e0b32aa2c6eb0d81550e3748784aa831b2ca8b553f8f5e1f12a9ec47f095d54e69cc9538aa771d0c3c05539911a168aa9bd5351bca165471855358b26163c707553382360522a98c70b0d3e16f2a94c7392a523282a97c21f0c6d54b63758757089a1992a95c2210e6e18daa94c735198d549e194942eaa4b21143c755238e8a50baa90c2930599547e1498300aa3b0a4c360551b81ce02eaa8cc51f0b7d545e20f863aa6bb08cc9ae5473867251cc9c75515a66a1702a42c73f2909544ea3983ccaa231d5c395550f890e530637594c0aa1b1cfc1de550b8d4616f2a84c09d0069319e3748c66a9eb0f94a7a55078e9e1d2473d55058b221592a72c33129c9540e0b38146aa0308cc32454ffa7ae5172a7ec6210ea650baa7dc339079153e615183caa9ef19bc33354f5853a4e3aa79c393116a1d9aa78c0c50db653be149831b059953b642087c3025153ae0a793d1023a0f22a74d40f03f1539e04580870b611e5628e8794a9cb0ca4643451188c614421ddc3310775538e0b6814ca9c309dc12c54df81021462a6ec33906d9536e0b48146a9b31f043ce54d784661b5432754d5810216c2a69c48b2975534636c8776a99f1d342c78781268a185aa66c297078d532e24585e30ba1532619c872a90df21e445a942f0a9a0d243b3451190de1442a63c17d280153162f38776a9870a5c9c754c1889a13e2a5fc40d085552f61f2948ca9771b6c06284d2a9734c842de869f0ef952de44d85bea963199433586ad0dda4faca588252a96b1bb433254b383361e4aa58c2110c9152be20f8549095252b6434887a81a30a7c0688300a95709e412954a9a7c216f2a53c421108e01baa52c0a909f9528e45e88f4a9430e441b5549f9136212aa3fc6d128fd527620f9410a937029406d5499823605ac0a3549782f216c2a4ac2850d19524e39786730ec9524614b83cca91f0c04181829b04ad523614e83c6a9171e7ca44c819062d521e33993b18d964ec2a08c5db2822236aa42c23306d5520e48593e111b54c5620f858f0a3a1cd498a54818f121ed2a3fc73b07790c7e18f831d011951f62ec847f11d951ee2ec9434a8f318d4a3bc54928d721f445c5459865650baa25c5950bae1852a1ac47f0b79509613d823c86470c8c190808ca823152443c8896a807046c0a353e58e6216543b153c98f3e206418c53b98a56172a9d8c41f0c694eb62c98762a74b0a341e053879106158a27dc6b709f54dd6204844ea6df234c45f53518f0e1e428cec5910ec5236e23f88da92131db4a1249058ede4f92481c037289524063b793a481530144054480b8612202a47dc043270d23e61ef935091e71884a3548f1809650d2439c62110e50ba602a82e891df1db4a2c48ed8ede5042473c6e32771239636d93b091c70f749d648ad8eda22b246dc76f279123661339374919706bc9b748c987fa467231ac61f0c6904a601c81288caf188432b422580760892113c03b044d088e01d8222884f00f42134423807a108a210c03d0841109601e8424817300dc05c40b5806e02d205bc037016d02ee01b80ba827f012c09f413d809604f20a0c04b028104ee025813a819b012406640cb8092032a067c049019d09260268248849701341254247809a091a096c0390259) (q (ReplayFast.packedGroup 6 0x3b6eaad87ef0fe220a4420839b07b20dec7d54ecf8e321c9c1b886290c4e1a2431584310c5a3b3c7738edd0c620fec18d832107ea3b5412a8edb2dd63b441bd8c72a89b04849ea5441adc63f7422d8feca7935b94a268f5e9ec30d4caad4ed98c4e1b6438c87770bce18ac21886bd2dfa18a415382cd059206dc05e81bf27021a2476c4ee582c6056c7724ed9a7923b647b096d928823e9c773827d29d95b660a8816302aa056c7728ecb0b62169cb4684750ae25b62a20d6db28823b5476e8ed11da65a9422f804d01da0d143d0884107b15106b6d94ed011601d4043827d27aa16c47bb8f951ec60424a208f9ca9db189c3168239068a5c0ca76810d02163ba2b81c05327aa0424a7656ef8f8e21141ec53818d7a18a4316938104ad3b66b6d86290c5a3f147bd8f8f1e263b647d7826f01da09f4b52815b021a117c1a281290f8a4e6402682571ecd4f26b6d87270c4e18b438c839102c20db411c802506e6022c043825d27aa16c408493c91f8a3dec76c8faf1ece3eeca20c0ed08be0134a2053c982c20e44b8197052dde577c9e4570587b2210441587c3074204a43b08ee4ae070584b6d8f8b1fba3b9c7b98ff901da0d3c094804d08ba5362b80c0f32dff027406d56fd808600fc16756fb82b65baca76d4ed07b15be69cc8761105a0e82b7bcfc50e4e189c3168719068a0dac1ec955910863a9c3d796f581ce5bce04980b4ade3189c316958aadd305cc2d853c9adb618a4313868902ca5ba402696f11dc23b9c769846301e21bdc9e456f18c52189c344834f1f8a3ebc3b085452d995bbe7ce8fbb069e3b92717c6270c5238c47178e2aad8f5b1c66756ed86a6327ab75d6eb1db20d3476756eb869e0d447a956e99ece0d3c76856e79f6e184c7dd56e584d609947a556e388c6117c7ea54178416505ab6ed6dd0f395b8607380ef1d3d5b7e3d0879d0f5a56ae3e095aaadbb1f040964e299c5619d471456db807200f476e56d98d6a1aec27c56d786c65a92b6acfed0c263fe2b69c04d00923acab27d64f0df50c5637b83149ec33d847c582611ee53d8613782651ec129ce0268a731ee55ab623596ac9feb3fac7a18f470c0e3cfa7f5cff51fce18247f54ff58c26182c7fa56d19dca184c77056098d8a5822b67c5b51e015b3631386291c1e5b2e70286711c155b2609e94430b415b1e3388cd2999b19cc66656c5a8560332b61c0e7012602d43d581faad8357c43ee56a58c4e18b4b5256bfad7e395433b8e5cad7f19cc33a8e56ad7b20c440d56bb8c623ce2b5cc1550279378e31386291bc619cc6f04ff18e3e1c942c384df0b093fa67f486130c223fc27f4cfe90c1e3f9ab5bc6a90b855ad6313862d04fe08e2a3cc6cb083e51e2b59cf390a8a3d0ab58c5eb0a4a16fab57c6270c5610bab56c6290c5615b4227431585b20c52b55c3811dd55a8602096a0ad5311bc07f84c10a315a9e7a786311f2929ce313862914da29cc3388a78abbf03fcaef56a584fa08e2b51cfe31fea157478156a1822e027c9ea569f8e761ddab4ec199032a00d2b4dc6e10e864f12a80c73f2a015a662f885ed1ac15a5e6af85ef1ad9501e2369406a8170e7ca0585a2ad2b1ab43598300ad2708641a1569186e65a0436a83bcad1f05b42b9814aad1b05b42b9968b88d616b2a03c279280d5a26204842e90a7214c44656878af215fc395568584ee095ab41c11502ce052a9cec16727395a061088234acff1c8c38e83bd081252c2b3ec33f05420f1aa55c66d29561992b3dc64f04fe0ef2b3cc6d30852193ab3bc6db059d5876397961caceb066c2f1879283eb014c02881f4ace706949ee81a5263e0f3a9eec72927b94c7e35f931eac7f107cb1f56718e9e4f12b37c48b0b9559b613e823cacd700bc11c566991ea1d9ab33d2b928955996b2786f8acc705ac0a653dd8ba6125c9ee5661889a1d5c2c054578e9a515ab2fc7a12871597633b8762a6f718a49bd565b921a22d43b1491391ae244c9e25659ac3618dab2bc0e9062602d4a118812acab586c3b15653a78a1a841dc4357903e22d4a1783570a761d9ab28c7652c9f22d4470564d8eae19921dbc6a5076e23a2b25c7610a91592646a87eaac8f55749e25645a97e10ac2048580ac87512444c5641ac7a12bab1fc635095258f643588b8ac770d243f4563984fe08f2b1bc473086558d619487e8ac6704dc1c45631882a12a2b17c6e10d8e58b628386f8ac570a2c1dc5629860e1beab04c6e10e8619dcb0493c4ac4f105426a54a1921e2434a2488b50c6e1d9410f94a0ac4b1c8c1b5560fac1e243ab11c2330daa0b22b10c8b311bd55feabf890cac3f19dc31b961b0ec9587633b8634ac3722cc47b552fa89254bab0cc33d02620db2b0bc1330645585616882cd04520a6401a5613840a071ab08c6710c69583e46786faac1b4f343be560b82fa0f02a80c6d52a0158269e686f8ac0f075472e56058a3203e4281560381c207e2b00c3510445047e08f811d0e5557fe24386ef2ba91ef621b84d790c61ef2267c29b04a21bb417e44cb89ae1ac426744bb899612ec36047e781de1f9c28755fd867e0a841e655fb82520e6cafcc82f0f8d57de22984030256574c21055f58caa0922af9c16b04ee0e9a400c655049210f44318800a6f310bc21586d326f157c63e5813aabdf00dc0758790abdb18f425f842cabd7) (ReplayFast.packedGroup 6 0x3dca4d486d90da143a9c8c6b90d7e140a3d5c7ab272154fea9f95acaf3b0d4409647a9894a1ea2bcdc6ad0d720b22bccc7f50fc95dd607f9774af2f1304ba6535b85064d6abcac10505060c92bc9c1030a315e4619d80348f671ecc0fd55b1842256c2ad2c4092b49507e0b4941e90a7214c210578f86760cf49f9578d8bce5722bc5c19703264f52bc4c2e72f0f03dc054578581c250e2181d42b0f96032c007813a85f70c0c35c82faa7c7188436f93e2af071b44b4f5781a99a1b6438e877690674e3c39e8832ac23512431d53458d8a584230dd405268a186abbfc29901595df614688f8a77317e49dc4f0f82163c3aadbc1532b6d5dee44685a4aef313ec9ba974d090e1bac27f577788565d3420584f8aeeb130406357738ce60e82bb8c4c10855200606d82d3100156761ce959d02750af615e86c0aba357443ee401d804600740b9847501195dbe30887e6aedb11ac046576b8dda1b02bb4c03701de5cbe0aa972eaecf218c037576582360702ba5c0932e950b460bb85b0858f0b1c35982d0aec7024403394230f8202dc20c812aaec304fcbafd1510875566e3e8885f086d197e32f86908b47168cacd8888aebb190c347485390a61682badc179074d5d663318256aeaf100c21b575588da113aba9c1bf05995d460bc84790b595b06b6081f8ae9f008c00e846f283d5cf6b9e8128ae9b1024233842aae9703ac25080b6ae93024c05b574788aa10daba2c155287e04f2ba1c2850119567641787d29e1f054cace8f0eae83037c3d4573f8122037c065573d8f821f7c0fc573b88065ce62b08436ae6f04540f18148ae6b09fc9b547b38f661f72499c93512660232b99c4750b5d573e02795ce86cb0074011808c8037006c010808c86bb0d941ae872aab57508cad5573182ba0d3c9b895f9abf204b2b97c04b29d15cb6205842cae570d7411c4367826a0d7c1b3872aae531304ac240a382b6568a050c0a101461b02b93c47502da15c42d457258c8610b2adcc4732b715c8e16e80ccad0309ccb4057218fc207e2b8fc0830116031c016842a8f4700e43d1571d8806195421c571b83ba526a05cc091094202e2ac1c4c52b055c6623a8518ae2f114c201843708425c56427885a89db103421842f189da13d436042e785ce0bc436057138a8e57daa99c1db2a655c462ae813c896b03fc25a80a3018d5c3e086835102515c3615680b8a9db098ca7655af88e656bab85c82f07355c2602684590caa1e7cb83c7ff04955c16043808b085e00c409a5703806600bc217808902695bee0aa8113287e04eaa1ec10d02be150c095943d0b415bde08d9432add7097c1058226adcb0a1413e8648ab6b054cada400590be4e640028436a6b704149ad55a588de5692b71c09701995b6e39e873b04715b662ae8f04916718dc45988bead9b3a7c3098ea29f9f3f3c3098fcaab0f3fe43048ffc9f5702949ea4f8f81c2561a78fcf1f0c263c6a767c6bd1d9d3b6e029811b27aa06340a34ed9add63d3c7c783531da93b060708ec09d9f0b3cb7882cc9c5f3b340af8f42894f216421c40698db21c643bb871f0e4a1af431386290c560a9c2f384311d9e3b6476d8f3900d206d40df8f07059e0b3474486892de2024c7d58f4906c602d479f8f2f01be5784757847508d2139c7a18f3d1e8e16043b085571c5d01a67678edb1e663b6436c87190eee17942f38ecd094e01a41a28353069e3c94b528f2e894f189c31584311e72175435e8629054e05f40db82cd1d120c1c3448f491f563cfcaf08dd1094e11d4b598e03270319d47004fab894203ac05d40699d9e3b6c313862900d21a247a440699db607047678ecd1e0e043431386d90e321ddc2f3862b08623ce47998727054e0f646e8884110863e4c3e1881706e20db409482bf27020fcc03480631e563c9c79b82d706253b6e36c87190eee1af40de83ff05993b6676786d90e321ddc35e82a70f62211476d8fab059e0b34b7883ff068a3b627d5c1b7037a3c1a76dc7ad0f863b3c36c87190eee3b6c0de81bf1e663b340868fab1e5e5a9e1a7815d02513eae79987b1108a0a9c1f983d707563cda76dcfab0f6221147678e8907fa3b6a7d5c7b1108a1b6435e80af059a0fec76d4f1382a63c3e085813a9db71b6435e82cd059e5bc41a287190e4e3b3c3bb82a706da06ec76cc3d91e653b3e31386d90e321ddc2f3862b08621af4b7e86290c5a0a9c76c86891d9e0b3c13d96f11db606d41b181311e1e3f147898faf1d2a3e3c01e845f01ce5bd40b082710f5a1e8402680471ece51bc17582549e1f1b6435e8ecf059e3b64b7887190eee09ec76d8363036a0d1431486270d1218b41538fab06360fd41ec82551082210c41587af2d9a5bd47878f152d4e3c2ab66ce911d323a34b53c16104e253b61bd839a9f575bdc7914edb8e4e1c641fd836c9cd711d42d844a79ba2189c31496cd1cd639146e68e6f0a7e1b7c23f85c30942129c2c44dd18c523744b66841f1bae374e3388dd29ba319dc3398dd1083e3822767c6290c4e1b6438c8ed90d121ddc2f3862b08621c9c0db81bf057e524476d8ece9f27189c3148cc5199219d46634edb8e321c9c1b886270c5218b415383fb06360c841fa825527923b6c7c78fa71e1e3d3cb538f9306a60eac6414edb82b65baca768edb1ea63eac78454ed9ece3c2c7d5c10d2df5)))) (q (q (ReplayFast.packedGroup 6 0x21a446a93b10de212a2c2bd3e311b96156091854cabd70314af593f8b0a71e343e85851ac7a54f2c27c61f300161362a4984b90fa212ac24c51d2aea6032c23c52b0e5554f62ed953cb08b00cc21497fca33b1cc48ce580d8e626032c1fc731307d4c5e3779316b087107cb0e562788fa589ab27c6772c9d5e3636b978ca33b1d1c8ce58418112021c349564f8d9218dc45d88571012238415986a10df5590620f96412c391c3636482210cee587c31b870d28a551ae398841f2c3a51ac2a85621ac3a53deb1086f8907720ec94f489d913a4a7a879c6c50cee593cb3b48e5a9ae43cc47282952e9a52aa16fd3a1119e0b7c37d823f29ed60fe31087452ffd60f63fa878eafdb0cecbf6583b8b221532c0ec28711a922763b88897113a50bc46b86a507810d5e3988356a53f176cc1250f391ca607232ed29f21e619729d9c5db08fe4ecabf6c2952fd960e635886bf059d0b2e149981d0db60a4c31394d704660b2ac0ec6270daa535cc0e9830b06f0a6c128821cb06b010c01f82c6893b127437e582fabc660bc3245833881a60baa82c7472a0960c6a6b9501305f11cc2155823883e608ac0fc5db303d549e3a49526b05b03f406353b3a7666092c15c229059d4a7e32e85430a8e4a7a879d0f10a8243cac01c24530054f7633a86faa63f0a741e544c9a63e4f741e644b9897213243605829919e1bf2c0fc735083e607cc12c51f3049609ea24886928e9587e362961eb04b11fc2e158238d8a19dcc11961cb033176cc0c5823ac421beac10c7e91161607eb21863ab03b102c360581b881610c2c0cc7350d8a19dc28f841f08fe18d4b2185c2b02f1b8c37d5815839603f4a365813845a00d2b18d63107796046bfe98050855603e205842ab01b1d1c2c88766b01705cc09a580980ae112c01a567f84ee0952a52d3b30b8522f645e88dca7831bbc17e4fa18d721af435f94a49f3f3e847cf87e8a1eb19d4736465da54e43d42a292a0881f1ca4391967f0c86602432e840f27816026a5586b708254e9eba683bd08da4e9aa19c56f2866162ac03c6910c9159ee21593a7acf61a441de465fad02197c9d35805affa022c23982350c91600e3a286df0cea1964a518764b00323dcbffc76f0a3e23a2997c649265e193abfec64f2cf608d29fec6ef27f952a6a2b85250be252a4485552f8cee1cbc36297df2d360c1c487952f0591589638b9624aff75124467863705561beabfcc16b02915fde08a8148afeb1d0c3a78d028b9b5fccb4e85cd0b9e14cc24b8034afe714c424a85caafe3122c06297ef8db61352bf6c22904395fae0c797e986725242bf3c29705915f9633b97e3aafe5a6abf0c2850d255f7e37086c52d3619dcb0756778e6e19dcbcf558b8db659dcac582ccafbb1b2c3628da0afb71db4374828d07c2235441b889907821c4c2e15651aca21beabecc6cd0e6e19dcbcf961b2a555f5e33b97d4afa3326c23f8c8c91671b1433888b32fa15f561f1979f2fa75574b4d57d18ce25172b15c32b07a258aa9c0c67727015e7e1c987490ec9502e0b2940aabbb03fcaee55458c525512aafc5fd2abd24263108908920b11fc48253238eda4c8abb1c71d2999001622b800490a71174429572988ea5ca2ba2c15b2ec5168e0af85a2ab3b055cace570984ca5c221b3c17106cd57ee0ae95faaaab1b5caaa544782c6511aa67c5ef299d104602b8410920311fc48049138e9e244a1cfc165073d5a66232979e8f53037c3d4569782265d12b01c15503f55796b4c96968d4f0584b0143b78d4e0edaac7c2852bc9527634d958ea823147ca0853978e6a5272405c6e3101523ee01c939684e709cc47d579186625e42b38c6e12ce15eb622b97acaf3b0574bce541f80a6507ab87c15d2e1d5f3e072956eae1b03a4b8657cd81ca032ab8ec45f2e39197e13c865eae230564b8840b981ca02e27b0c25f1ec15f2e0ad812aabeb0994afa560184d25802a49c7452925083e312820e8f4b18943d244078c46101ab3cc6d32cf15ec60b697b0aebb09fcbae57a184fe5e82af6c4772bd9190613f8640af9305dcb99558381e6560ab95c27d2e555cde0b39736ab5f09fcad7575b850a5d6ab92c4732e495d6613c9758aab7097caad561d8d8a5872767c6af1d9d579e0b895e6af8f037cac8555984f65562ab8c0e52ae155ae078956a91e71d2c47948f182a623c2439c74b10e50ba613a82e891c71dc447156c5ad8a2042b44c4672d11535e39f94d6a70b010c9c257c58dde0364182491387be244c3bf579185160f7c1dc53238c424c8c9f7569f867a5e42aeac48d275e064c1e642cbabaa12e416556798bce5a7a9ddc0c50c4e122c9e584d50d8206540cc84292775239639f823311ca59e414c8295006a0cf40988370af871794bc157bfaf8637dc361873b2f7d5f0e3628dfa907720ec1df57c18b824cd43c257bf8eee37ec36385e71b355ef60c79400af7711e42d8540d85025032bdcc6ed0cd15ede13d8234af6b11dcbd9c2830d255ec62ba814aaf5f11840788790aebb11ccbae57ad8aae10da1cfc761073d005e3ab866a800b013c2ae8017000a000c3e8813eaf57012c0ac87a0aa1b08d4a868236af53099431897a784160892bd2c5fd0b055e8e37784fcab0b11ccac257a18c8608e2ab2c10d02be5592bcfc27102ca1e82210c03d10a21e840068420ab5b) (ReplayFast.packedGroup 6 0xddcc3897ff285e35e46b685212f0617846a186c70df61be4bd788592e8d32063b6969b121a09cc66d87490e621d5c58c86eb2a5a11340cf866f0cda30ac10cd4ab2b625f54bf18219190264be1c898af8e7a0daa0cfc5fd01b2067a2a7c5d52f0509ce45a8cdb0e921cc42d38d610a3a1644c069919233a3f341c88377064e19bc33b98af24a635e439e86d12a0219242a7812304e564b60b697ba83ff1e340ff592b8e921644c06837d0ac907fe3f181fd83fa018c0ff59258c426492c94c1912679067e377952d089a4d549c884fb090e0c0423b95e0815702ac14d819eb24f050cbdd59258cea628ac91d6352cd163d610298f4b2331cc4c8c59218a5617de2fb933d03226452b5bd6b70781647e99b950b121a1a6ca17591daca63ea41ab453d8a7a595633b96552c39646e24585e12771646628e85911f9a50baa43c731290d645e99d83c0b22b1d5c22696612dee162ac89c2450cb1644633a8656a66b1d0ca0248ef91de4cd4a2b590f8dc2515aa85c76f0efa2434a85890ab1471cc428e98a2a8a35144a34590d86123e2ac43c51d310d61d645a88790e62154cc3a8762b10b1fa443a88f53109642e0be85e90b9d22de110952b116e0d6ac84d6890999630e36b98c2ad7b0cac1458221077e5af41ad454f8b2214743988879116a64242a7558d87c21ba4146958cb21361d48ce419f833e00d2a0cc7310a3a16443f49418b20f0c2437d43478cee1b143a18731068d641618497deb20719dc6b699031a86610ca24934111fa46746b059038cee1b1437087430e625e3436b8c810eee1c6cb3785e90efa0d1e487890d30e2512445a8637068e1d92c7bc3470c6d143e33b87430e625a6cbf297df2c12243c486987104da03c4a2488b506565874c21876308ba05941cd882d10e2143a1dac47f0a3e1d0c3b6873130b2548c1da98f6b0f31ba462e94f106360a4c6e182c90d9661e21ccc3d10731640635283c102fa4cc2c7fc32b0bca5e0c37087430dae4d1c3bb81910e3659bc2f4877d30e22d7a1dcd34703222d8a1d8c71107620ee2b27c90f121a233c43c86fb30ea15425dfc6c90d8e2efa386d42f112e16f22d5c3d104421c342d5964eb0e319dc30f87430eda1cc4487890d289222d4c38942eb143036437793fd0d7e0c02c2cc76d0c421b94b2443b987664eca1ccc32b05161d0c3b6861f0d9a08843f587152892201c41188d72a5651a415b8355077219f433d80e907320f84a4556418e8e1cc4c50546b8d8e11fc28f981928d659040be9858b1fb0efcc7dc8311161628630f8677314163e648593392c5563de44b929eb1eb0644c79c5fb269d509ea138140a70f4e1c48658f18bc64d02c77c2030f1a1f8ac76c6b9059959be2f1966eb1d710a420948f38ce623cac74c6b927f1639e339952ab1cb0f24c71c18f16cd196e372865ab1c351842d858df8be22d1ac6ec67530c216ac37d57f18bc65fc2c6dc6c511a9601e11a9805300d636613a8324b1af1c64313938506d506260c88188b1ab1794ae545f98e7619220c4c5f903112a0e5438a830069604ec179812b1a711bc27c58d1808601041b858cf8bca4d02c66c391083e1cc442b88792a2e4ec410f876106d2048c2a957f782ce5fdac65c44d0eae1baca5557db889a52aaa41d4830f0150563ab9512a7b74f6c46d43ad8eda0a3437497db282a0eb4b2458c9883e32eac63c5e9269d631644d88dab18717843bb550ba85e4f84a8558bb8eda62eac60d42b019d62fe37493c4853f4ef414f85d0b17b03640f95653906a594ac5dd49d0e2a50bc46b9653921a594ac5cd3ef307e242aa4ec6a5293962debff890ab16b11c42d858b383364d1ac58c19b29f562be640952719b514c63189184853f14c4299829f0d8162b62378432b1571844944554b8216054caa558a9b01252aac53cbf50ce62feac52d83909a960063988c811af2336cb3b83290c3e1d24c0056358e9258d2c51c747314355d48ce551d8db201a4a8e589f88e210cac29d8530279627639d86d10c9d626e1838700b13317742ca8731308619dcc4a94490e1623f43b145698ad2169a44ec51f113960be02280430c9d532631394c8b027604cc17589783ee0702a64d4c9067214b4a89982f032e08b4a384bed97b6005c5f65581ab021d9ac4ac731083e51dcc2152b9a572236ac49c6fb312319bca9656318cde58c2a0dc73110f222d43b587670cde1c2ca0d83bcb11f0b1c0df8368a72f147c9cb583b8a3a60eaa82c51d2a09134e24584d2b11b05c409a588b90d212a2b25d3b1083e592ac44c1f1273a56ec0e055238c42548ac43c591310b4674c41d8750a91620602b94712d0e04822cdc18f29f50e360768749301a1d943b3969708ca09bc2cd838d03f60134a07587f8d761caac3ed69f0e5561ee3528711077161e610f9516b0ef18c421141c3807e01040e158758cde10541de587388c6143a3fec7fd0fc561c63b185392c3961be02a80570cd9091e12387fd0fa14f7636f93dcaf335e6411343578e920ca41ab586db0d22dcac35cbe71c9661a612288e68cb31b7c33a87450cb1619e01e8037096150b6a1681faaa97552c09d5865821a04a2c31c039007a1542c30c6750e8a1d92c2fc41508fa02bc26a585d8ffe1e3a14fc29f053600d2c2dc49127f9616609180af03811bc620f87350c3e11fc2ed86c72892)) (q (ReplayFast.packedGroup 6 0x56c0738549072a1064b2f43af8b221cc4c4242cb802e39941da80ab06621cc41658cc307260ebc730983f11ee61821d7c0170596330c1c981892f06179c6e385d51cca0ed4368873b01560cc43a487310eae0ec433786872f3e0ebc47b93e1103a5ffc46d83551f1a17a410f975b2c8a193a165c3b5002e0624bc185e71b8e11fc73286c70baa147c368873b01560cc43a487710e620b2c73086210cea60fc36f88df2c921bec143828b060e588c5f942cb9b8e2a1454083310eae0ec433783af05961a943118625107605fc0c08b670f0e08143ee81fd1e610b2e36397ff0a1e237c350828d05161bec6308bf3060e1bb416543af8a3e0cc43b883b7285e143c44b83af30490ede19885ab07ba0eda2d5c6250c462a14540889d02fe06044ee8b668a1f11fc363851f0ee250bc3d386e3076f31840cf8b66876b062400b97c31c7d0ec61de974d2961062600b8e5b031202ac00b81ff8a3e0cc439887710e92187c3f488b12ffe23dc73298431b8e5e34b3b8cc28313005c7328e3f01560cc400b87710bca396c5b381891c4a07c628e9640802f07fc69186e1002e344c0558771076e0f8460f8b0503e2347cbc185d50bce33b4363847f076252a41da8d09033e34820f8c1ff01560edc582820507c2307c69180171a261cc41ab93350bd203640f8817d303233b4bc694f118e216ac5d243b783fe348c37080171a26147c4dc89bd0e8602ac3b887310a1e5a6c68f890f12165e0c9f085d50bce33b4363982508fe0edc0bf8181264652a446a8d2114f234220ffca752f06175439d86d1305e02ac1ef89db2d36242c99c93e1121a22d44138879121e233c3708331002e1d0c39885e71762194410281ff1d2e3cd46d98c810d8e637471c4f35a6724f841ef83310a3e5ffca8596b702fe0604c3186230c4a3cd42f4817d03fa07bc3ee81370f0e01341c74c8199022f8274bc0ab0e86005c19883df13b65a6c486890b27c24ce40ff8a750da21cec4138e9683ff1dc42d3829f03fe6464b5b8e149d2f1bbc06c85fd033e4e9c9c8830503e608fc09b838e8ca329d4bc185d501560f7c4ed969b12161b8400b865116a532066288a550eae1baca9688e50cde5f546584651a6724f841ef83310a3e1944b5b4bb194ea5e0c2f385d50da21cec05583df13b65a6c4859339121a22d448788cf0dc20cc400b87430e620a2c36483b92f2223e45d8820531ba07fc6408e971ac238e274bc17d0d920a9c48586e10a3e5ffca858f350bd223ec0f8964f2b760abc74b4d618d92314465dc309312532060be86e1033e32020ffc8790ee21cc42d3829f3232618ca178e15147e188c3128f3502fe06040ff4c819c72147cc63950a9763276c37080ab051623e41ef969b12160cc400b86518e861cc45a98921123e147cc5c97ff2a1605fc0c08b610c4618942f880190ca22d1a53cc6230c4a0064328c8630c461944226843f1f9129d6055833113b60f7cb4d987112161b8400b87430e6229b45358e372ffe2d7c35286230c4a23e40bf818113bb1e343f1820503fa3cd24edc73101561d0c00b8e3b16c6147c1ef83310ee2276c313873b0da25e0c2ea98b9323e39742f88e210dd6067c3ab952d089a1a1ca55866d006656c410b93790c9d276e39880ab0e86005c71d8e5707322fbc36c851f06621dc430f87e911625ffc48583df30f24f121ccc51f06621cc43b887430c3e1fa4458942f10ce20d453c8a750d9a0e64bc88cbf2f1a370c20f9541056254f21dcd8f92d35005e00b83b911af5f0c68f45398a56544229bc48b0bc2630c38d85ca8773005c69180ab06ae5a6c1f08c1f31ea2c121abc6770d8a1d0c3989871068e0c9c638873d2941005ebe1801684e70e4c1ef83310e861dc4b29949d06ad005e139839301560f7c39883b9002e235c487890d289222d44ed834730c2395200bc5e501560cc41ef827313ba0f444eb86d90eee1c6c1dc83930e861dc43988bb12d360d1cbf1890d121619bc41388b526720e1cc068767320208fc70f942f002e14e429b974d25ad2ec61c983310e861dc43988e570c3e6484c248e2093bb0e4c1ef83310e861dc4c8e43b9b1fe0ee2139d7c301560f7c19882730e29276e72b8dc3290e397246bd69b27de397238accbf10e632ea139c0ab07be0cc413998d513ad09ce39e80ab07be0cc43a187710e620a2c2f287770d62276428d852b04e61c5447488d712160f04c85933693b30f7c19885cb0ba217a40be99170f01275e5f78beb10e761c4b4d437785160f44489429f8a3e147470a42738b4e187c7e685911c3d068e2d38743195232c460699190be21ba44868784815736040558d7b0dca336c13983e318562c643988d7d0cea068c470890d266a17a437780d9053e1afc24383011a860c1c36386fa853f1bbca8e93fd1762141436486f8834719d43a488c1116a19641bd87648157336c6c0827307c630ac58c80ab033e3584af288731af902ae66d8d8104e60f8c6158b1913b227741bb8d611afa21cc2f4849130b603649aa8469089202ac28c95e102060becc798251034502ae24886ed0dae17849bd80ab053d21ce28e9335121a220c45a992a86ef336c6c0827307c630ac0cf8b1884e736043b68cdb0e92276c4eb87311afa5a6c370890f121a242c46188cf116a09cc2aa8c811af6188433a98610cb221cc3b18397072a) (q (ReplayFast.packedGroup 6 0x239600b83db16c621cc5af47158662005cbc689db0e2a1cec1f694f1076916ae1988771053e1d2400b83db0e6238ec70a969b30e224344858e3710f222d4a1793392f061cec368919d301a1a941e085d507e60fdc1c9897a862308640f88749002e0f6c6c08d6d2bca520c6a18d7d2f1a276c39d9800843307c43a4801707b61cc410c877106620c445408a851cca38fc0ff851f1cb65e0c2f383f307ea0fdc6e3847f0d8e22740bf818116ce0fa4630828d0dc6592431186250f1a1f8c42181fd1e620e367948f2d06120e4c1ec431183e2086419887710e92005c1ed8731123e0fa410289210a3e62e4c5d871506220a9c36c85ab2f061cec2ea982f07e60fd4472969b121a242c43c8827116a50bc28798630c4618940bf8181129a275c1c98f75071a3cb24ebc3d9133a54924a6c233311d23963a48a7b18ba581c05587572a5a1bac486866f11ca22d4bcf8cbe8b57005c1ed83313172147c3b885550e921cc41cc969b30e224346df8a6d14d63954a17889d0c4618940bf8181076f00643c688630fc6113421f81fd1e750e6662e85ab1cad0c463988749002e0f6c198851f317662e43b8855507325e0c39d86d10baa0fcc4eb969b177e24344858879285e143cc3186230c4a05fc0c083110cde25ec32483bd07a256c41db4311802e0f6cb4d890d116a243c46786e10e921cc4bf187630df21bec1888397072a1664078894d26a125ee398866f077a10542a8854911f61d847964311802e0f6cb4d890d116a243c46786e10e921cc4bf187630df60e5c1ca859906120c444bd935093af2fbc53d960707a21d5c22686eb197e52acb0c80330056604a1ccc01707b60cc4c5c89d707321b84b4d9871177e243c62c8e55119e32ea1ccc3991cad1c56102801707b65e344ed85e70e761c541fa83d113ae03149fc81c703960b1c14a818b14a704d404382389243005c1ed873114a638ec62886e12d3661c44878e371186233cc898e391ac2320248fc1f104320cc43b88749002e0f6c3988b530a3e62e4490891f16c62d84370969b30e21d5c487890d16be233c45a942f2f061cec36886a50d2e188c31285e711f20ec40bf81810cde1e1cbf187630df21bec1cb83952f5d08663a4801707b61cc46c08d7d2d36243c4618b1907d230acc898d7b0eae1baca96844d0cde08643364a838e62107cb2a41f19cd22a0c3b88331319e2d8c5788e252f8607c472d4af1802e0f6cb4d98712f862d7a563c3d104e52a0e2d98d811afa1794be199031af129e633b962093bb63a49dd49bf8cee5fea4ddc81f06a9068ec04866c802f068c53c8d13002e349c4df89bb13ba068c693874314f2344c69186e10efa4f6c1ab8ced2cf2347a53cc1a3002e26fc4dd8a758bca52ca4eec5e90be22c14684818f26a60814b3e83cb0e461ca41a081ef27e60a8caaf8035028663824bcc731307519460398134881f0a049c441a383461944661832912f2005cbb186d90eee1754732931b02fa53341a082972cfa1cc40cb819b13b606c40db8a831c7e371ca358e75059e1dbc28f929f1cb60c6c44b840f2a4639824bcc1a317e6194466183290726005c3a4873112f21c7439187270682399436489db13ba3184371830914ea0f2c359980321e659447308e5b0cde0ec253ac1a331c6005a4eec01713b6371c732967d0e620a74a00817d032e066c5418e3f0ede147c94f9819112e396ca9186d12ffa3984205976a93b71b5ca6249798346639400b46518346194400b483b81020c92287d3e10a3e170c35197fe893b1b1c184849d05690edeba68bec834720ec28f83b7002e59f43a4873113b617542f389dd0a1e4c6c1e583c9050e1ae415183270e460d040d183e312f230dc62e8b8108fe1b3c37094a930b23134c548c5a8347005cb3e87310e92143c1e582870d720a8c1e483270e460d040d183930e3a1acc98d851f0eda62e453a97fd2e9a52ac72e8dc1300e1b84363847f2dca3e44b244a75802e59f439887490a1e0f2c14386b905460f2419387230682068c1c9931b0a3e0ed41028a750dd202aca85890d0bd2209cb1981ee94eb30dc62e946b18b1068e28f85b30eda1d24398899b197e324460686c708fe0f8cc2c81a3315232f2287c17d031e143a4eec3b71076276c2f385d5002e147c3b687490e620a74a0094bd101e05f4193872916562d8c23f929f0dc252a444b93db168e548c2f4991516c1276e00b9781153e5e0c0c783b490770edc00b87490e6220ec4ed85e5196238ec1c989dd18a202acbeb97d53006243471b866f1c7222d439d86d1076260343ab8e1493bb0a744078b5293b75e0454f9783033638dc6588e3b2fb22f8241dd8b30bce32c471d97812f062f84bec8e36876f005cb3e87490e621cf4c5894f510660ce49c7978d29f663449db9353054605f40c981b529ba191c1c895b1076e143e56e80ab12164f8428743b7876e1d2452a8c511c7600d4bf198030cde38e42248668903b1b3c9d94651867263922d5c0ab0c3e62da287d29f165510662238412876f0f8c56e43b596c62d7c56397d915e10b2e029805103d506262d8858681570f8cc5f40178156005c69340ab802e0b2c71285910b4e02ac3b883310e92062439d86d1076a147cbc185d5075e3ee45428a810e62179c6e385ab07562d9c78e929f040a06dc0da88971e823a8477188792836) (ReplayFast.packedGroup 6 0x29745308df11b7202ac3988595121a242c43c88b5283661d43b18391072e0e4c091866f196a17e41de950106da087c20a974d17ca1c8c2a494b105161b3c29085232c0e04a437293230f7e12043c38243041d02ae1ef933727de02ac2f781d518a62d640cf8e1884e72bc41068749168e1cbc1bb8ac70b2a09cc5c083930ece23d4990879317c92b1e1068df084e71b2c578820d0e9216542ee827316c22f94486879284e7107c365872f0e920e4c139876711fa23dca2488772a2e0d4c2a94377841a0ddc5c08ac71be12e0665a978d1b710dde578820d06ee17746f84377841a37c45a383770dca1a7c366872f15e208343a483310ee21654563841f0b56147428d874914c6297c65a8b6103aa386439e8867121a18a43ab84a9266e1cac28285e92f1e53021bbc6cd15e208341ef8749278a0ddc4868b61916a1cbc6f88cb50b2a63343b34b47841a390a578c20d038637aa4ecc5fd2cc1267e363847f12f7141cb1886f892b7167ca74494f8e665e7a490c5ef2a5a385a120c749070e0e243b3824111d70564c2947938156314c51f8b588d431d2430b86150a1a142c350838707121da4132972e8d430e5c1ca94e88ad31c3c2dd83bb8ee20a2c36488d485230f7cb4d890f289224343a483310ee2187c39797df2fca5824b0e942f01e20e5c1ca850b080a529a147c3310ee2175c2f6851f323d08361ef87490bca5f0c10686d70a6e4d1cbc6848b0bd2171c0be89d9266e0a1c146828b121a22d414883bb051e2bc4a78952f18850eee0e18b808523083429b85e9266e243445a87490bca4d1c2e3848b13b20a2c146819131861cb4bc68a6d167e16543b38393172e53c4608420daf860f7c734820d0dc25a6c24d890f052205f41dd85690d861b645a38b6116562cea2b4c17d0bca4cf45df43bb8bca4ef41ef969b121a22d424d874906621dc4398859510e61d9c1c8839315e61cf4c6a95c92c321ac42e885cf0a361ca4295942f0ad20dac0a78efd270a0e047b7429187be5a6c4859339121a22d441385e50e920cc41e088e3050e0a2c1478b470db26354a9787771242310c38b872d07265e7c1c3866f270208fc3c9428f86620f7cb4d890b26720f04145828f05221a941dd88e3121a22d441387490ee21cc42ca8873285e1d8c3b385230a421a0433a839307b221043fd8249071e012c3c5894f31aa267a106ce69167e29b4be185e507be1d2419887710e621654106817d277a1a8435885d10b9e1c6c28d87290bd215a499b890d176250bc0918fcd07ee0712350c5e5269508362ca87310bca0f7c3a483310ee225ec35886d911d61a8414593c512be2f0c5fa895b121a53cc10648eb87be0cc43b883c111f2276441a869b11d525ee2ca87310bca0f7c3a495c90eee1c6c4bd82870d421aa414593c5121e2434a248869116a1d9c1c98cc719262e5c2ee9474977f5a6c48688b50e9257243bb89210e5a0e4cb3b87670b26378224dc3df2d36242c99c890f0dc21dc40e18df72f7e126c39789bf937e5e425d8c8790e621654a17854d0c3e17746e5449bad36243ca2486e11bee366cbdf8bcd0c3e5824b0e86d909366074a974ba58e5e5972490cc8d1242327a5c0c7491bf637dc64e872f07265f925b0c28b12261b8459f4b47977624845e74b2b8e5e26fa578cbcf2cee2e2a56fc3c10d421aa4be04add8e5e1b2c31b4a8187260d62536c1c31bf529ae14982c8947f03641f4831b0dde547a51ec5930c29275e23287a08b8b1a7c2e249bd8bda51ea4dcc20b2b7a089a4bdc49113b1067e1f4819e9243141cb04491f8e1e170a472c44d0b15235e03d8133302922763ab87938dda199a39fc08301020e9a33ec2b905821b02106c61f0e62243c486890b289250bc99c93b12a82148c29083c10cfa0834111829130791c5608b980a8ca31884adf945c8b57187c20f984c8a731ba4bbe43b7b1962b7a1d6c62506661fa205fc0bf031a071a1abc6d3091a00d421484cc802f070c29c8d130a3e26e44de801707b61cc41fb8d231a4e1b84b4d83570e8624344858d1f10f222d49f0873b0da25e0c2ea83b51a12276c676847f253e1b1c58283e707d2336c60f828d02fe06041d693230c4618941db8d208a73070c29c8d2686af070c00b83db06ae5a6a29cc1c3002e0f6c691969b06ae235a1dac731310d0e6639f9812871b1bbca8e43118c5214e210cc6ed2c9907c63ab83b08387005c0f883e716ce07c400b83e707ca0f6c0e1821915ba1ba45b1969b121e242c46193e132262cac23f85db253e52a45a38b6103ff05f437581fe843307c400b83e72f1a276c1fa873b27f60ed20e1c1f1002e0f9c10c8b530bca0fdc0e14219802e0f6cc59978d13b638ec658873b2d360d1c71b41ffabfa1d5cbed41c38336070c3c981ff038e008403897e9018d07fe0cd81c3038a1e4c011865083e307c43a4801707b61cc410c85a7053e0c443b88331071a2a045428e3f03fe389472d85912f061cec36885d50bce0ebc1f983f507ee371c31186251f363d047c1889d072e03b40bf818131dd0e3618883310ee207c410c829f0e92005c1ed8731317616ac38a83992f0617541f983f507ee647c2f88e21168e28fc51e8da92d360fa444e890d189a05fc0c0942f0c4618943c687e3108607f41c643998e92005c1ed873111ca0fa41cc969b30e2387c6df95792905))))) (q (q (q (ReplayFast.packedGroup 6 0x60d42f189dc937719cca43961b27c9256e04294d4929b03649aa4207b19e081a490c53d1b9d1086b2a8ba5082a23fc21084cc8ebb1b7c33a875c91cb1b7c37c48e387ba305229ec7310a7a1d7a44ec7490cea644ca5193e490e71b4439d85950e6221e445a837690a71054412c66f28fd1ec62ca851f0e625ffc1d6475dacca4f922fac8a10be90eb63f488f710ea0ddec4193e4840f070c2ca80ab0e920ddc1038e510712179c6de86c71506141c723873b0da20eb49f288fd119e1be436f86e31c9a315c0cf8b5c840f070c2ca873101561d2419887710a3e175c3ae85e70f621cec36888530cde4f9447b93e12ffe1a8c2de8fb92f7611e404082070a323cc43058fb48ebb070cbc185d70a3e165439880ab0e920cc43b8889d0f260e4c3b388f71f7a5ffa1bbc1c30b2a02ac3a483771ca20e242ea85e71b7a1b1c54185071c8e1cec36883ad27ca23f443488cf0df21c0434f86e3060e12b462b80af055e2fa41498e74875b19bc33a81f11c990e2639897831c8e19dc3628ba51506595447e8dbd082a512436b978d0c6e32e410f822117d20314c524377838616542aa873101561d2419887710a3e175c3ae85e70f621cec36888530cde4f9447b88f510ee5ffc2878825075a618c2a68623075606040bf83770f0e1e343df87d111e20e241cb83930251214e2eb851f077a10542a4887b10ea21a446787e90c421a6c0f881d5133e37523d8c73110a64f9447e88f7119e5ffc30f869710e51d7628f81c30b2a1cc4055874906621dc4bc187b1113a1e4c1c983d10eba1d9a44ec7312b925e34361885327ca23f447b88cf2ffe187c439c69b1ce258b46e748538bae147c2ca866f106a39c433a952d1cd920d639886770b5637623d8d7830386175c28f85950e6202ac3a483310ee2572c3c983930ece23dc47a88770a1e3e7c2a6817d07fa048c0e2479399aa332c3afc61f2aea2e923aed84f17f11ade08595488d431d5c472468189220e3233fcdeb0b26377230cc29504a510b6204842c8bf31c3ca3d45bb840a0fa42fe934e8a770c24294c5070d8e1bf2293c6e10df1148607394e8893713943604481890e1352210c799080b141430a438f82b25b221bbc04d00960e3a148c863087109ce24893170ba206549ea4243840a06440e242418c3e1b2c1bb420dadca0e9a055c3df041a5a6c4888799121a22d441380ab0e920cc412085ed0902090c39d86d12f0609cc4ed85d513de27ac3508b250b1a164c6cb840517760a44399875f191a0e24a6b81372e9a5e92148c9f1305e1d241488c8d07265e7cc30866f03e2367a202c3310e920f7cb4d890b26722b7c9f0890f119e1b843b886c90ad2647c2de875d08fa1be437d85fd0a0a0c249fe8c32848702ac12084810bda0f7c106969b12164ce448688b50e920cc42028243093658245d2850b0c1a2b7c39783df2c125f7c078969b121e5124b0e86c50c3e24343a483310ee25f94a178397072a108440a85bb06ee0c4a24dcd9d179e179ca7880c51886238c0be96131675090e1ef83b90486327cbc68d9c880b17b4b4d89110f32243c46788690dc21b1c28385d92c121be437e98670c2a186451186810cfe03b44ad424187be0834b4d890d116a243c46786e10156090439d86d12f06276c0e185d51b365efc23f94a91bbe10145e6849b0e0a0ddc59c8a3f1881126e50f982f0e920a4464e83932f3e618433781f11bf11016370847f2952377cbdf828b26462ce46fc952d033e19bcc838c4084830f7c106969b121a22d4487944901561d2419887710482005c6fb861f0e5e5f94b0e8ba5285e0e5c202852510a5090e39783df2d36242c99c890f0dc21b244df4241841a126424d420f82fa08140e2420d81560f7c3a48331041a1cec3689783305e276c2ea8a6d0bda120499b8a2f145a28a46d0890f121a242c23f8827116a4f8447685bd0b823794383870f0a52149c0c0820f17a60a4465083932f3e0e1c1c48767048219bc11f8159027a311c44e87cd2c0e090c3c44291aa0208cca6b866f08e61d941c883692c2e2532107c47f0ee20a2c367820e841b02ac1ef8749066229b42f69337121a209c45a82910902380c3978da10dae276c2f3978d0e2e32841c9820d2f3e0e1ca498bd30cde08fc0ea80c50cd6199cb4486b709a912063a48731051d0a460558a6d0bda4cdc48593e1121e0f7c3a4847f290651ec3878e030d960a4459f8bd306ee28fc62343778ee21ba414688d485231b2c05585ed266e242c9f0947b0e1e51f41ef8749290611fc48787710516083e99288d50dca075459f8de5033e311a106c72f06620e4c110962b07a226ec41a40ab841a2bc405583df2d36243445a88790e92083c39d86d12f06276c2ea82731b321cc42ca83b50ec6369c33786752a5a36da139d7830baa1b4439d83df2d36242c99c890d116a209c40f890f119e21a4370874906621dc436385070df21bf433785f9077a087c20a84a909621aa435180e907821dfc15796f30f5a1ec43e1884507b20e4c39983592a4e1d9c1c4853b02a6568a107c3df2d36243445a8331041e09cc4398a13142e0a42139c7491bda09cc398932c841f1b1c107427399665e346da420fad3624443cc890f119e1b8428396090df237b433786750b2a177472089210c2902ae578820d07be1d2419882730e761b44bc189db0baa) (ReplayFast.packedGroup 6 0x209c1c3943b07223304a0c940118be349472f82452bfa096c40793bb24960d341a7920121da5edc54f81bb08012036a0c940118be349453e8e5f048a203c9dd8bf1101a239c731545d850a0e9a796c73d2b62094c13b836a94ff09fc11b4a7da8765064afe940114fe29f41e483cb0e460d0435c82a31e59514eafe83c907961c7439183410d661ae415197fd2956102401a543b87ce2d92a0cc18f16c9505e4568d248b8b4c849fb85250be21714a2b480f9cce203c62f83e31a49203e1ed829d101e2d929ddcb6527730f9c9da53b3a89229b29d8c09f00694eb63a78d24a7535e0c72c87351cc61b843b6861f278a2434a1793a7866234929d1c51d1c46147c71e847d27722d929cac3dd1a494e3e7328e670b1e38d29b7c73d008601041b74b158dd618a43ab952d089a5304336894d0a0611dc13c98cb01f2085caf486c10da61a4a580cb1503862c029a9d3850cda3584333534f88fe234a9a5c7c30f160174094533f81361e32996c1c318514c4e58b81c3160520561338313102a1fc43d0800b044530de0268c368c6b107433d8634a5af0a34b05526d818a1b6cc52519d8dc659427f7c4df08253f263a393ac9f3f5a24bd14f9b84260a927c8cd390386364a7bacd6b038634427b7c6eb089a1a840eb85029e531d0c7944f3ba7524ff279ad52d2cc264b43504f2d906a00d2794d7d3174939867308d529e3b6424bd14efd856e03a415947d3ae161f4a771c6771a413a869fb94b89d2f02ac67b4e658b2a005a730c0ab19f5397637086e9188d395e3a193352aba2e9272ad52d080927662fe89d893df0fa44f74e438b1e553a71cc1b7099938de156926c9c6759bc71e4c2f984a0f7c6174e1f9c3654b47254e15860e0c02704c1912995370628f841f0bb615426d9c41f30a229b26d4c7f31059369e1ef8d1a9b3364a45bb4d8f8ce22dca284c509096203a437e4d8d8bf62dda6c5c6c50bae107c23f88db0a0e4e8a147c74f051d35ee37087829af319c44724d71821a35b60ad973c9acb08140e04d6188da09fc34949d9aa5a2764c9386a09aaf29ac5b74d47908a1f926a1c5710b4d34c644087949a4717a499f4d218e8655fc99a4d139a5e070c6c44d099c06383c3398e0899db4e04b654347868e4cd266fd335197b141c9a14b1d91b6590c5364405880a2c7265dc46b089d32ce45388a527c24c844de870b0f01324e05281aa990311dcba14405880a35ea412c491129910164128d651b1610144529321190110162028d8b0a0e20946b28d570b1e177430a85ef1b1d32066c78c718bde1d34a0244059b1e101499088251aca17bc3a68c70880b351c6ab84050bae34c46b84405904a35946ab858f0a3a229443a86d71902152420a85e7080a35c42f58615190b141444a44058bce1b5c4128d650916363c26685ef0809320639c978d1909209641299291ae120964128d5698e350146c548259b1e337c3a788251b153176194873911d120964128d8c98b71d3c62cc5ed27b5209641293350bda35ea412cc590a3e243441285951af531662eb8d7a904b1cc443c88b50a922e943b18415104a360a62bc4f909fa03642ff4c518dd61c5c333937b05cb09d410b82e504a5313622693a6986f097ca0b4c118f9e1fecaed4c0d89325d325f7ca61083e61425f6d36f28b92f0e3b7947d0a4a527a5dfc13503811e363c687db03052ec614e9312972f50ecb7a4b81a72a04b25b0c10b0f452d1e23f88d49373097c4dc4af18d9a639a56fc72731ad2b7622f9876958f1b4cc22439f84e20e7a536c7352a81196e3a5865a94d70f9c9a94a618e6a4ec252ec6cd2a55085610a972a8a030e442804a2d8e5e5282437c73310dd200613288009453020c28c4a23863629aa50bc6c70a0e21a4467899f055e1c02509c0830d2527be1028400933f11fc2ec84ac92f7219c45a979f30c219bc0f88e0c924312b4b1e8adc8f271b34a95822128a514f63398e70875f53f43d3438985d619a2103c17d0381070e1c483af040e02ac3a483310ee214f42c881c30bae17744908dbc8a7b36c42ee8016871325ec1d785d5040e1cc4055874906621dc40e197830b2a175c1c49347032214f428e87930726603447b88e90c3e2dba29ece330a7a38b21c4c3891ca125ee1d780ab0e920cc43b8897b038616542ee978d12435f0c4908dd892f70ebc05581c30bae1774bc68dbc91db085c12d4835889252aa253c4a70fb91ec633a8673198d1a5ea5684ae8bc71784210c6d72b910ebe0558207075e147471989eb0a36070c2ca87310e9210846d88a832f8638b2210ce330bc6122cb3785e92f861b5c2108e2c875b165439888e907590ebe10385a7038602ac3a483310ee21ec41d785950c3e1a5c351869b1fde1dd43b985e50bce20d44398867112e23844768e5112f636f241ace711b9e391c50985070bd6599a1d7c77106621d24055820703861ec42ca873111d2628ca0c88f70cde048c3b383910726267c41a89ef0e6250bc44b85e514261cec36883ae9427373ca3e8e4693df5e0c7388ccb324a572439e95cb06d20db473686ad270a1c8c333499f8386165439887490ee20cc447488f70ece0e4c05585e72f1a5e0c3c947b19c661cc42ca875f1c5a5f0c439873b0da238744ed886711c21ec46d8869b133d159e027804b0acd27ae28f851d1c392776368982e937f)) (q (ReplayFast.packedGroup 6 0x39de314862d05a6096c31380690a7a1a247b98fd1048a0fd45ff990d1ced1a9eae886a69db714f439386bd07e60f1c35a83fb28b20bf49eb8f731f8a3e2c7e882d71862309c4c383ab07063c8c782816b1db538c6a3a8f3c8a7b38c431386290efe14f473b54759e4e19547a4547388be11947eb546b9eae5bac7b454598c5218b4b42543b9fa618c47ac54339d363a8c2a28e82a8335acc7665417a1ea3d2272fce5f1f0938867388e2119a9480635e87272401238e4718c8aa827189c314847729294f5e31486270d114ef667a8da51bb6070c6a653bb94ba63ecb1553ad85061a3a9d4c6270c5a388a9d3ce9b09463f529d1cf2b05563cca9cace951f5e12847db533d9d123cac1568f24a6531abc35e82c926523e2a99bc26904da3d32994c7190e4e0dac7d38f5f1f8a0d341558b9aa64718a43158573089d4c767a586311ed1492e70686731c254806bc583cca1eb5aec7924fabadce3cca73dc7271cdf1c641b64e67807609a4b2f4e3d8c5a18ac71e4e6386561fa272fced30a8a3df272cc6af0e3206f43bb4e4f837a1332718c6291c6138f6b4e93bc9c6717ac7234e319c6219dc3388e789c63189c31490f51ce5388e13d82369c4308846014b979e723a6c78b80e702b62e5a70cc11b1f5536666cc85b89c1f1cf4c6894729bfb384470986771c0d375e0738dc582b607e26ccc0171bfd364623a94128cb74f7c9eb865a9b1b461c8d382ad204935fe00b85b89a6f005c50d4cc188e65dda5b1c7430bda175c3988e651d4259a253bce650ecd29160219734937726ec2f785f11c7526ee71085ed1c3106a666081a90f36066c2f489bb0bde291452484c8937729dc53d84c8835306a43cd49298e8a26ea3cdcab5156229d20d4c5e909224cf49a0879b034e06a42ea8b63167e24b449493d50bc22cbc69b87170e461d043ab96070efe2c2c73289bb16d61b446bf890d27ea2b8414e93169aff1b44a0d987507220e4c091836d15e934de248879b26821784597933d034e24a40d4892d27aa2cfc295877f1e6a1d0cb0389bb16d61cec69b872a9afb014c02b858a9a6f349402b833f263a3496391943299a752040654cc19b2635f42f78d6732522c7a3d9c0910f6531a61c0824a98bf0454a814c0180ae5db25f8c14703112dde58683e315c52c565ad85ed16f52abec61871d078d1dfe3bf8e4f1b322abc3bf8d8d1c9d2abe73d85b91c6217bc3bf8e4f1c1e169ca9a8aaf2616177429b8dd6955f1dfc2f28e4e955b0764b7b4a7d82d654ca3bfc5b91cf617b43bf8e0f0bce375c46d889b122229f45f88e7b0b7217b43bf8e0f0bce375c46d889b12222ab23bfc76f2f0639bc30f877f1802572c7078cd30a3e33042dc97831cde1dfc60095cb2afa383c73d85ed14fa2c546c8828f1a6d1dfe2dc8e7b0bda317c6c8877f1cf62ab699b8d368eff317c6c885b91cf617b45578aad121e242c9f0877f19a65e346eb85d908fe51f412085c11c622ddc634477f92164ce4486881f121e201ca2486cd05160cac1e88737044229743bf82b306aa3bf41ad863b08be09bc9cd4c5f8b7239ec2f6876f162a5e0c737861f18be334c707851f14fa33064858d372a0e317262fcc5f18d239ec58a85b90bda5e346eb8d370bb2541c9944c5fa9ea0a74bc18e6f054e334c11083e52f0639ec58a85b92cfa0f1c11d871d244e276c2ec8dd696ef05f42dd8b7697e32c546c84291852201ba5b2c6d9052e55443bb4b15962a31a41f18d36962b5ef45bb4a7d915a34da407c469089d125e39e86bb092e61f22e9d87f0ba516e62dc8e3d0bca4d345b2480d8a3a1d34c5d45b99cc6399c3708dfd1c66388c2dc889b101a35fc4078dc508fe236c94f86c70bd239645b2817d0b76317c14683e126464f1472f890f0eae1134375866d05be2c54ad88307061257345f8480f901e399c6fe851f1c66388c4068d7f13b65e342f3871b19820f445f894f118be29f49d4874b1cbe27645b2480f901a35fc692828d0516203c62f4d25901a35fc73386e112263492876c6290eae113437586a10e5619b408f96929cb34eb47334493892603542814e339c662fc473385f10e9a14942dc889b101a35fc6fe88db1b8a179ca7893a907c2317a719ce63101a35fc1458e670dc2515c486874d0a4a20346bf87711c661a8c23f8dc52f1a276c660872d28b138ce73386e128ae243c4068d7f0ee252a425885d52f063962258c61f31b512ae258869909551a3e31486270d1d29f640693951afd212e1ef96708b73399c73189110b723304bc68dc514fa4f1c3818709109637f253ece67101a38cc6bf45b9a1da398c73386e114fa244441c880d1afe16e45f8962b07a20f6c1f083bf18be2d940be93ad040a631c3be45b99cce398c488880d1afe37f439c85b90e124f1c719c3df1a4916e66fe90ed1cc6399c3708a7d122220e44068d7f0ee2212c6e294f12cf2276c62f8e590e360f84362941707821aac2f485b91c65212e8768e631cce1b8453e880d1afe1dc436386ab08fe38f42f293412746388c3a6884aa1db399c53e88b9101a35fc3b882870d4a0a341458c5f17e20c6c36c94f1059237f46e2821f14da3964be182331c7a330428f8739275a212a53ec80d274e35fa407d4f117e120367339419101a0ce4a1d83c8901b50646928cc10652500462f8a7d1cbe09143a7880f101a) (q (ReplayFast.packedGroup 6 0x44605d8f950246187473e83171eae52b47be826d0fc220ac3ef87c102ba00e4094812d07420e6c004810b0222043c3a487310f423bdc474859928e60fc647b8762862f1f8441587df0fde1f040ae803904d20d44bce812907420e6c00480150222043c3a487310f42088c11387e90d9a22c431a40bb8c5202ec18b8f7d10263ce40ad89890fc20fc49b38fdc87e30c5c7be826f10263ce4076815b07e200e43e787a128e6504a409c8130d5e1c640d88776862f204c18b87c10c4e18b45cb8e9b007e027caac8f571f5e0d4c0d78f3902b604a4084810b27aa014c77b4b97862e508c9d38b971d7a024405a82a72752511c7ab4b97a74e2e5c18b94d51eae0fe479c815b2b56511e1588faea74f039ca264e4f85de5c6a409d3a71e720c5ca118f1710263a6c72783f91ef9393e0748e4f2de54e9e78b815b28e9204e78b8813274d0fc602683f09027204c7be944728eb3ebc08683170f8204a41a283532d4a3d5aa23c175017603fc01f83170fde057c0a98fd71dee11d49b9941f1ed209f47ab8faf05563d82409c0bb007e043418b87c10502204c094815f02a63f5c77b8475283d204e31686272ab2204a9d3cf17021a0c5c3e08f3902b604a45cbc3452d4a204e7ab83531f5d0fc6a2c8f6881770c5c3f7812300721c94393862d0c563f541f894591ed20134a5c88131efa098405d8f3902b64e9c7e3947505a60b6475e8051288e2e5c01f80f3013a00d4a5180da972f511c05d94591ed2204c7be8261009a0fc401c8e9b1c9e2e5aa23c8131efa51647b48039009a0c5c3f794b904c202ec79c815b1faa0fc49d38fc728ea0b6475e82d329ae5c6c0428081288e16c47eb54759faa535c1f8948aa74f098402682d729ae522a05dc8131efa0c5c3f794591ed252e4a1180bb1cb23a6a05dc0af1c9e5bcc05d8f17274e06c47ec4e4f8c4e18b415382ad2b123d5a409c3170fde51647b494b92846204c75e94751d36024405a82a72752393c7ab54758c5a189caac8f5728b23da418b87ef0f823ebc1a98f61054e51d404f8f17021a04a40ad944ca8eb1aec357982d099a06dc0de8f171e720434a3a4813862e1fbca2c8f6929721f0402894d51eae204c79c815b299600fc04e93d502123ebca79c3530251532ea2c8f69062e1fbca5c94d529963d5aa6ac05105020c5ca1186270c5a010cb5282372ab20d141538e9b2b565bcc0a98f171c323bda409c3170fde51647b48f571026532e74d8e4f9f5e0ac47b048139c9e204c7d754b99faa189c31680f101ca03ac0778f7d1d7a3a6c79c95591c9e3ebc7ab8813854e3d821f8c45110250c5ea2c87cd00723da402683171dee054ca5c94130f3a0fc4a6a8fd487e33da418b8ef702a652e401c804d0f9a504c3ce94f307e23a6c07480e7299553ce42d847508d211dc7eb8fd31fba157432a843ca9ab03c407794cb9efa51361fc8f3887e300fc7b483171dee054ca5c8039009a1f34a09879d02461c7c39287270c521c641f88fd71fe210447e995c307063f1c1f78f7d01da038c79c8ebd00a202740d7944c87e33da418b8ef702a652e401c804d0f9a504c3ce817907e252562aa85a887e3042c0a9813f07063f1c1f783f11ef9504e77b86290c56114440994131fba11647e9844f0aaa23c2409c6270c52204a18bc3171f8e52541f78f7ca92b0c5c7e3949507e303b41f854959ed2098418b8fc71ed2013401c86270c52532c3ce845128e652547ee54cb82b60fc61f88f3890275254a2043179ed2532c7b4881307f63df413094d51faa03c418b94d78c4e18a437b86891fb953567b483fb1efa098402680390c524d9c7ee947329ae1e7407694d4a9af056ca6ac3fd1e71532e16b83fb1ef9531607781faa98311b427c54b984ca4f5c7ee4cbb8aaa18a4315855b0ac23f5c65d8fd29b53074c0a6439d873a36a4111547388a251cc22c94b1a6463f4aa56c7270e320db4b7854a788a24eb4a204e4f8d761abc72795baa8eb056c094544f831a4f52994c6290c5a0b4c16e825b1ed13f3e07080ed1d693b6e33986710efd2b7e77881151da5262607681f88a7b1ad435e805100aa0c1206bc0691312035c76d86270c523f3c344853d15be3e9c1bd8f729f9f18b403486270476262406b8edb0c521a2429e8fa706f63dcc12b932893133b6c39387191f9e01a45d593a928ea0dac4c48ce507a231e24c4c6271a5e3b6c393871906d626227e7d3d701ae0f6c76d86b50d7a18a40348bab1a7214f47c58309184e0bf49b093289cef3f3c79b4989a89e31e206bc0d71db61c9c31386af0c5218b438c8069175614f43448d271fa20fd41fb89890eee39dc7e28f8b1e9208dc1b682af01165ba475395df2da9095e314862d04ea095aa43d4871e5d0296020862d0c56029408b8034a947078c09054a18c5218b413c8256a93f03840669493a8564dbe3ee81f881af035c73b49899db6262273bcedb0c4e18a4316806904761a2429e89899fa20fd499440d79cee3b6c393871906d6262438c8edb0e4e0dac03493a9292618a438c8edb0e4e0dac9b0936f0d6a1af4900961918624f5406b82fea93b3bbc78286551df1524e03494930e323b6c393836b275227bc62581c318d9524e5a181c316f5262631493610d6a1af4313862d00ea01444c4823706360bfaa43d6ab1e4d52060e18e0ca8eb1af439383f5078d) (ReplayFast.packedGroup 6 0x217c3ee8f0d1fc618140fe4f0d826e02b420184372e3a158427f8ffd08ea4eb2123c24702751f3e09b806300ce02b427384e30f9e3f8409e84032b352b7e07680ef0e4a1c9c7e78f931f02014404e803f27aa2b7c09b8f0d1f0e06dc0df81209e1b03b47c98fcf01de3e0456f8051007e02749ea81091e1a139c7c44f0d8c0a07f43ee87cb2d7215542b0868d1efd2b7e028803f013a4f5456f8ef1027e3c347ec8fd701461f043ef81fc9faf014401f809d27aa2b7c05685471fad3f662738f890c0a3f5e7c384c300d256ea101c0ed04053f5622a93989df30bbc77c4e4f81ee393a7e9d4591ed13f1e142868a9f5f189c3148f9d8cee19d4546463580a618d27cac737116d3e4e07680e71d1d3df60b181551dfd3da6027804d1ed53d5e0b08f9c9e7309749f493c89d8303bc7604f178b72005c64e4ef98d6a1aec06d81e909f139866bf8e609d9f3fe4b6c8fe48863022c11b40ad886202b2409c6291f26204c76744318c4e18ac38c89db08613bde79b8f2508da3c9c0848ecd1dd60e0caf88f330f7e53ca76ec28527113b3e31496c71f2529e63628a789d7b054c35b4e9b870257ea73ec18b289d39be0a98b60999b1ffc3dd4cbb8d6a1aec27e4b8f8a3a15423e7cffb1fc2158478044ffad4613fc2ab855b1df113fe7ef85611dfd04fe029811b10550446048973f016b564c05a40bb8d761ad427f40ad81763b740208111015a1f3c5cb813f02ce04545c781b5037e51bc0f28146971f02ec76e813f022a059c5c74b978e3e1c9402980570b0d1a3e03a80770d1d2e3e357899dab9204d23e7c0ad022215c409f453d8f9e16e2056c0bb1dba02b4bfb813f9dee0dbc05d8edd036a06ec78b813f1e7102b608880bb1dba010435d86bd0d5e1c6429e805302ce0454a9981e527aa02b44b8c1bf0eed14f677b853d133a3c5a29ec11101763b740208117014a06340f093d51d7a3f1c02a853d1ed24ca41c18970933b02ec76e86af0e3226740dd8776933b1abc38c8f39027e1dda49dc0512a11203e0aa81132d8104fe0aa80bb1dba06fc7d78e9b01ce04fc9c996f48f9f189c31496be8c6b04549ea411182220dbe35787190eed0c5630296028223044405d8edd0b320c547ed80bb1dba3f5c304836e862b02ec76e86351fae06d40dd81bf1e2e3ebc79c8e9b02c60c52052c05101491a36314862b101d18d608880bb1dba16660b98e6a822304447ea8fdb01763b74305836e822302ec76e811106df06ec79c41119faa02ec76e80ef02223c5c1b781611f2a5b5c7ab81bf03fa3ebc74d87df0562508cb79436f82223c5c05d8edd037e3ebc74d8315ad8604fe15382b1055e3d5c9d48f7c825b168473285a4822302ec0da8edc8177044405d8f95024609b41348f7d295a3d5a088c1111faa02ec7ca815d025a3bdc085868d02521f1409f87f30c6904fe085804b1faa02ec7ca815d007218a431587bf0f8a1f2c9cc8451288211547e9844f0aaa04fc1c094a11ed104b60888fd501763e540ae803900a604b41b787c50f9e166475e80490f3a1fbc18a8f5706a25c3c0948f1702120054111882b288e3a6a415c62d0c5600fc9d8431582223f543e7812d0176166475e81230e4e1c641b680bb024652b47be80491f2a057401c86270c5a0dccb5a823b1ed23f7415383148b330dbc3e2805301763e540ae882b1eae010c70c8f17021a1664094482b86de1f144158f7d02223f543e7812d00a602ec7ca815d00720d44b8781291e2e002400a8e190f3a00fc3f78e9b055a088a415c05301763e540ae8123295a3d5c1a8970f02523c5c0848e1903ae01ec0a347cf81e203bc7be83ff1e710dbe0888fd50fe60dbc31ac0f101ca52e47be8ebd1ed211b613a82eb27d10dbe0888fd5025a02ec7ca815d00724e64027804d00923f4c7b48ebd06de022c235846d27d23f5c7ee82eb0ec23df437b877e86df00e40888fd5025a02ec7ca815d2732012475e804f1fa64c8c2798fd71fb6181c0268f6901763e54313836f06e63d5c1a8899c86df048c39386290e324d841b7412d88a2118422a94b11fad044605d863502223c5c08680bb1f2a057434681290f821f7c3e78f39025a26247be412d8176048ca5681111e2e04347ca815d0d1a04a43e3882f0f8a1fcc096862907424f5c12b8fdd28d6204e33b8ccc8f9f0ffc7be87cf1eae044478b810d01763e540ae868d02521f1c41787c50fe604b4415881305563eba409c6270c522e4c5ca955b10263da4a508fdc90571f3c35e86af0591204e05d8f9502ba5dca3e7c1111e2e043405d8f9502ba1a3409487c7105e048c31394ad06e63df47b4937106f60fdc7e3468d817616647ca411181763e540888599869e3eba088c1111e7202ec09186bb0e4e1abc316862b0e32166474d868d1eae0dbc7d78ecf056224ec49c81b12d3a3f6426a8b8f1716176c5c4468d8b3202ec09186bd0c4e1abc31694ad0d1a0b3411d468d817618d639381231cdd166608881af1e71044605d8f9502ba048c08880ed01ce03847be8e9b1d7a52b401f805109ce386476c8fdb1dee32ec35b411181763e540ae811103f104b6313862904ba09c47ee84770d19044605d8f951cfa18743f087e3102e0c5c7ab812d068a0442096c0bb1f2a048ca568f7d04da057401c86270c5a5ad411d83731fba0a9c7b495cf06263f4c16c84e31d79)))) (q (q (ReplayFast.packedGroup 6 0xba474f80f11d1e11b47468e8302160074744806507f252b47488ed91d350ba6752812f09ce3a020fecde30b4504be0528e85025e038c7478e8300c63a5435b834506a65bc4745412f81ca3a7c00e8e890aaa1574be48ea2814b3a1400e8e8902de02942aa855d1d4604bc74080e52e663a7a097c01d1d120ba474f80f107fe3a3a052c0a51d3e03c4747801d07fe3a22052c01d1d1202b42018e8500c6019c0528e8101c63a3c3e78ea7035a3a1c089813d0fa2217c21d865504ae3a32052c0ad08063a140528e8702260f3a00ec067015a039c0708adf003a5b8474087cf08da3a9c74684e31d3a100c32a812f1d0a07f4743811305d210ec8a896b885d3138c74e856109ce3a920fec0ad09c63a7420180a509ce3a0c752856102775d7c478412f81ce007456f96e10f9e3a9c0708e8108da3a342718e9d0caa04ec0288e19025d04ee05686270c52010c09d8a8a825f00740738adf01c23a042368e8d2dc21f3c75384e31d3a195402880ad0e3e1c9435e87270c4e18a4743812f0082059c74a83cd080a0eac74c81e32e6e139c2c08d9104f62da409dc6311d1504bec4b801d95be03bc03180dd015a1af439386270c5218b438c803f2ab200747608f5b00a202742368fb727aa3db408482e90c623fb41cd813b1e360f3409786351dbe0dac1b88ee11f961f1c1a983ab105e23ec57494ed03ca3e64ac78fea827718b431395591eb602b420a86bb0d5e5a847708f61054e38e4063412f81de007477d8adf015a18b431395591eb60ba43188fed05063b04028803f013a4f5406e87250e4e048409d87cb0fba07f409781bf011a11e47f4413b81de0074056862d15be189caac8f5b05d218c47f68ec100a200fc04e93d5021211b47b6806301ba18a4315813d027615541c197551df23f2a1cdc0ef003a18b456f86272ab23d6c760846d1eda014401f809d27aa042403187ed0fe61f141b58efb2be20e6c1c08fcb07de3e621b5cfb7007e0eca174c0ef0c5a2b7c3139559003a3d6c760846d1eda014401f809d27aa04247db806305d23f2c1b587ed0fe61f141cd8efb076718d4a798ee08737018c1c195f086d7082c03280dd0e32089415389db018d0ba656f83ef003a03bc56f8ec108da3db47db862d0c4e55647ad806300ca1c9c31487191f320dac1a68cc52dd61fbc414839b29da09147e582ef181d04fe105806700ca1ffc3fa88a304965bac1c98684803b038400e83b315be18b431395591d6200fc35a86bb0a060ba4b93803f003a18b456f86272ab2038475883b305d204fc75f80ad0f9e3b2431886bd0e4e18a427f94591d663aec1e6971d0caa216c20287ef2dd60f44bd444ff81c2007476180ad15be1f3c764862d0c4e556475886310e4e1c6475b853d0a02183c75481bf1d890ba60708ebf015a2b7c3e78ec90c6207dc38f87250c4e18a43168eab09fe01dc23a8ec30b0e157471386551d662d241748e7d03d513fe0708eab015a2b7c3e78ec90c62189c31484ff1d863fc42ae8e270caa095c75944ff81c23aac056863115be019406e86270c52095c759971d0caa218454687ff281a565475b43cf80c6019c27f43b3815a2b7c3e780e1003a3b2431686272ab23ac431880dd0d1a11a426f95df1d8e015c05686271d8a4d041d9813f26463ab476185b50a8237b21d9c03f03ee1c7c39286271d561614a068eb704ae3acc1c08b0703da062c415401d8d5e007438c81b70eed007600e8051007e02749ea810915be11b43e7862d0c4e556402d806300ce019406e80ad007a187427384e31b060f3c7f28f051ee63c8c7af8e7f080618d476f820b1dce3f4406b87790ef6308c09487bf0f8a21643eb87870fe610dc04d809926c65bac2af85f111aa18cc0c383b30fd5308e773862d0c4e55647af83531f890f3e3168adf0c4e556404e801d09c60374611846d015a1af439386291e163c247748f192e3a082c76f865510c20f3c78a84050ffe035c1f095f4984718b456f86272ab21f3c04e8051007e4f54084801d09ce138c6c187270e321c7c39285d308da019406e80ad082a1af43148ed11dbe0f3c61180d701b60b4c7a5931d0c6250ecb8e8f550caa218420287ff07be09327a5c6271e432d54786c5ed16bd3b7e0f182ef01b53b4605687250e4e189c31481211dda52740df86312d9e3902611c0d90c5a2b7c31395590f9e0274028803f27aa042400e84e709c6360c39387190e3e1c942e9846d03ee018c05684150d7a07bc1e780d70c6a308c76f8f6b1eb250ec78687f30f8a3b440944f0dadd63b461a98fb29847014401f809d27aa042456f846d0c5a189caac805b00c6019c05684150806308c768931d1e1a1efc42c9579086d3c36236862d0c4e55647a58051007e02749ea810902520d4c7b34c23815a100c31486552e3a101442d8f0d1eaa0f841ef8c229e1b02b401e86270c52082c3188789030239026c1c7270e321c7c39285d315be11b402d80ad007a1af431386291ee23d747908f031fc63ff410584030c621954b8e8b691c82216c0f18789079e06046c147cf88ee4eb200ecadf013a014401f93d50e4a1c9c09b8121021206fc3e7846d00c6019c05684e709c600747b88f6b0806158427fd59b027900763928727026e04840848adf00c6037478696b9027613fc1c0801d05023e942b08f969e1b2b7c03387d10f96) (ReplayFast.packedGroup 6 0x1fc1d3862b0d26269428086e10c6b608c83082af257518ae0218045072618aa319c5a300b2088c03d807900fa01fc54a82f127e22a3c6bf8e6514ae17742f68cde8c570884909461d807e010c0229213208a0ab493345a3844628c44d980ab13a253d44c7858b80b2288400689452fb228aa2afc00d12c514064d08677134913fe3859404897717b499a442d8c3e50c2208c2af24190fe68bd835323590f3e2c78892858351948fe42238582088a1d9c0d927225f121cdc9e1038627121b5c2b112710bc617481c305df01644ef42e980b22702172c7450cea4f92160c9cd156e28d4a7a89af072601f403d83a70082011403f82c10b621972160ca352802066c533817d156e1cc4a7a89cd135e0e4c19487490baa143c15cc8f714ed088e4e68a35156e070c4f340b58122037c05a959080c328542f68a1a80bf1cd4a3c405d935e266c2f6899680b729741e8945080b31cec4ee400d85261b64b7e4009809a012440c913320fa0034004805b2026017402c86d3270a501c897916100be44dc156895f12a6088c3189157097e453202fc0f731b10166024907d10320b0402d90131032017c8b0822313fe0164030405f80be017402d901300120034024907d009a44cc13c863d0c7e453489784a112860ab489b80f70649018602d9013103227fc25095a12299017e02e805b202601348998819270a501c897916104462a444ff863100b210b48a6405d80b6404c006804d2266206436d86d5280e458402e846900b2455c11189fe80bb003436a86db009241f440c842d229a0b0440c804d2266003436a940722c21b6c02d9013044612844ff405b801a012483e804d22662064271915700b61b6c16286d5225e501c8b0822305ca2a4202dc819009241f400484e322ae03ccb7f800d0d661ab478195bb093212ec8ae805b040a44a202dc05d00c25dba02cc46908ce455c250914c8013012483e804d22660be48a582eb226e0b4c02c8009000e016c02e806100be0ae49b0912f05d20a9c8a282c70626205440883530fae433c0d991130756060a174c04d22660ae49b0912f009241f4175913705d20aac8a242e9857225644b5804d009e196a172c631229a0b8e233842c8573206402691330cc64584024907d05f2452c175913705721bdc160c4e322ad0ae64e38ab307be278c1f5892a801b012483e804d2266206478182b905e2085c160825280170164006800b0012001c02d83532696569a111c2230dee44da160c819009a44cc160866322c2012483e82b9089a3c0c178828709c6455c13a91370dee260c52389c70eaa2acc024804d07c61ba4171939f0f090b0640c804d22660ae4024907d1e0623b417842b9809241f4026913310323c0c17a82f084470134899804920fa3c0c40c822305ca0bc2111c04d2266012483e82eb04ea03dc192822307f644fa111c2c32026012483e82a7000e016c02f95a91032002c78182a705820bc415c822285830a9c1608223a28a44bc1a6822283fb565cb87412f86a243fa090c7530ca102ce365963e814b007405687250e4e189c3168719014a04bc77581bd037206bc7808ecb02423bd42a380b31d56038c0fe8ef11e0a556477693690c625bb20fec12f01ca038c77d87cf1de104be05286af0e3225c4052801d00c6019c056812f035e06dc7668f450216151c09587bf10b207f479580e301e23abc79f84e309ce3cf4b9d8f4683fb00747998ecd014a02b420a87270c4e18b438c955903fa3c941b882e91d5d04be052801d00c602b420a87250e4e189c3168121016604bc7668eaf021603940718f3f1e5655643e782571e4a505c7938f3306a604a4acb96ea85d30d4c0728c9f1e7e1f3ca0b41fd8c5a02943139559007e007403180dd0e4a1c9c02880b3024206bc73e949b05de3bda097ce59014902ce01f862d0c5624ea052c01d00c602b420a86bd0d5e029407481fd05d23fc4346836b1efe3cac7788f850aba04bc0dd8ed31cbe0b3408595f701662f22097c0ad082a1aec35784d5025e3e1a1b5c2e903fa3fc434680a501be007406e80ad082a189c31487cf06d60e6c12b83f91dd63abc7a18f491e4e38c479e83830aba3cdc71382ef21ea5c6cb6b81c087370dac05280df003a0e6c23683f91d5d0e6e1b582e90f9e07f47f8868d003a018c0338065015a0e6c1fc8f431e4e38c479e84030aba10ecbb08861002a5c1a1cdc36b003a0fe4775436b85d21f3c0fe8ff10d1a007412b836b07fe3cbc3148f431e9238c43b08d3286d7095c1ff948685d30ba405241fd814a07f4174c0eb003a3cfc07483ff1f0107f61b580a501d2037c75a84e303fa05dc23a82e886d70ffc0fe42e98e3e1c94273858b0b5107f605280e901be00747578f2b09ce138c00e87cf08da38c47a48f3d00a23bac23a80dd015a105438f87250c4e18a47a3858b0ac2389c52190f5281a09eca5681731b2104be25285411b2d029600e8e89014a06ec1b740a5814a3a740978ea503fa1a3417441fd815a10540528e9d025e3a94b5694331d0607f474242e989e63a7c0728e8083fb155408580632b3d04be0528e9d1d0a007474480670e3e1c942f4812f0b0a05dc23585b0825f3a0c08580ad082a1c7c39386290c561c64baa84111d4e11aca198ea30ab607f2052ce85014a3a0c085812f0ac202b420183ce825f0294742812f1d02)) (q (ReplayFast.packedGroup 6 0x16e42c78b4e8f3f2ce459a85931681047e0b58147029a15f408f479389ee5e1a3bdc00d19011de607b949b090e0b9a383c2ad2e1a004411244378f72217c0658013086d1ade3188545193d1a3620184530849197601b80eb0f3d196e13e83632cd6579a328c03701be1e421b5c00d053a59f41e3836b006a1024692463f810a020c348463d8e861d2c725463588ea5782319c7470c57164c5d2461d85b60b6492a45a3a142426c16b90b08abf141ca3e85eb27ee229451e45538d920a2418482b280b7381c11087370d9a0d141538a3706560a2c1e88dfd14ba016c45b8793116222ec0ae826d106220241df8efd056e0434ad187a30f8a11443d797490932106c219921b2c724aea2a5c00d275e4ffa29fc15902ae4a9a1b5c00d2cfa52341a093f305e3003439187291afa106401a42ef96ce2c141ef8b1885d31cf419e8370840f39946bf858f1ad107360b4811b039a051a097c159027901fe2a987070a9501f61f994cc80f7421c8c782d9233101e600680532889016607280ce80870df47894041806e039cb97403f8d5a1ae4167401f8e8e2f0a006c059003e2a6455b872f156219dc362800d130e1b8c03e807f0d26010401f89af008625a4c1a830707f61bec47088570c6e0116097929906a643e2021c00d00f2010c03e82a706120884192920e807f016400f8a99156e1cbc55886770d8a00344c386e30082010c319836912d20e444e683090e92594200fc059008a1ba401f807b0db260d4b7e877f152a0c1c14b86c513ca0f8400f8aa50ce2583c9f7401f80f600fc10389a90db25bf414b89e514620cac02283e100b22a5439b861f0efe1b1435c8287306a0c1c374876d003e4f1c487890d05be50bc3ab851d1499007e03d803f0db25bf435c800d003e1d043a694ab089a293203dc03f12c6011403d803f06121dfa03dc207007e26a401f8963007e01ec03c800d00fa0c94021822124120f444f2862b125d01ee02c8a94807f081c02c8045001a01ec03c803f008601f417483a705de0c941788a8f12a22684184839324ca481c158903a85e3011439782f106d60c24beb893886d701f403d83a7007e010c4d2895d04420e4c90882af20550bc603c800d00fa0c9402293f5121a22d403d83a707c61d0cbef89a512ba0e4c29f42ef85d202ac02283e3040e1b64c1a96fd060e0a5c31a97df05dd0ba617882e90db2168a174c55f00fa01fc02c86930e86081c02286e9001a01e419289c505d200fc021872f0d8a19dc9079651208649d41a6836a8abf27141839835008a0c2449e42f180fa01fc02c86930e86081c0228041008618d42af8307061260d4178893f12721cbc33b83e10c3a5f8c1a6834f21d518d63a18059008a010401f8a8f13c2269430f872f07c20cacc5f890b26724e94515817d2ffe07242f28a5e8abf081c174807d00fe01643498743008a1ba4020872f0d8a19dcbef86fb2ca20f84470898b10ae04bc31b4207808a1ba402080430c66157c1b48391040e1d0c31a89c505d224f439786c50cee0c24b284635808a0f8c05589e1127e64141774207808601041b4855f0c660114374803f12c627244f2828911f20ff4103461d8656563229fc72f0086187490386310ec9011629f80448c670104021983507f60da229fc73d001a0104021864712de25cc0558984808b00344c0800d12ea00344b6800d00b225f436286e10e6e010401f804300fa01fc29f8937058e0c1c4c28693008a1d0c33b9651025f0d34097453f801a01644be8221008b003402c897d0d8a1cdc30f876d0082010c022807d00fe261434987430cee587c31b90eb246222c429f963a8c57010401f818f1ac9168e14b96fc8b1711f426a455f8e7a5152280c32908590e6e48788cf0a4d0bc602c89508447141429340618dc21bea02ec04b1cdd003602e855f00b2017428082230eda1d0c00689451282254439880611292147c17889390e7a63441cd83271cca1d7a178c00d128a01844a4851f044624f41c9858a80c31b5c01f80450916178426a405d8a02017402c8a9513f2016451080611342088c03d807900fa01fc4e082f107260a741f28aaf14ae147c2c5cb631a6d0186a7a82f080bb088c2d1858b00c218ac2f48633131a14dc02e46338e5e088c3a186cd00b2010401f804300fa01fc1b4839b0d260e4437086772c3e594415582ad20ad18ae11185a30b1601841118e651cae26941cdd4f5073501863978041008627b44c785e306d228ac03083911dc5162e2d1862b0b1626ca315c221068a168c03d807d074e01ec020804300fe16c473290e9243e0d3c90a45a3940a5e344d482212f1a26a42d183d113ca276c38e94bc8b4728c403d80410086011403f921b21ca15142d8921e8a03088c03c8041007e010c022807f0932168c319841f001a14044b189c90c5653d44f2877f06d20f7c31a8d7f0a32141c82e82b1245518d601f8043008a486c957904d07de38da315c41f00f60104021804500fa0e9c31a89a88a0300342d1841f00f60104021804500fa140449e81c3127e53d41d38939072643c49098353252914062d182230a0218aa31ac2212426439c1a7921a8c57107c02c803f008a01f403f86930c562712280c5a3083e0164111803f008a01f403f81c30a0253d44f086930c571b8433b86348a03168c20f8059044601ec01f804500fa) (q (ReplayFast.packedGroup 6 0x52f46ed8c6d05121b8c18482b5113216fc0c78b14856b1b341109449100e12c4724985f05692fbe110817d1812384c36b89691bb50ae66048bef0e6e187c69c832907261d2470897ff05712fbe33b8a5d289223f442b88e10d9a035cb3b8d27182233d436b848717622fba608c5070df21c043718307161e0fac6134c098f363944729867714ba512447e96771a39300654f83e716f62a7c1f38b7928021b3433b8a5d10ae512447088fd129e2fbe4b58c2697934fac12949fd90f261d4385854c85e327f41784b479db653dc9a2479b8f362d1c51c8a20968f2d1c55c8a20968f36645a3989914425f0c54d4bc397ae2fe4601989918092d265b78b4316f662645bc4b47b166283c5104b2bb052243a58cc5dd19bd203639c832b10192c1604494de91cb1b1c28388e4885b0cac2164adf82fa063c58a85c0958f55f466487391c091b9637286e118cd2ade239840d085d04662e8811902692ace1558ab291c7238c1ef83e318112ace071826705b60c4c9b296c48c330a4c30c4ab1b15e0cec1294aaf82165a9a554c03701d24e62552c1590b4a510c0974aa38e8617b43be470d8bca534234fc69f0d361c3254eca710bda52da54cca710bda631254ac5ed14e21e043c1889b2a612a4601c815b01da1e42123c26118221edc066800f0022091a09ec1130ab604f2544c3e12a852a063a78a71113617b43b685d70a3e16f434f86a30f0a31744854a718bda24446bd953b0efd296ebde8b3e944f361c6448a5d176d27f617184ed313e16024eacd7f16710dde2ca83769387028406349a3853202f40c69462932b19849b0497fa6ea13f24b5c309302d251e3b78b468d2f00ec01b8697205a251c4ea83d11329255e2448412924b0e0440749158da61b049bf82a3158e00d243fd063206e1954836482388fe52a234bc037007640bc819855d201d18e601b803d0bb611fc3638697151912be1a089a086b32aa41ac8a5b153a00f4be18a891546587442b88e111624c843628677122a2884202803b0e861b84b4d892b0df60f841c88307124a27bc4bf435986b2289c2eb8a7086b3289c4b589a3095e2a2439b861f12ae1014195876f007600f401c851f30c621ec43a887f28921fa4411863906b21d6c55144af895e59e44fe44af92d6268c01b803d08fe270c257886710f22a045488739144d2a46c318a269503147c51349c38d8e2a724b5c037007a5e344fe8a7112d612ac2838a9c92d7289c28f8a712f1a27f443293f7137a2aa24abc9570db2289c4b5978d2b962a444fe8a810d962a224b5c957052e00dc01e8039134625ac4fe80c50bce59e4804905f2e06562a4b5c957144e147c39c986310fe208c01b803b12d6270c5444957806e00f44ab8a951346289c28f873930c621eca2488691c922a2439d89db13fa11fc36784ae952b255cbc689fd0d9e289c548c037007a5e344fe847f095e219c43c8a8d0e622a8a540c33926b9270e551803b0072270c54789a30e660ca45404a8f867201f4a424a8d8a3e618a545c35b28b60ada53ac1130305256616d895894cf0e04aa54a5f9ec20d4c3f987c5123100360068e7c949b00346c84a47801a3862521c00d240128de0068e3c946b0034a294497801a125a518c00d180109ce0068272945b0034c5441a3801a068a1abc00d06ad28ae0069672899300342644a21801a29d250dc00d282928560069880940b0034a6449ff801a60224fcc00d3029173600685cc93db0034a0f49e7801a57524f2c00d2f1d278e006969e93c30034a0649df801a52ca4eec00d2ce92746006969c939b00349ad49c9801a58524e3c00d2a892716006955e93830034a8949bf801a51c218fc00d063d26ce006946c935f0034a374323801a0c8a4d4c00d2841269600693ca934300349f9448d801a12324cdc00d26e5265e006937c931f00349b54035801a00d2046c00d0119263615782ab2061262e61783e307c2338a4c3c94f125a23d2483c00d08ea241a118c08b09825c7c1188432930b1b3459548fb809e23ea3dcc3830f711c1e1338706862b039c18a49838672383a4c0c7291a4925f601d8c3692eb17f47b749738bda32ca4b8c6cd1f29157e2ec855e92df1cd46e0496d8d962fba4b5c6cb1b6524be1e8892e92d31b2cc0f491982a624624b1c10d2d4d257e22997568c8f1cf4323495d81ee3b7a005c2b1001520962fd882492b30384b7144198a5a10624a9c73d29b9254639e970492931cf4b0c43718e7a0dc21b6c73d06d9002602580088c831cf4320449d8d5212724a2c73d145916ae39a85aa92871cbcb25480188b220023aec7450eb9250636989be927f1d2cc2c493d8d663e8249dc7332fa924e6b5793788cff399433f49378e5e5952497c7372d7924b639996348de31dbc378492b8e5e587a493c7332fad00160ac800492473744056491d801a11e4141942092375f34305942c9233042c09448fb81de3f5247cc31b13dd23b6028805709f624d447685ff1246247402b8051092213f449686eb124e31c448688b512360b9449848ed80a2015c41581890eed22de99a945f2c3920be9ef8926831301cc02b805300ee1c5c38d818890571ab435884fc9053151c08581532bed206681291ef09424772408c0ab12311fb630691f08f7f236cb218a608f730b5c1308c108f5f15c4a7147a3a85204b23cfc79f1cca) (ReplayFast.packedGroup 6 0x34d436882a0803f0a8c00f8c788547007c3cd833f07ce59f40ce87730f4e162465c8cc30ede11fc2ec8cd50d8e141c2af8caf122a1c8c1518796922b52f4a6683c9182a2e6c0be891e85470a1c35c8297053a0a8c5cd8c15145a0c243718cd130ae1bf23d3c49907ce1e6c3d394f5106653eca6185d502fa30147298c090efe25ec63647a7803e335a3b9c01f0ee6162466b47738b121d2419f83e7003e1e6c65c8cc3192e1dbc65295610a3e39943b98ccb122a52f460a87a719a924563cd801f19721dbc193875f19a91dce3cd801f197232942eb851f07ce0674b3e89b1091a1b5c3b780d70e761dcc48a8cd1276e188419383ac833b0d040ce83c88f4f19dc5d286c50ebe23f419388cf299a25ac5cd47739362123406b873b0dd624522c4c33f07d70f9c2cd433f867e2ccc5bc83eb29ea1e9c3ba877318460cfc3cd85891692366203ec3392fd201f453b4589951e1b1c6cc8507126a31b46028b151c261b8c184858911b524d628386c70abe2d0c49a8b510eba28143ab8b748f4f007c57c978318460cfc19c88332b92572c1f986b30d8662bc1e6821f02fa1e9c73889691c211e9e19c83cd02fa53d423f87a70b7230246368c050bb2247a3d3c33929ea11fc3b787490f4e0ce41e6817d29ea11fc2ec85071786247c63298991895308e3cd8b5c94ef06d44a947a79cb631845f986770c3e1b8c14482b50f4d24063988a7687d7007c57c433f803e179c4ed83eb2f1a5e0c38e8b9b194a335c6658cd5297a1b247328749174a19dc60a88fd119e25aa15ac72f10ae22d431b8765043e64ba00fc2b50e76276c19f83e71202007c5874939a572512a480c33f07ce30446ed8e13056a1dfc19f83e518da1b8c363879b0b720f9c58a8e5307ea5e0c2ea851f11b6240444c80af119e2fbc37e83091809007e19f83e716661e6c15a833f07ca0f9c1f98c111b325e0c2ea83930e660ca45ae86d10e76007c2f58b4315ca2d445bc889d05422dd200fc7490da21cec00f82a11272147ca258873115124e67088c4b3006383200fc5a70bfe3e8c954801f0b2a37a2150c6eb31964fb4a9680330542084434389390c9d30466cc8b330a0e2de2604c5b90efe141c6ed4bef852e39d256fcd3919ea141c693497b88fe247a432cb050a32083408184008fd70c24636450f87261d243b3433f856a3664bc185d50e761b443cd85e7067e143c14b931b299a4ed40be81b7064e1c8c73a82cf060e0c6c59983452ac21b4439d87eb077a19bc4328d051c26384462583930e921b1c8ce48658a3e4a7c44c8897119e21943bf8d392a0e21ca432c6c70a0e1c023f5c76f068a558420a864307622d0c28f929f112e21e42a485951a7653f473c450f9b320d14ab0967d2ffa6014c0884150816009c3f5847f0a1e2f5c6828e131c221b3c1c9855f0a0e37a44bd84a88a1f10543f5847f0ede36641a295610a3e143c2ca8c050efe34ec3678507065212a4433886529fa4fdc73c8adf280228d2287c51f08fe5d3420a9561282215242f4887527ee170c0be83cb0d72143a3f5c3452ac233d46d28ddb07261d2428f8e652b01143eb029776867f36647298e511b7a37d436385070eba3934534834516ba4ed40c797bd14690ad62878e070a1e1fac6e78e73056a2a6c36c82971cb6355c738833f0682141c363875d138e39b23f5c3eb0569143e15a850f07d61fac6ed4b6f815e0c1c73a47eb8f36394c23f86d9052e384c2ed982711324a7c46d817d1afe4c6c1f38b148a1f187c15a879b1b320fac28787eb1b7a36946ec876f0a3e19dc4c347eb8e920ca439b861f0db20a5c5b78e511c221dbc23f85d90a3e609c3f54b6f8d961d241c986772cee24ac28388fd043e233cc4d93d88a1f34746828d3919ea147c73285d731290fae2f393fb07ea5e0215ac79b056a0fac2878e471ca608843cd8e470e6e17542f38e3f1bea36f42ca8a6d12ea512438588fd1a3a1cdc995450f87d60ad42ea8b6f06522fbc739873307261d242f38e5b1c0e373c2ca86cf1aae0cfc73885070abe1d9c3ae8e2d11ee39b428794c731952fbe39b861f16de1dbc5f7851f181239941c987493245302615a85d50e6e0fac11086cd17de366458e85e71bb52c7628f847f083e29b458e89751172181c600c86b09512fbe5b78e1307d6187c3b78bef125a22c46fe8a5c97df0fac5b78e130a4a37a45f788fd2cee38425b7cb6f0a3e34125f7d44914ba19bca96924a96df34141f582b51a5e088469d87390baa39944ba85e719e925d620f947714d90ad615a83eb97f21e6c5f4876f0c3e3014601867717ae147c4c38baa85731dbca5242b5856a39cc15c8dcf12ea05f43cd8e4708fe39c472d855f0bb2141c716891f18ca0f94a5e967d0e3a1c8c3bb86b107d6176423f85c127ee2294a258e0687d72a6c2f48b6f27fa0fac0d086351389247e364876f05121b8c18486fd11be4f8448f88d292eb39c43cd8e4728022a7c6328d2f06120e4c1f983f51cb6176493442b99ce61ccc73886c90f36391c36b87771c0e366438d871d0a3e39942eb94bd18ca1b8c184897505722a7c69783f307ea0e4c93449759132225c46788790dfa1524282841511290ae60be8e470bae147c2e185bf08fa17aca0e8b6f12ea34bc44e8e6c856b1e6c1108c0102fa30243b782b90efe16e45f787771c261c7428f89690bae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7cbc185d5046a02bc5f783f5263605f4a75831d0da20a5c16795b10b4e1cec6bf8649076a0f2470d8a4f14410ed63a1969b1cca2434959929b30ea494c8a38329869e299a11ac73b0da208d46bf840b2d363994487890d2836083443c88b5076a33a41c98c8e846b5fd49e3890f16722c94106c8cf10d2141cb178853095506a618e97830baa1cec368801f041a0f6c1f382350352275437083292fea4f1c48788cf093a2c9446786e10d8e141c2fc86fd0a760c24560453b8a9e30fa24ecbd51b4614ec62443298652102e5a783c9983e141c59843298dc21cec36887432d363994398890f121a506c4fe8807119e21e445a8873076a4f94387866f2786087c1948c8f18162e34363849d26490ca61c9834f1742154c60d41a98baa0ea43bf8b0b0e8606a4456890d10f222d459f83b51202308c65542a19afe37ea122c94f048a32fa0d4c1a9137509164a793e5194108d618e873b0da20a8410683e707b60c74bc185d5003e1b9411a83c307925fd49e2890f121a4e8446788270816197c12297bf179a31046fc867512d5091637297f5278a243c9d0840b12164f844868827119e05f42ea8329173a17b412243298dca153c31e8b9f17160ca45e8465f9616581c6508329188d18f62a786c912d60c2433a86fd0a0e367a205c77f17aa340c62498691c150f260be86e50e76189c6bf864907924e8448793c50e82611c31e43c982fa35fc324819b1afe102c1e446498a3e2a721e4c3c91b71102e6bf86e5153218f49e2890d116a102c4808649184632d2324c2e516ad102e68d877f30d631521e4cc351b7633ac44e8db6848b2e745cd85c10b7e11fc3898da31866339c1228d9e846b1cec368820d07ee57f4bfe9811300e00c4043971f177d083610683c90da21cecb3e98070816601404185192ffa0c741e5974d040a020c49e420d8da21cecb3e981100625ff4c0294bf2e9a0c74bc1819b0362063c2059807046a1924643886508020834bad873f02d6526c653865e99532ddc53b87331a41329e3ab8586990f52fcba695e1107656b432f875717e1197e2ff9778896f35ec99a8b7688175b9420097b70506192218ec40b07ca59f414e97830e761b44313865f2ffa601425b831c8cbf189caff440b87ca59f498f829d2f0606dc205831b17dd102e39d86d10c4e5ff4c02981108160c7636086ed0cbe0c74c034bb1860e02bc5f7431d863a4f021c3c5ed2a2a2a8a194c329048b0e4c1228386946b1bac1e389c70e4661ba1e4c3c9079628d439186b930dd28d6a00931b146912be1f294bd176259f425745f988fe1b842fc8aa2848f0b641234c81894a15045924c758e52311620989e2947b1a7ca85493188de1462315c0e1214d153e3158c430a9e24c46249335121e244446787992f06178461985072c5e28f43378675187a54b4622462b8bca4d0461e874d18e2243445a862a8a9f17549a08c3d0e9a31c448688b50a9e310c315c62b189124c62f685ef187e2b5cc948c3c8bf3141c48785f78d8e233c43484a910a61be2246c48d26fd05d60ba81030ef5152e393854a899353fc9fa436b8ede141c23f86fd11be4f842fc88d2834f24c42f485ef264e13245a781a70a5617dc5b993ef07b60dac5bb4a4d80a22932633c46f2bc1318622a973898bb5f3c26b843898af00e4b6f4c3780960c0c06580010f2130be3218215156e1caa176c21105da01542398643270a19f4246972c9857046cbfc431581de128c18a87dd0fbe1f2ca1195992d710dde398837698472c2c1c9877e9077021c41d4c1f8b1e31c42f793429833163c63885ef19791e6e3778c568ee71dcc3cd4c17a3b212948104c15a11a464416c91a297972f645e54c09811614625f0d22320b20ab493b4bcb97962f825eccc090bda17bc5ec4c0997d217ac5ef4c078e9e1d2c3a68d0c97f30f741f08cf48f371e6c5dc4b679ad617ac6bb40f781ee02325a9caf916a62d9a5fbc4870dd613f25a4c3e116912fd6452861697d70ca43a7950a84f3015413c808c97c70b8cc698432971f1474c258b8e97b71cd41474bcf83c217fa5a8c98d16a12f2e2f88bda97871ac4356805100ae140a5e0cbc10bda17bc6534bc1996217c46544bb3998632e42f58cae974f1cd439c8cca96a7637c5a9441188220aac15890408823104481a4b9d99f237bc5e58df130d230fa5cdd7d10b82326a5c9c7350c6d2e0e64383df18e92dfe1588b7d8c6216225bac08501160c925aecb0b07c62b825a8d21d055a413a5a4c3df18312d16156905096670364b4a405b994a2f5c02d8d5c95f32be45ae85eb16a12be62f785ed16892b3e0eb81c08d6f0d4c35b4a7795ce0f8c567479b96fe0f8c5ce47738ee61e6a502ca051b02349c1ee8c60940b281461583e319b528161f083df183d26c64aa8afa92f7301c5be83d1182d25a61ef8ae492ab0f841ee8b0e870f1d3c1c349358ce24eea48fc03305492456229972e8f4f0bdc26e86c08f372eac1ee8b828ee70f841ef8b7c8b132fe44aa8ba717d62fd45fb86e101562ecc5108be30bda2a8c486890b116a4f842c48bc111b62f3a2c4cbf90e9e5e345c98bcf0726240224bc33b046d1256136965e867f125424b42a38ce2297200fc01f0546341200fc2a30f36347469d851f0546007ca7a8d390e7a276c67a8adf002e39942ec86c70abe62543ae8d111a5e) (ReplayFast.packedGroup 6 0x63c0cd85fe9d370aac15790149d3305546b24e91ab62096c19d98ae9d1b3a348f744cb97ee132a747c27b076d3a3681091d90f524232743c03927353a163708c071d07583437e497f8d8a1b242c443b7876e08f2265c4872bae25fc2654dd39ba637325bed1fd23c212948144b57a02e45e48cf919b16fe46aa115c22b0c9d1e9e5be858881531e9c05446ff96ae1bfa251c4a3093e4072740c3632cd939fe1b0827f2b65247e66294e88b5305e42d442918a160a4225cc4b9123e10ba5dfc21704a52d5e0768b5697632efc5d84e7d84c649421a1d5cd09f9086eb49834304360bfa707c26d29d1343691b8e0f220918760488b088b4718742d18d0d24f539be27982eb0cd90ace14582b29ccf055c1234b63813e031a02ecbb100b928de51b85c916c5125e025914e876f125c1b6419dacfa06741db4497892e0da2686c2dd248531164f1836c97a31d1c3a487451a19091e1c0824696c706642e38c450e5527f60258b6280bb2f444fe805d0a8e47848cf86f723b11c4e3898cd10f4134de0b68aea99bf337c69b920704d649aa4fec9fd23dd397e14180f68c3b18742d14e59ad5a32ea726c4872fdd38f635786bd059d372615d82c30d812f0635786bd059923a635698ec87e31ccc47483f08ed719dc33a8dc88cbf2f0432f47698ed21c0c3b54e398c3e18847364e378d8a0d9639796591749006e1b2801b03550b167f68f5b16fe3a7a15ec2c5057938c618086bf09f9389e57b8b2107a22b2a70cc15b29d12ace1a98ab287f30fe486890d5069a435a707c3512549303e60783090b1219dc5cc4c0f981e19dc6094e0b864210025b1c04f16c5197e32f90c902ae43525fec67717f937f612e82590e25337e69b8cde9bc7505c99e85889ba302b41638e8f1ef63e2c5bf8f4c9b1f363c5b6867516d13316662826904e248fa6e0c37d0706491a6d9c37d101d363e33b8d8e9b2326cc041823c9b0705540b091389acb025c584462b80ca03bc070862b214642b484b907720de0d4c0214c35836630d24fed1a70dee47f21e2c3812e1101765e883c5271a27f402e4cd1809633425dfc0ed177d18ae077862a97a32f4486d4bb197622efa61ac3f918692f060ad8bc09aaf0554a1381f89a73099c136917a976303c45d84d3784de099c1368cdb24313496692928308a64a1a692c45f08b249fa66fcc2319b70974b488712984709a4138920e96bf2cb42838b5e97a3434c37b90e293fb14144fe86f717a11946611865080bb0f1402e912299a3013c0269130999732fc8dd826b22f5331690b826b255932fe1348271231532ce0258cb2997b42041a690889973015413a808c87f30fe41a7835122f930d646590d5069a434231ec25d186a18f25cdd16b251243bc9378b9b24ed195632a843c8a7714ec2c34cb3809241ca658c0392db932be1388ad4807f60e401f84fc99570244be6465f82ba056c0a9911a8c7b197c31e4c8788b6109207bc05101ed31f600d80c6986b01540464c23a8565f1a60dc22f07460da237fc6ff210a037c80b4c0b9816306c07580e51ffd306e81080df2119302e07380ef01c2400a5e8d1a323564464231805c978305840aa90ca81e70144079808c977f55c4ab5909c9703056c5c081f88e031c04c55928c8e03184c307928a8dff039c07090008d2b1c0434a86fe93ff0cec19e89e313fe104a5d9c4810a31041e02884ef09e63112069c0d3020d0e8613683a0967b056c59e43a182ba57e41d04bb181c642325d0c4c12e492e7616d80ce9737057c1e44b8d971a1844309930c971b4c24307930496fb19dc3388bfc96c7012483a42ad855a2df25abc0e301d23ffa5a5d8c10fb92cf60af815322492c26a4980ca95db05540b190cc95d7046c0a54ad588ca5be254ec0ff0a31299e0ec93d0946b15ec0a749fda1c6017489549bb97822eca2d7c16d0b5d26061a78ebc915b0f7c1f08c1c913b1abc35d84d090cb03ac3c8942b2e7d21160e88c5e900f1cf41b0872a8c8b191421947d3857e60b2389c7130fa609bc13092488fa71c4c920826524d51c4e131827104da491232fc26504e2463a31ed19704c646ea2fcd19504c646da2c0d5c7018d154eae9868c8a9f0584733453b83b6160221ec55d2e22454421e449d85d6102e13a825287a731f465783e118150f26c3283ab0f8e21141e9404382a60df43e98042876f53e401a41a7af06179c0d3431d93aa17b458a98cb15b62cdc581889d16ad08d693083812551083650888ef143106a628f8b62834f5f0c00f81a92772069c150831d16ba2c2c57a8b3f15022d620d3c1a7041a007cbc185d5063a06a411a83b70e761b4457e8aeb16620e4cb4d8e6528362432106c01f0da21cec18e83c90469069e00f97830baa0c740d48235076e1b8439d86d1079235fc106890f0f065a6c0d38b14841b007c37097830baa233c1068bb10a510f2657f8ad715da2d041c9893b0e66600c33781f116790ede1ed83b52cfa53341a083b715fe0f8c56b43b78d8e2ddc6bf8e650a0e337c3ae83b70bd20f8c4c0844d161108d60d48297063a5e0c2ea86d1003e08d41ed8b77299a0d041da83c916721e7c59a85ef19bd0f26363967d1afe141c60f875d146a2d2a1dacafd07c62b5211ac1a92f06175400f8235015e2fbc18383c907f60ed21e4c6e12fea4f1c48788cf167214a459243b58352)) (q (ReplayFast.packedGroup 6 0x140ca038e3319013a46ae4969508021acc0ca8fdb0396579c1af9783315a393c10e8e910e7a277c2f484df146e1984640d78319021dcc7db906725920ac491c4fb79d563d2e7a58ad69ee30c246254f4b96ba0ed44b48e570bba33f2640cc8120b64b549738b7f2449393e24885cd13a2171c7f74a5f8922297c2e5871b29a129de53b86090c02474a53bd2e30c0a474252fc1950412100422796a90922171c27284df0826274414a86d90d81113e0e595e7058d0f1653b88e318f10be68a392532566440452f922484132c140ca814913be3f5c7ec834507da3f6c22784e701f2138c72782f90b9a24c4af483f304125ee41e28e3395ae17bc59a8b01169d0f1666883c51ee23d2c3079311255621fc65743c5a3ee4aa4834930f22b64bf49308e9d1e9600dc1e2444f93be0fb437784911c665fcc2e6850307ea0a6c2348fb7089d38ce26f89df1fae0fb437781951fb21cf41f983f52f065724c5686b3146e38cc17f487f806e21fc1ac4caf82ca32ba7edc0ff16c5349669282d91d85313e7ed85950b1e313a7edcc490b2630f2479cbdd11ce581c3bf95350b2a23cc6f04fd9960a3e4409a8a9d03953f5e2488f4d871a30264ef83ec95b31b943c143a7960a1cfc60483a695932dd4af041d58dca5e0c3c1890f119e2b0c0ea91bd2566183c95a41d59c4e164c0ea4ac3969a2b645618d8f12d507560ea92e6923f183c0b1891e905b46d41a69184873f42641a690a48417183c10591eb000a44aa105c39f222e448488d911504160594b84439f88ca05640029399236220b41cf41d59b1e07545648cc79b0a1dfc7a68cc683ab3b6c0ea84051cae1e9c1e88cce9fab1e7c9854fcf88de11a4209433fb15e5894394833f0ba1028636080a11f353f2e61692dd0c2247423acd48f0eb256ec7c34fb784a20bfa7d9cea909e6112417f825113a13e961f684009f4741a4979923b16fe4c3a7d0c17127120e8c09a4f9983220fb2631d0532f8e42aa616d2e325be184c8e9424f892213f42228449011a274414d824e984331946108c2d0156318a640d2b320964ad464092ae9f2f187c3b8832b304239227b8cf9723f5180e3018f709f2f18048ef8c81204d3e562c08a9d00523e427c9d12723ce15748fa442d8ee210b27c4c58f272d23be37088ee9f03141c2ee8c1e9edf3dbc7c04f6d9eda3e22560d1d525ca183c9744abf9582162498a8abe9f2302140448135136530469c78de90b26163c709453f982214fc8934f89a592471c30492ce9f034b248e3861325853dc67b88f810c12182c9804f71a3ea47ec30391ee8fdb469c15591868c07180c3f64f6d9ee23db27b7cf6f0c1e18449604f87832a0d9c0e54f85852a00d27c0d3070c264c2a3f6cf810fda47da301c6010c0a180c8f64f818c1e18449814d6581c2359274ccf7b22ea430474c91589eff05545844f7b82c6184c8b88d65217d3dc6300860523893dbe8e2860d23853db68e4860f25953dae7c88e109ecf2c7c0558b0a95af2dec5918b0f03862d0a188c73d0a560c42569c0ab03863842568cad715a2070c5694f61966217745a04f5b9a8202ac6754bf998762fe46a64f5987ce07ba7aacf551be617646d14f558bae17746dd4a3d8bda175c51e4f4dac564ceca9d4a3d8a3e28f2761cec308be114c85d458181fe16027a5c0ed01ce41027a3cf47234e03a48124f4781da039c81f4f4583f237140b090f69e7b05ccc5a424f849e0bfa79bc0ad08be114c7f249f7943e29bc20f89f69e4f08bc0464f1b85fe0fb227dc05100ae13ea570cb1f07c22b826dbcdb7083e390278ccea111493c562f68b589e0b02b420a94411e923fb475397691e093b8e89390df230e3b8c8db4f13a23e47348e591d310524362785c37d06053c26863974120d925a64b483e315a5317622a813a93ff115462e431193fe0c42781c5b9002e366a48dc09712353c06201845308753be630581fa8fa3216421d443791e210dc3e84dd78fbe375a77bc1132d713bd6c1b89d09d5b03840fd491b81de246a3d9c15b0f653a46a708e908c93175c324496987ba25a209ec163027925ae364896a84bf097caca40a7814e3ab272cce590175308e1368c2295db056c5764ef188de5dc2523c25f2f4d122624498ea891f01445234419891e106216fc6e305bd28560178a14945b17f4876481580762052284c6c70a111d7e397875e903b1dbc40e439d84d20e723d9c0e70f65279e3ab8a2c83471d5c0d146bf8d7e279a776d123048e4642774c04f009242e2771c3511d793b8607680ef2515125e02784969a1b34348828ebd22a93b7ead893ec97671b5c5d94ed38b7239846cc431381c6033ca1b831299bf1bfc81f90a10c3a469a66dccdb19bd3b462fe84fa9d9b2fa42eb8bd69d8f1f746e24ec5a0325d048434ec3a16a11648594ec182165c4a75dc61129893ade848974120493ad635f821d134138c63778e309d67038407690a09d6353dc31b4bcb97962f645f94eafa42e4a8495592ad0c62374a160d1fb0582374a69ccd3922f209a48cc4ead85ea4e0a755c98b1d5636541ee8d3a9d57262c6364ea9a96a5ee4719d3852c49374ea0e95791c66396a3b5c76b1ba53a8e0558d149d3f4f1c9e680609d3b05840aa913e9033128c40c4c178d5a1acc17e44a38946305a608c16102aa44f25afcc1116be141c72b8b308337) (q (ReplayFast.packedGroup 6 0xfcc0ca94d32f06630c36b871709a61334b4480f90dde09ccbd180a70cda1a241b282c281f3034c07c970117ee13120cad7830186180c7b78195032206642e3805d07e6034c1fd85c913be0754377838d05860bccae483a30eb25a5460b95bb270a3e1c330821b0b9e162433b8ba9180a0f7c5db43058efe581cc538edb0f620f446c241d587e6034c0c886030bd23dbc4ef80f903aa0aee3b982bb15ad0bce39f80c7076e26ca15dceab096e25a4370890f130a0bca0eac3912b962b5c7558969195219dc179405daf06075402e80c30c0606442e489df05761b5c3bc8f1c85770fd406994d303223dbc07c8b750842630c36b97b304363aac3b983c518a219d41e8840483ab017406186030322171c0cc819513be10040ea86d306ae0fb414d827283ab1004061805d0c06171c2e4819903aa1b5c13984cd05ee3e7a02ed78300b9094628383b480bb030c02e83f50322277c15d831b05860c1446b831f15ae25fc0c886ef060e180c2e485e90dc2131412884451cde3aa43a0866f2c1e5012182c19107ea180c262831b0dde17240ca8f912f660944279838884a31bbcbd1844913a20a6c128830485870ee45bc42bb81a6180c2e48191032a03e415d95cb16ea0b0a15dc0d301f20aec09a808905875ecc10d8eab0cee30844d8895512d22c8a15dc0f9039627e416182bb0d821bac262c68906cb363c10d40f995c22de2069cfcb185a183430791ce80bb5e0c02e81b308020f6c0618603032217240ca85e91ede277c0ea80d3071a0edcae481330d661b0c29980f90f3e093e08382af0989041e83290230c22419a07cc73d0c0617241c686ef0b8e06642f4858917ba03e433796370d12093c2798107146e62bc3a0821f0a2e0d945e2841f17a903e630185c9071a1bbc7d980f88a671dfc585864b1ed654ec055821f121e35246c293b31ab10ede7b78f91026a10cc0438693047a192c32685210a660eda326c6030bd216245ee8e271cae19dc5e38b8d16f9192e3bf8b0b1ed602ac5da8d672a6a14822e7c5210a661c048d1860d1b1914ce4c686131d35145e2c4851717be30142c989368a2f1e044879449119e5874b178bc4898b1c048d240f997ba03e21dbc70116ad03e63d380f8848b39d416395cb052a294a10dcb8d23e647f430691f883ab10040c88c0880bb01741b495cb076e020c4d9405d8186180c0e5840107b606442e4819513be0914add89b31b220204a998f990dde5e8c10d805d08923bd202ec0850866020c34986030bd2075402e8d8f171907560ea96070efe24243398cc7314d091606184010c0606442e48f4c83ab581c3bf8dd91ce224a470840f9971a47e2061c0f9268e030c1fd80f90a6e075407c82450916145401997830dae10bc26a424593be03e406184df0b8e27442448e4f082a0912248cae512aa2c8a122c4e509be1414bda81910bd20c1cc6187170cca091456b820907733d9c3bf4245884253c41228ad71d562d74372896914f20bce4d88c20848b2b5c2f48c0715b2243c48688cf116a09146c78694848b581c3bf8b0b15a6091476d8d8483ab030c0cc819101f2277cb5481b31c9e00cc6228537098a0314b54850509ca137cae3829b0426085cbca864b0cd203142f4830707ea075456b8b5d041325fc74241d58bd2075456b40c381f214dc07c80c30916082436b84d48413137c27280f90a2e145406182090916141425f86c1039606547d089df08020bcc20083db082a06440e597f72f061084c6197030e2e1cb44a896db0cda1e7c1dc85330a422b2c5e884908a43148481e82b1241514ce94b924d07024502290c2af055640ca248c589126e2b4c5da43b9961625fc1dc8d331a5a104636f8b4687732f4449b858919ba34bc1dc8c72818703e4061853685fb442c985915b25e620a497e421da556443497b85452e61030e07c81b32d5208240cc819113be17a427284df0a2a393cae3829b1f36085c06180871f4a0e4453e83f32f06630c349872d0cd2087217cd25924c6496c901840315b90bae17580ed01c2427a175d1a501c6423a0a4d25908be498a061c191018606cc0ca814913be3e941c883f30ef619a4c61872d043b1e7c10e8eab17a21d9c47a932115ae4cd47b3421da4f2489417c82ab256508260ca93f92fe203144a0829508de072c163851714a604cc79340f9a69a1244582850501f207140e385cf0ba20464b548a9d01fe139427384df0e42022c23b8665043a0bacc16802b07f60822175c2c3134908762e885cf0bd2071c0e289df2b96031c4e1802b0a661c6c10495e707e61934b4a879f15ae1b94603877d121e243448888cf10f21e645618615157e3edc7b0927915a20c247b34209867e5e0c11b40f984122c140ca81490922277c10e84e709d203e427185cd0b9624c4af4851929361c6c22882fd07f60bac18d8cd11fb638cc3cf92a923ee4c3c979906904e2058401e852085fb0a6c7b682fd04221934a8e8fdb1c6610445ee8fa294bf462487091ff0d6e477a10ec209160a065452f95e118ce0fec0458e4f043a3f64564833b0dde0a6cc57821106090876248831b052a08741088ab1026a072c16186c10dd6096210ec29509225fb409a81cb057e0b0c10e86c10e5213942e54a5f8412065424889df0802297c7ec8fdb03965e0cae4835f2bce62b435686b32d2a393c10e879f1d22) (ReplayFast.packedGroup 6 0x46cc84689151dd902fe84791ed0dee1bfa047d783105657243bb8717011e56c403d80bf0dd6096412d808710c902fe41584fd090e270c04181950cca0962047c119189e0e9a03dd79b0685003e02e829b038a5a0c0e396a909ce137c2ff81eb07e601ec00788d680f717fc27381eb07d20f9c0e384e509b6137c2f49783057a0284175807b084262bc54e8f550676022c12983b880f7071cb5482eb086234e40f583e907ce0f6c4fe81c52f06023c24c89db017e1454ae38717054a00bc10b8135074e19b40438c11189e1a4456c890f2742230c479807b0416168c88c91a11032467a03dc07b07060e0416c9118811f5aa421880ff153a031caf4808b08a200ac0478253074e19a429c85a3223246848d5918d22c6044c32a45a381c6420484a90890556232a29ccd3913fa082c1c180cb0f6e1c4cbd5852182ca446a218c03d007645fa1c1d07321060e0484340a181421acc9bb95dd005610c2175c1eb07d20f9c4fe81c701fe0bac21098af2c4a2a74af4833b0116114433282551bfa0e0a175c60f05d627f40e396a9038a113c4ed80bf0a2a571c38b82a5005e085c09a866d0e7e021c0a886911bfa00ec0fc83830eb21f747618149285655b2227c0ff13861acc7ca42bd93fa071c07f80c529a21b6415e8f55153a57a438b86c10116114433286191bfa0e0c1dcc3a70b2619fc2ca85d91b2d0e9e17591a5211e46d48928e6723250e0e30782eb0e7e00eca7482f982c2055489d429b80ba139c27284df0bfe5e0c0be819b179e076c0c6818b08020be414d81b3089e3a04c4695c916660e0c8e991c70fda1dca1c1cf470706058c66f83a718222f741dc85390612081c6ac43a79e8e0e0c0b181f919be1f74a1583a70a422e7483d452182c607e43ee8d570606157485c43a7a44e4b6c4af91488707419c8ac90c101223dfa14dc401039610dcb5489310842276cae380c50e36255c01a82170536168c4bd8c4f07064b8a17cc05d179e10042ff818b031a076c0cd84e709ca137c17c8171074e108409a43a783662f3c20085ff033605f42739783074e572cae48363315a3d5459985211822165462785931a9e14e467b45218f521dcc290921f168a49c24afc267000925065f28be71cae2fa23d4d05b215e1ea496a48cb8f4e0c1217cc4012f06072cb548931093210844ed85152b8e031438b871b2fc259b43328957006a085c14d82f91e261dcc755895512be232c88e91c1128246fa4afc2ab23564694182859527012556868917f230244544a0cb3d1d810be6ab389fd0c1e2bb417581f90fba1f7c3f1942b109e0be44a0939904c2099494849419d863494067493181fe2d8cae583a6924b03844928f7b012e45d2492c0e116123dec0b092a68d4f184430790bd22de4a8c07086a6922b46cc0b291ec92135a0c0e246e58dca4302007c3c5001d235e8b391f5224e3e4c8f391dd0226257c8a8812e90cb00bc09a4829a3ee44a48f491df103315742a097168f633a7430780ed03f24aa48ad930f25fa48ec3f184592b891eae01e94e88f0303bc4074383a2b20e0c92f4701869a32ba123c53f1d32459c8f791f5224e46dc848846104da091cab791950f6e56c4bd5803b230d046607c81190c22183484782d92325003e75981f90fba50ac3e58701161255bc007917522da5c448884759a5024a1448a91348e7f44b490a9203124a45a2380d07f218241ec85c81132e211bfe1759165234a0c64a1b956e898b076c2ff43b78a7e0edc8f790251d6e47d48488cb3236e118401b881910ca09c426246e5a17e184c8484695abca2d9a339c51707e60fd429f8533055e2f641d091fa8c9b4a3c30791a88c975d042fcd0930c1e430a2e7c16b15d5172694782ab24750bf62e38a5f05f9171e302860f05f910de87e90ab2592471c95f914301c2115c2ae843687374014808839b01c20c0c9b745638c22183c91a4533a5264a3430491a68a2f41ac83386092049134e813860f20d1131613485f904360bb48c3444982aa07e2222c2db16950f160b1815522b10ee637f8cdf03f21f74a158c63019e0abc80343b78a7e302c0fc87dd28560edc3099155217e3c2c95243b7820e5cfc86043b5a54e44245579158871346e48fb912923d219f42ae838923110e863d5951a8737411c82d837d20210e261a683d286cb408cba0908e86af039c070900685ff4a4c98592ab221a4bdc1a7854507410bce1f093a4857729dc56042739ed61dfa07cc7012ac603e48d141d5965635ea08ccc150e02183c92e82d9217903e630691a481870e6c6bd405d93be030c3018f6f00ba07140e3934701f20fec1f980d3023256ec0ea968303d50756bc185e926621c6c3bb969505760b0a08cc1712f06572c32d95cd023103e602e93472f06071c0e280c30c0617a47b789df01f210040ea95bb305a00acaac833f273a07ac56b82c30f3e389c72b8b3b16322cb20ead33329a103e602e81c70186277c9a480f8832b021450940f987ea4d1cbc193310e3653443bb95bb0d5a1acc415843501f2086ca038f1a81f34cc428d84ed07ea0f6c7b783ed05fe4e1419f80f903aa06542c482ab0e021e7c9af41d58c0617a43cf8b5f2469065633b8e2681f303e4608805b1bb239c4710841f245903e63bf86030bd21d0ca9d890d11061e7c2b18b4c80bb030c30189df032206642e485c700ba)))) (q (q (ReplayFast.packedGroup 6 0x3e0d986032d5203fc04f8f6d0802299c00781dd2936137427482f7071a1602007c00f15f2181430089ef236a43741d3834f2b620da44dd400f8cbe19342fc800901c6003c8fb91292372477c870826d08ba15045b0400f8c1e4aa4979910b0a8e0d3c5c040058cfa3a3a001c00f00060fec1fa805d0bfe5e0c00980050dca012400881eb038a071c492801501fa47bc8fa9167236e1ab435886d710560394230816502320b8cab78431230e1edc13487a08023004c1fa80d307f65e0c0ed819b03160edc0d98045013213ac27880110085026637280d31ede02647c98ee2813318ac04787dd0fbe50ac3e080cf076a0b4c3098eab0b263432009c3f52f06077c06a84f701b213bc54f81c71b922dd4add84b90dae1332002c00f07ea01742ff800500250056ae4939c800b003c00183fb07ea01742ff978303b6066c00284eb09e20044171804318160054308860f1b06026485e404381fa37245b140118dae6422002c18b07f60fd4bc1882b2b921ddc38e80050396132c09a8089010e10cc3498011002b3a34251860d06c900463078010800b062c1fa80d307f63dbc0d980fd000a011461a80150d122fdc4d98f5511f2010c1e94045857e3a3a00ac1b302f603f461a80152f460f4c755804391c6164c12c4015890e3ad4c0d847b19710016308860f217a454c951910301c2042c1a78d6c8007003c02e84e70bfe0fd4009978300ba17fc00784db09ca04141fa811909ce137c0028ee92f6a076c0cd818d03160fec29f8cc5002a02d402191f5238e42448e991b7204a037c001404383960fec1fa97832f6a00440228042816b1084c578c6718e9010e1ab8ee90d2e010c7ec404586ae3ba4bc197b511f20c84a6886d92b960b3c38b8135052a1994582825510fe010e24c891f08ca3c2200ac00f00ba17fc1fd818d0336076cbc184db09ca04141fa8119000a5ed427384df0a0a0c1c2f481b31b9260b421b89db0e2e199400a91f500864b8a00ac369182208241829535221e457c91f80451d790016007805d09ce17fc1fa8005002724240f5400580ba17fc0ed978300ba17fc00784db09ca04145e781192f6a139c26f8505060e17a40cd83fb002602d405f8149000a03e40d9810703aa005480d80df2111075684380df20310056033806506fa005406f901f205215743b0940b0bae386a00ad0951ffe420465e87610562567400a839c820f41cc06f900c81f35e0c18385052f6a02fc0e583f906d237242278c1113b61c5c332820917050016007805d0bfe0fecbc184df09b6139427397b5179e004c05a81490bd20c1c28280bf0336041408c89fd01f206cc08391ad223a470465f837d000905260ac8520823309ec33e8e23270a0c9410997c4820f332c08389fd0006446c8d890191d8a115c2ae80050ca217641ee8d5e800704641be8005000611948f54119a01a44ac88a80370e01041e84a908720e6422c1be8271000903e6bc197b5020a072c0bd96a91b923f6c74784210a2a30d4ab38cb9063e18f4471820a817f447c8eb91af239a1d842ae877f1c5638d437086c503a902d64fe908f238a474489291e523f246d422c815706fa09c400180df204606cc6e48e8f04b1000e1818c370f221edc0019568802727f4307801305f2010c85492bd259a4a5c0708b0908b209c400094e88087010c0d9801185f20e6c07382f9073600dc0fc80990fc2431485b80112149026630e839a808727f408281cb02f6197cb548dc91fb63a3c28a95671972023412e809901c241e483890a5073e010a04cc1f929d21f74761814928560b7406740138c1e451c85792e725b2055407083fb03f22c2494d87e10002004613895ce801f01740078011098a2422008c0f91ede17fcbc180110026077c0f484f301b2071454f840101a6196c04c916723ea3e4c1d582071a9d026677080990c26313c608923725f245541f1895e8133125c980915925f648e40aa84550076099ca74401381f22ec4372801301a60b6c06787b728561f7404791f5224e05643dc919501320dccae593848133461c3f682670625023e1e281f8802717fc5e783e907e6091a008c0f91ede17fcbc1808f07e6034c05a81df09e603640e28a9f0cb602fc008860d1822313c8c1912323c60f8c1f08267000a1574103830d1bc9004605f938b23da459489291e5230a03c41d5826705560f5c420883d108621243f887d7102e29d40c383190022004c04c809b11b2175c2db86f5044a10e41a58737127e357205fc61101da183c2b1916f22a60aac1d5815507ae351c0fc40b587e6034c07c8f6f2f062ec40f5818b023202d405f8d61043609bc083860d211a448c16d80cf062605643db82a70f724e148c8410784de423c8f682db019e1bdca4487ba817f041c306908d017e460a083d08f230a02fe16d826705560c4a05acbb101f2184430780bf217a06cc16d824f016a041a08ccbb107e6034c07c8f6f2f0620ac71895c90eee1c5c38d8367017e0a6cb368373054e0464627908f23260984189429b80f60a6c86e908f1566461214dc60d17ba0aac8c14259a1ba44948c283532a9502fe3088aed0c1e07e422290bc811f03e47b785ff2f0610044f78bcf03d207140e386a71966023c12c9407043656c45d88d39017e18348d99183122a00ec12dc34d15a902fe8c282ab017d09665d883a70c1a) (ReplayFast.packedGroup 6 0xb0617182c1260a117c97642e388c20b8a17bcca319ae322465b8ac7051e31da179c47505a10bae5c38b8b1732070c5c242e797f2281456f85071b260f7463542e388b6118c97a42c188ba119497742bf8e6228f2022c04516a21dca15dc2bb252d0af6304860723850aee87d8351243d0a9611086cd056d0a867508bf48537326c63f81c318dd096e6f781c31a2d09669628613239109563188684849f1ccc28742478eda1ba414493e6848b395c6da42399c223dc45eb423590de2432083c3e7020d08ae3628eb0844b18843738946843b1d443aa8d3483bf1d340ef42138eaa1402105c6ed0a95077e3a781de8413341c6ee81c31c3507d672981c31a3907ce6f980ab19f107b633b8e3683d7606c5f141df8e86343a0eec6df0cea196432b823f086a0eca0eacea31c89069619583f083373a5c6f3418d9b5e02ac67440d382fa034a0c5c8bd0df10526072886d2add046633b8a5c820f06940fa8a2a81f31cd405940d587ce53ea069ca8926760bca067c0e31ccd02feb5f85b8816b00e4a6c8962815302b420a889c814f2f0440382c681431c9c9d48370813f356c2c98d4e813302642ca858f1959026664c85931945023e5688ae2811311bca5f408188de603a02eccc9196e328c3df8c94808b4b8491192b120b22dfc969404388e609e2015c7d3057e00acbdb40158b26163c6d140139f9e577a001c36f000616e400b801500264d344ea4015800616e400b801500862a7c1f38b388087000c2dc8015003e1d0c3b689df002e5e0c0be8deb0542377cbdf8df70a4a4cd430f872f002219dc2e2890d078634844a288b1285e63dc64e401580063b4a009cddf1bfe17c46f540118e5e19dc37093351a42243c1c888cf2c521002007c6d50455002625f849a800701740018009001e071c30196a91eda5e0c0e280111ba6010c06286d900262a7400a860908d2235a021c04515f1004eb5492f101fe0314ae58b05153a57a409a808b261a00bc11c8631247100460e286031eda5e0c9858013096a010c5ee8421273a00440f781ed1eb20fd41f484e90a660284155923c80275aa497b845d038a03fcbc180c50db2572c5828a9d2bd2005409a808b08d24c448ae802f021208e497f9467087a1574714400f8012000c02e81c70c063db4bc181c5001e2be430286011ba6004c022cbd9008610849ce89bb1eb20f4434a4013ad52476c07f80c52b962c1454e95e9026a022c8fc802f047214c2007c1c50c065aa47b69783001e0fd4bda82bb153e01140218421273a50940f7879f22ee004c1d58b1a808b2a7c0e29783018a1b6418d8f55002a07bc3cf8f4a801f071430196a901fe3db4bc1864d001e010c210939d011204d4017823b010245dc8fb915b008a03b423b97e104f208d440740898c9a02240438693047a0114040c60f17ba0aac8c44045802617242c44043896a03fc5828a9d2b76031c234850300521ab44ce400f8c9a071430196a901fe0314a6886d92b962c1454e8f552bd2005409a808b08d200bcb6d95cd2f360e34281970103de0fcc3d891f71052176433f40098006017400486031eda5e0c0e58117001e145c02280430a6609141578bcb17ba4c2a022c5170396045c3018f6d2f0611bc219842f2d12126421089db096600cc09a939d12a2294c040815102e2125c349804515f2063c4a68253011e0fd419282bb054e3aac1d091f5224e3e4c2ca8dc119ed023e08b8f6d2f0609143398400808b331401b91fb261648f4955931101ce096a007c1cb022e180c7b69783001e010c1228045011d010e08b83f5020a026409a84212b96572441995e115921ac4021409981122ecc582408f89a63db4bc182450c9a0abc2c48bdd1d9a25042eb8bd51cae2f4a022c6050c022f6481182af2349010e234935501b2324a009d2f3261e18c491d400f8396045c3018f6d2f0611bc2199689085e10844ed84b3006604d44a8817114a6003c3028601105a26ea007c42103964e7408b813502e21b5c7b684d3001e0fd415d81510932180c325877905ce13a40c7883b07120a9c1d0400f89a604d40b88f6d2f061934157824517ba16244a082370bae48ec954834d1715002600186032d523db4bc1805d036600241fd97b5008a0da400982c11d5e003c30489bb069a48e2009c3fb07ea06cc30196a9011e004c30197b507f64f440eb8042811f181404740438bf2010c52f91f68087183c07092a91fe6442c91d8ff7062e3d12009c6032f6a06cc00984e309d21374021849905fa171c047cc351375004e15d81f315f21e7c954915b25e6442c1be85471e1d003e97b930b221a4c4435b923c8013000c30196a900ba003c299800900260264001860309d2138c1f982bb2d523db4bc1805d1262108428a95c7018a5f84b3682c101da00440c798bd011e029c3b987dd05562164919923f245e5c74902401387e6173c0f98010801306cc30180ff1eda1004533800903ba13a426e971b01520e34ac140098cbe14cc00491fb23ea449c8db90df0ab62602004ceb3011e1f7c3e083b50c12087417f92f700124aac1ca859d0f55004657c8fd4801f06cc001860300ba003c00884e3002602660eb8c2a802706cc30196a92f0624c424c8421018a171cb36882912aa374c4dd822117b100461f985cf057607cc57c864d0bf2038c16d879f019e47dca158aed26dd)) (q (ReplayFast.packedGroup 6 0x18a438c800d001600740df81b50376174c03485e727521a2424d836500820fec2cc98af15924e7498c858516a50106034849b015a189c05480410c160b12020c0ad0a7a0f5c781401d801606ec034800b001a4f5c2f381bf036a290c0208599015a1054357862d008a0074a86808b1451011605686270b72005c29e8dfb1e062f3450e8df71f163d247fc830f0836058c24b404181d202b420a86270d5e18b4a208301064a54349c2825d29ce3fd41ab8a730739007605684150c4e378c6e883b905de561a005c01d07fe002a00ec00b0e4e189c3148069037a4f5c02e8dd106e20ab421b85890bce0ff476c8b99172a2e445c489291715002e006800b003a010403493a901420fec76c81c10bce17942228813089e3ff2020c6b50d761f3ca6093ac803b002c0db86270c5a55649eb872706e20fec76c88131e923b9c791801d1ae1002e35e86270d5e4f5c02082cd01d201740228dd1055a10dc2c482eb086e02b47af8ee71d4e555c133800b02b6315c20e953e80834f5c020806900b9010635e86af0592003435a86bb0082577c26184692b76140a020c6bd0d5e0b2400685e70175003600683ff001a010403493a880830034020823b016a06fc3e78365003a16641ab84df1e6e0f4c056803d04ae11ea05ac23b001a01043e784df1e6e0f4c73d94ad1db2204c7a48fa71ebe007413483f0808300341ff800d0bd21c9c3138629148601a42f393a90d1208ecc5780d7016a06fc9ce83650152095c769846d1e0a010440982eb124612d42c683d11a8a361c58c8d84816b1c9cc5780ad082a529c76c80b510260d940548fed1f4e3d7c7738ea7003a0f7413484a10562002c48140b5a95a39ec76c83f5015a1054a5381b703d25ab41e988131f8a3d247d38f5f1dce3c8c00e83dd04d202d20f4d4ad1db202b420a8627063207a47d58e7707560f14a0b8c8286331c9ca56836d1db23c5a11dc3fb001907a678f8f068223041423a89e0801b003403481bf036a179c2f281bb27ae07a42cc84df063204441ab84e701d202b401e84150c4e18b438c89af073604c411d8cdb29d20112088c0e900d2189cb6b8dd1055a10dc27382eb1d92044475341e9948601a438f87250c4e18b41808401064a08dc11d808b010e04c44d781e90bfe13cc5f843258e4e189c6e880a9315e0d4c21b939d05d63c12180c0ad0c4e5b5c6e880a9086e0fcc1758fd11fda3a9c2518f22808301041da42ef886e0bae31386290b123b6c5fe8bfa84a311e4b7440458d7a1abc16480ad082a189c1e1400d8e4e189c316804500d200340bb8a43037a539c17997bb07fa08dc0548dd106da3b6421b82ea801b01146a180a500d218b431394e7046e256c2f396ad0c521a24b8c8f37086207041b28dd1015200341fc84370b123964491949b1ebe555c169881480bb1c9c313862d097208ea022c5e90d7a1c9c31386af0c5a01140d881bd059a179c2f283fd06da08ec76c8f1727ae374415683f710263fe47738f5f1e4601747e8859f05560f22022c0ad0e4e189c314862d071201a4022836d04763b641a986890706204c00e8ff91dce11742a28991196101160348389015a00f435a86bd27ae0ecc02284df06323f4c1f984e707060c0400e8f3929d1011603493d70bca179c1c48a430e3e1c941ca83f3070612fc0db800d0bfe01142478324808b0ecc3138dd1074e1ad41ca80ad007a105435e86290c5a0c04177967f1e720d3cb2f80451cee5b541da82510942144225fc3b30d6a1af4314862d038256ec180967f1e725b4c25f4383870612d47a444bf871202b401e801d29d10f5e1eb8fec896b189c3148ced096902eeadd80ba89730ecc1b64497815a00f400e965e815302a405684150c4e18a49ca84971f8a1dac6e544b58c4e18a4684449b89363f02251c4a107562eb224dc0ad0c4e3ff47528b7f1eb9125e0568f530c623f1223dd4e908db11b413882651ec511b67d382631ee5113e06b871f0e4a17a44dd85ed1afa003457743f1815a00f41f84445815a189c64e98c9192110de15582af1d1510c6add8e5887f3056c0aa8eca87e353a41eec15b02c23b521ebc4a11d4d0f4e1cd846d1ed101061ca8041273a3bec3098efe878b0074b688d711e3d0f0e7929417274616221b2ce3d015a189c1b242ad815a189c74a8f53055a3f121dccfbb0c123f02074c01d1e5603a474443b78af605321dad6cd1d110bbe38c82ef0bfd0ece05684150d5e18b413e950c874f007479f80f11e550e7e056862713e6284420f8a4086330c64056439d815a00f43ce965f28463cfc783974b1d110d4e1a9933704ce3d3a0accf7d02b10d5e1ab8f571e850e6e02780491d7d0e56056845b08ba3f9a1c4cee51c5d0e0e056841528310d967928f331d122dfc7a4435782ca058c7974353a66e3dda0accf4302b23baa1a7c04d00963bba1a6c07700e21462001c5a700050d2e2be9682868753441fb9762864b13cc2c3431f863e1d243a78b7a863f2c343a18b0e8633114c22e8fde862f1dac28380be86272af45668abb01562b2a186cb1101562bf2177c57b1976047a047c08f15ae0f8c1f08afa85cf363c161425185de094417341a1833a068401a43058e86591c3b341f583ea35da181cbe70612315217fc2711cf90be63a1874f05f10966abd82bd04b10bf63a182f98e9634ca171c34d12f9) (q (ReplayFast.packedGroup 6 0x333a1eac5ed1b16328a105c3e5041652321decaf72f7a4efa17bc2f7062f0b8c65b93d30b710bde2dc82e3196e0bdc64a847f19ae1dfc28386e1077617dc18b8cc8877717b444c890f09fe16f218bc61f19ae1dfc37085070d8e0b8c65b847f0ede21a446784b10776267c37e828716de2e6217bc3a905c6179cbc182f685c71dfc2f280c919ae16e43bb8ca305c6325428385dd183e4d0465642e38e36382457b4195a7da54b40ca827885571a2415592e117c21e9a155c689062e4b9c92b927d253a48a495b80f102ca0aac17143a18c862adc0054341822a0d040a5412b8aa604aa1b1c3632d010df63de956e86d7454477b40538aae014a1aec38102aa55ca1a9c16313ad0d062ba856b05dd0ca623b8278850b056c48d4197850a263a0bdc17b27f60fd4b3e417ba7f6277406286db03260a5cac586bf06ba0d0418d818f032e0d4c20580350852134426a841d036a06c41b5817b0e360f520bdc4290db6134424c82a7077a273420c84e502a22d4c9e8817b06fa415481c901320160ca4824437d86fa0e84849441d8e520f56270848886834fec1fa931a83270d040c9949085bf0a2418482de83171b8c33a818b32250f4e37593ed058a4fac5df43c58e7a260c4e083db08350e6e5078a3914d21efc54d406780ce07ea1cbc2db293d0df631a84992e810de613a83c4866b19d43388d868667042c2a3812a85c3176c23f86f1050e609a083cd7f017f37fc04dc09b1aa62ce40c780bf26b22f3205fc0bf05c23104083809b1aa633ec1f186e90e9e1e1448781a7066637da083cb3901360fac6a940bf8bd2041c6f585f11bbe2ce404d8d5319f6063c1708c412bfa632c6fc84c907d6069c05f41079672026c0838d5286670b846208289289216e404d8d53143e28846f597bf0c3e251c6cd85e70842327408c8dfa86172a3c0d342e19672026cbde8d528427572c36c975281370ea476940158272369409c8ddb1e06179409c818d07f2063478180150bca175409c82131b7a1d1c28e876f05c2373c39d86d110e6225c2df85bd01361a8c24183ad06660cd4185890106ee0de469888748617070c39887470a3a23dc47a887711022a342b3878c85c31dbc0e187470a3a1d7c5d2893706660cd447b88f5007a105c9f088810b7e16f42b3933e842706343a38f03002a17942ea8ceb07a623fc3198cef0e8e0f4c47f851d0e761b444398377112e22a443a85bf0c2e1854440850d101e1e5209cc18d0272339c6d18da10426164c781421381561d3478185ef280a243445a824f1a7a32341f58b24827306343a6813919e616441098ceb2f8633bc6788ba52aba0b82109c13919e206342f8813919e61d34170891107a6005a09cc18d0e9a1db409c82130efe1cc40558d491b862cbc51e832714d5084e3bf80ab1a9228045108db88273063428e874d0eda04e410987310b2202ac170890d110622d43b3824f072e3c0c2d385ef0f2a0df41bc942f1f723f341ea83f707ea20fc7a08f830fbe2622170cc71002d084e28e874d0eda28246dd8a212f86352c6e683df0662187c39a942f121a4f1a09cc18d027200547814139831a10745018a070be216cc370851d0e9a1db45989405121e24349d088832756159421a813904263734bc185d51e06307c20194a90a0a142c28686a908fa53a43cd8c39073635941f1830b05c1084e28e87350c3e084ca178c9506620fac6a5441d8be21d343b687310b224cd44868883116a54143b38379147a005a1e9c58f0bae0f4a20dc17d0c9106365938db11b5e33a40c68d3f07ce0fac9da8c8f034e2ef46d697d91b55100e28f82a18bda0a821fcc5eb1b790fc63a1953b07df55749f243dd8d8a1d721c4c389113651f21ebc61f0cee23421e9c89b0f322214b5886170c2a1e04a0443c78cee58ba1e2d5b115610f0e66697c687731d34a2b85f10a4a4e1a14cc2991f090ed6091895287671d3c68b43af8c420eba06ac18f1eb20f9c9ac80d531110e9e60e932d18a90e7e1568b3683e707cc6a8439d8cde19d472a439b8efe23bc6d7439583d21dfa1c4c6210dce1aaa1c1cc4b1862070c613436f83aa35ba1b5c3ef078d0d9e310828d17d9002e00588068013002c0044005801600121b2c00b095d0d76005848c85db002c1764357801630ba08fc00b023d0d4e0058778869f002c3c9432580165e2218ec00b308d0c660058a14861f002c98b430180160d72177c00b06cd0bae0059686858b002c36042b180161caa156d31316b50a461048d5e84d722b466c93f51851095e10e877e84ab100c21d423b915e5dea0d0d67d034108de58183e315b508767288d19015635ca074c74501d107a66808ad31ab1056669a9481080903a636f991081af2c4c0558afe81772c841ef8b0c816b09ac12a40ad8e6e3e5a054c595163101162eb8044814b1d3410e408189660202050c31d16a501a6286829080bb1b1c1b5405382c61e8a023d50b0d3a1a7a022c7351639010622b843c803b1cd44ba400d8fa21e42005c36f001601dc02082d10016179c02980570d1e2e5c1cf8ecf0c4e00740064041801601cc03b85b10016015434780750c5a189c03482372792015c79b8053014a01cc038804700ee02b401e81590bce31f4a748364803b3ebc4918a96801b2e5c347805700a6189c3148a4915262a8476d8ece80171c7c39287270c4e) (ReplayFast.packedGroup 6 0x8b45e486eb0cd10ad667382b51a7a02ac6d142b5883a368419c8ce70e9e4fd4487890d119e25ac5dd8a8f1b3a5f7415a8da2883b36846468ce71276368a207cd9f1b42368c33a84c919cd102e67380ab2f7a34f21ffcd3d1b4602ac67343f18bb20fbe23f85070bed0f965cf80ab17a907ce6fa81f307bb0f740d38ded1be6007c64d83e5187e37c44938cf887cb5ef459b43dd867229ac59b43d58a0a57021e9ca792c4e0f5a0a0c155287e050217ac44d05e90dde0b6834c861f21ec47e837680230044187420b8022082a1e2c011078905ee008817a8533004414c41a180220682088c011022105d600881748007004400143cb8022103a188c01106210cfe008833e87370044622419d802206721b2c01106c90e660088fc6869b004448343238022247217dc0110ef50b8e0088edc85bf004451042cb80220e62160c01114350aae00885cc843700444f2420d802227820f0c01113a1071600889cc835700444e4418f80221a2a0c4c011138d04d600889c4819300444df40c780220c8a046c011135101de00889a080eb00449c44035802200d2039c011011901c6008898280af1b2416f4027856a2382012c6e11d0500863628d788023031c01080110a0a041c1e9802700ae1d342f78025143228cc29280550baa28bcbc18e57144900960108107018e0f4c0138057002214140128a650bae307c3bf4025804217bc039807100ea01dc06485d50bae00944cc978314c60d1c52b40c98022141401085ef0a3a1d3430a8c1f114a3a845314057818e008400885051422293c51d851f0bae1d0c2f680559e321852013c0c7020e0f4c01080c90bd2009c52797c31492395c5204027819217ec00880c90042031c272874d0bd2041c1e9807100ae0154013807500ee5f0c28c8025085e1a4c4ed98b32fe219a4396882f121e2434a2488b5026a0b9c3b141358efe2a9c1718a970546259a064c01100e201dc29b8518818f004403880770312276c28c405196565a6a01fd3430ef90096008978d06990086012805700a22f0c9c8803f26f60084555403f869a0042012c01100e2015c02a807500ee0084555851909ca19a4b3c869280432ae454380110a0a01c403b8ab50a32179cbc18a3907ba2a6a00dc6cb01910046205841d09f610a42f4805700aa009c028807708560044368873b2f0651fcbe1967b0baa19bc1de8205003605f40108d7f0046283c534855f1da22942011d3350e860fba010ca39013628644f886e108fe0e1a00dc2cb00420f6c1f383e91da6006c51c8993136a24ec4bb402187d60b2c1ed8ed300360f5451c401b87e227a40e189ce8023107427d84290bd201c4010801100361794c6a88ed018e08140c881c68037006c0118a9b14de27ec51286e10e863162011c67707364cd472b88b7121e39944fb88cf2c5e27c200dc07300e201d403b8a5514ae2864c4c89f4802301d403b8693083a13ec21485e900e601c40118021026a00940c785d50bca1dd401f80c70036007c99a890b27c200441fb81c102fa06ac4a5899914ae5f644db41ab8b82546423f89f0802317542f4807100ae01540288011040a0ffc0d882fb127a0f2a008d33512164f840e0801102fa2964a8c8a24803701c401080c7085201d403b8693004601cc09a818f0bca00942f4801b03560814165817d0bfa17942ea8015038a2a1c534855f14a107163708011041a02a453741ab80e20084063801b004e01dc21580730b6201d434982c100aa008c02885ff03564fb40e083fd07fe0aac17d808e803701cc038807500ee0fdc0e081e1003500fe01f807b07ca245a03dd7e7052e0fd416781b7263500fe102805700a200fc1fa807a807f015c02882cb036e00fa0c7c07300ee16c4038805700aa23b410289b3038a53440c787170cd63b4c7ce821a885329ec2f48ab50e86107450084290baa17945318a2f11b6147c2ca889710e64e5c549442994f6015c0289783085220ac3bb4429952601d403b869300ae015438b866b145e24a4550441d804e01dc20e440b8efe16e427d843115721b842f4840b085229942ec847f14660eec6c585f7152d102e2f2840a8863141c214c02700ee282420ec9db090e5552205c5fb11d90f96039807100ea01dc408893287ab274c05589b487a70f4c519859314210f4e732858f149d0ef69f685fe80231b1400841cb838e1c540e543898e86596cb4d42f585ea1a840b697bb2a590bd6a9697bb0a5e1c6ca9693ed0eae1bacc3782f509f2543c66086b113420844327984085eb1c6ca9693ed0dd6610458284870da6140c16282f507a50cd623f8388840f0cd4202409f840e027a1dcd62b2f1a01a218bc309251d0a262438288861f1cf44f182b085ef49cc938860923350a4e0628e4c81f319c407c42898db60b120eec1dd1182238406c828927ba0a1c70a42898c421b7c33a81dd117e230446988e108fa3cea064c51f08fe52ba04cc293061d01a60348b9905ee32249dc8af680d31dfc17b8c8905c632dc18b85b919ae01a448783bd152901a61718cb7062e16e466b82f71912069c66483d5192a328c28f8ac70c3e1b8436482a70ede269c4d580c9135a233c1f2836518260a244b588d50cde19c433c8483199e54b46568099321e1d341dc82a1121a01a40ad88791c850f9666486e105ee322406489ad0dfa149c60786710416))))) (q (q (q (ReplayFast.packedGroup 6 0x6220c5c00906161b6408393b9001e05ec16f812929a20d0cbc08b650e5a000c1b283db07ea05f4bf380c5043e56c49f686e105f24f14487890d2892233c45a8d8f2c5e18dc15a93e51b99031636386c5018a0ad43248dbe80c31b840308e9f11c22374381874b10ae4c8431b87831e1a4fb472040c58d8e1b146da409980ee0e32007c01f0013002400780c501321cec38681f48133002400780c503ea04a4004800f018a062c08381cb1cca026437182d31cd208249a085a700060fdc9de84910bba4b8a104d7f10412534a0c5c009001e394c7348b7a8133002400786d90316394c04c8c6c8317041c004800f018a04a40c58d8918626264a788d4c8397179c2f28e47313236f20c5c009001e031409481cb3132062c2f385e51b79072e723868118c9062e0948009001e03140e19899049e33d2062c1290db207cc6ae85e5020e5f0c7098e07018a026462540c58cee1b143b886e3051a031415a85070df223849a088b50c6637a2062c6c5018a534c28283d2801f002409486d90ede003c6528d5d1c26062c15a85e7018a59e4a788e071896341436286e3051a43cc1e983070a0a57aa0c5ce1302521b64083876f0d8e11fc283855f0bb237a40698e070396312c37183f111fa34140c5894f312238320e5ca3f1685034e3638677030a312c18d8a232a42087c0578920801f072c2f385d5051e147c3b780090252041cab08d9500d2376c19586c708fe141c5bd8a3f18da1b8c14680d31ce61cec1f8889928fa38d469d83af1cf2003ca9641cb851e147c00481290db25344bc195611b2a1c5c38d8e73020e187c36285d7041e376c06294f118da1b8c1468ad7040a000c0e381cb02fa14ec15c96890b15083e2eb851f0b660b8420f8d8b10f622642a88b15253e048c107428f80120a3c14dc5db02521b1c24c851f0db2041c283855f31321d7456b8a3f07061b8c14d87490386362439d83f1061d0a6e36c8d2f1a2234d439d800f03e10a3e004828f0bce4ef2147c009277a093ebc181290db2002406294f107061b8c14995c1041310542828a791a250616371828d07ad003e4ec98cb3066003a069c61f083e30043554055919e21a436384ad0dfa02bc18395208013002402a806901a635d40838d5b0a3e1ce409486e10bda175c5f58ce281a70154034800902521b8436c832b020e06142f680d308fe1b1c2ec8507077621a446783f1095a14a456380af060e0b3414389470e1e1c2402340d3820e17b419580d30e720a3c083820919e653c475542098bae147c2f68a710c92226c0be85bd08fa33cc09486e10bce0314a5d81c70a0a07dcaa940d396820ad42f380c529e2081462481c72fea034a0c2c1071a360cac0f98739041239145ad820502521b8436c884b0e9e0f7c487890d121610b499c8523030a36ec2f380c529e2071c96b8c54830b233c43482a70a0e107c2ee82a10a1212ac1438185078108260f981290dc21db415396791eaa36ec2838d1b10961d3c1ef890f121a242c43488cf0bee4ce4b1786a90d4619bc1e0942f28fe148c20a8509030a12aa004c70d00aa1cec3968717025239a45b686c5041253c429b848b2fe2534c20a9689001214142728411052a52ac5b94209825201542f281071cd20a6c24c850716823d8460f9341169d015602a870d0e76093c10480550e1a1c6c2f28129020e0d1c69180a8868f1d0c02a81071cca102c2f281290a6e534cc7885e90a0a000c0fb861a85374d0409c424f80aa093c09486770e1a1c6c2f281071a46008a127c1290cee01542f281071cd2093c4879449119e5874b1784152fe20ad2127cc7126822cd202ac05503e6093c083872f025219dc36286e1154617b448788b72892233c20a86372c5e087c15a85e724d9093e02a81f302521b840838aa300aa07cc487824f041308246aa424f82521b84b3c9783056a17541f78106841302ac67e40558536015409481071cca082499a83470152243445a824f06de59e467542099cca1cc409486e104122c5c51f83a719b20c161f183930609082615680ab0db2041c2f78e650e6204a451f8209115a3ca41c4836f0cde19d439d967903e2345a14dc29b00ab04a41ea83ff0a3e1cc43a186e10eda041c7328aa3147a175c2f6840300aa243419b850d10f235b42a643ff8e8604a437081071cca31642f68e5718f659e464143d58a3e1cc43a181290dc21db40838e65154628f42eb890d0e2221ba094c129020d0e567328a990b1e386a150c41f289221a45368b71095504a61ff8e6907aa17549dc810f8efe0e5412b82730a3e399439881a90bda1d0c02382a11d4201540b080ef03f221d43ef854d0f820d24087812887ab0ffc73486d92b965344bc1877f0e3a1cb4535839504e639943a1841b04ae147c2eb85ed00aa03141ea441b8efe09cc3a1839504ae147c2eb81a90bda011c75094e5116221d467889431a55103e102800287ff0ffcbc6817b0585102ec67813887ff0ffc59f8b2f16b2177416f870d0bca635458f873b15ea1dc43bf8b6b065639945bc87430b5614749a08b4c87ff2cfc1ff877f163e070c58543ff967e175c28f801f0efe1d0c0d485ed16161cc4023832706ea106ca4842b59b4a2c946d182b5081630ca15ac2b51b42368c33b8d9d081e069c1ff440f856a19bc6d08da30cee3674a3f974d27861b4439d840f05a6) (ReplayFast.packedGroup 6 0x2160168419088e10ccc56989f010a04d449e401d803a02fc0608e3f011e396a04fc73d04664cba00ec09f056a27ac00e409f813e2d9c6ae8d771b16362204fc6c71c721dc4052809f1a0a023c68e40a59c8e38b4736833518c9027e1988771013e07cc70e8735083e02945c7409f8ee21b1c23f808f1c1a312c36f867106cd023e378887b12dd007615a8cf51b9e36f46a68dd518761cd4198876f0ce2048200ac00f0db2572400981bf0baa6354bc6812904260b3c1628307043e08cc00586dd0192041c02a80150d8e14a446f93e1031600747238dd311b5015600786d92b92004c0da97e90baa6354bc681290272015406240358db2003c009813100fa01dcae481b52fd206fcc6a978d30620a6401a81ab059e0b144d1977f0016317c1f6834f09ea14d42c1810704a20b9c1cf8ad7011e17b4975407d823e0a640c440138db2003cae485d531aa5e34094801312a60da410f823300fa027c09c80c500aa041a08fc6eb10690156363850700aa307c53680451162341c6af93211095015628386e103e611fca5483bb1a9e090402a8c3c818b04e43708107018a07cc4118de0818b141c3708c1f1c2e316c685409f80fa003c0098369046604a436c95c90baa6354bc68015013e391c7038e5b1c5a374ca3e8507079d027e094800f2f1a1b64ae498d500260da410f807d002a1b1c4a985d5013e00740f98de90abe384a03ec00f00260da411489492f1a01f40628cf503261d4c08f4193801e5e3403e82b531aa03146de851f0ede004c1b482331b9e1cd409486c50c3e0db41938229043e25243f488b1172619c408fc0991ba90316083800f2f1a01f415a98d50252004c4a4895306da0da41198229018a1cd43b68327043e034c6758a3d0e8633ca069c7350d8a1db43a78a3d1a82212c4879449172618ec33786712a5a36da062c723165a086c2fe89a305e101f6007801306d208cc4a9807d018a034c67e8d5501563812069c129001e635436c95c90baa004c4a98369046601f437080c5020e141c0698d150bda11fc54c8939077601544c540d38252003cc6a801312a60da4119807d0dc20314083874f18b20dba062c12900fa003c00983690452087c4a989490db257242ea98d5017a041a04cc099319502f630f86e10d8e141c05e81f308fe0eec43488cf128e267c29482872a8d02f628386e10d8e1cd4536841f008a08ac45888b910ae19c4990886b11c212ac29480af060e02f4a9088e904d6279c1d993c680fb04a4363800f00260da4119821f12a61b64ae485d531aa041c0bd8507007f00fc02281f4807f07cc6ae8e130ede11fc0694013801e1b64ae48013043e08cc1148215007e01f4062811f02521b1c1c886d9001e635439e810702f60fec05e80c905621d044958e13008a394a08fc3910db2003cae485d531aa1cf4094810707f602f406482b10e821d5c08f81f319da11fcb1788cf0775047e28386e10d8e31641b787351256107c2088e4a817b00b401480bd03550316094800f0db25724009803f00fa08cc10a8229043e6354bc6873d018a047c064852d0a5e02f41fd81aa823f0ad41c882b10e82041c08f81a919e6352c5ed8dcc823f0dbc4958dba818b003c030d78d277900fe00798d52f1a00fc03081391b620fe406040618252003cc6a801304661b64ae4803f1ba61b145a997eb043e1754030809f003a07cc2f58de8803b27ac022801d0b1e387204fc61f017e36046938e25053e29b439a87710eaa0cc4c104061801e635401f8b532fd6041c2f785ed052100fe00781290db257242ea98d5020e027c0628615114e22949f09321023e0184370803f279e31c438594351a0d018608f86d9001e6354ae485d50026087c1198107013e031430a88a727c222aca2480610bfe5fac0bd8a6d031707cca3e8de882f7003cc6a8e471c0e0a6c739411f8db204a4007978d002a5722062c6d90252003cbc695c9020e141c00a409f801e635403085ff001e5fac36c95c90baa6354bc68129020e28fc00a8c11013e313c37083e1023e0e540f940618db2003cae485a7002608cc10f85d531aa5e341a28129054e041c00a807d07fa0fcc1d286c7018a304404f86e103be501408f81d5121e07cc03087352c21047e0ef847f29524f6c0cd40c5a2164b2c8fb92e507b2056c1e4884122ee1f0c575891922b5030609c8dc680c307cc2c7841f1c2d004e007837106761ca4391864705d201ec36c95c90baa6354bc6834502520a9c7698a2307fa0fcc1fd83a504a65e6c16382c92b9a02bc06081b7050e0a64039801328c2031400a814b0a0e2e6c0308399032e104a030c5070d8e0d1415395010cce01841738ced0de607bc2f4890503ea307c14840c5801e0dc439486d907f6573417482c905320e9403d82c7018201cca3080bd06761c8c39e84430ade161c09a811e80f7003c60d800f0db2572411781bf06420b1a030d10723e64b1c8b9815b2dde6192007c00902f60b7c094800f0eda1b849dc81070616062c03d821f06e606c406283db05f24f14487890d119e22d46c7962f00c20ad4a4893e5064e2b1c51e8dba80f7062c00486d900f503160c580090616064c0d840618316003c094800906164ee40bd82df02fa06dc0628bef060e01840ef8e9e8363533498d95b3042a06c4705419380121b640c5829703260fd45f781b72bfa)) (q (ReplayFast.packedGroup 6 0x17c45888b90a0e4fdc43e929f12de024c09280350aae156420387e906560cb4542878c806b01dc2ed801b00ae147c02f8e650a3e1efc2ed805f0e6e11fc059850708c2298445c887d006a16942fa888680af015c03bc62f0b66008c007805a80af015c28f801b001e2f1c52e88b100e3376c30f876f125a33d202bc51f00361cdc30f876f08fe176c4b687bf14c2017c05988b11172118430393f710fa4a7c4b780350126049402b888d0fb604b42ac8e630305015e07588710a2500d628f85db083e25bc0af85488037329402b8c970c5e2e9c2ed801b006a335202bcca51cca01a202ac51f05160cac49783bf106e20e4a24889b1c92151c2e140359986141c64b40258dc211fc00e83f10775008e007801f006a041c01286c50c3e008c1ee86e10eda015415a801d0a0e11fc1dd88d510d2233c25685292c5e0aa433b8bd480ab007c08385ed0d8a1b8436b89db0bce1c745358b41154619dc45b890f082a233c64286f8804b008c1ee8035001e009415a978d13b61c7453581a71675009600f81070dc20074283847f077617dc4678e050b1214a41c3830902fa500462140239afe015401a801f00e2069c02b802500460a745778e650e862d540f6989904422b1459486ef0511008e0d3803500462d52012ce650e621d0c370876d0a3e175c0128aa3147a395c486871110de2bca02bc071034e007c01a80550dc21db458a8069158e015c3be890f121a242ca2493a1119e21e49f080770a3e175c51e8a8d2a3216f45f58327065e0cb40be8483090a52f41e68b771396309469682970f1e2ea43ff896b11ce0a8c33c824a80ef01545ad405780aa01c401a8b5b003e1d2c3a781a700ee34cc02b86d7041501de00f874f16ee077c17e81ff0c9101c600f833900ee01c43a0874f03be0f1468d407180ee0154a7a801f006a2c5425b890f27422ddc04c864902fa5fa403e801f29ea015403b8b77013219240be95fd2fd201c419c94fb07e662bc53f83cd0d723cb401a8b15096e2434441873d058219a421a9357169d026602a807716b5023e2ea84211ea901de03894f5003e00d402a87431cca023c48688b5174a3c8405480770baa175c2108db480ef1d0c03b408f8e864f1c25d823680ef39943988879116a2e949f2890105ca19bc1c88953024615344bc851f1c2e54b47204071a9ea0ce439e801f006a015436897830baa01c41f98953315e048c11680a1096e243403b87431cca61d203bc05529ea007c01a83390da20c2cbc185d500e20fccc57822d014212dc48793a107b601dc03e4085af1a30e203ecacb15c661b458640778672007c01a80550da20c2cbc185d500e20f6ca7a83f507e662bcad8822d01422d6c324817d0e7a0ef416085a715962b8c3cf831680e353d4370967d29f601c4050817d0efa243448593e12a322d6c45a873d1cca2404c3a8391076901561f380550b36069a038c74100e2077a02ac03500aa007c083876d14d60fac38e832713b6015c3a182be80af041c2f685d70a3e1b840348ac717d633cc6c58d2c80ab007c01a810700aa391439a800f14d60fac3cb97bd17ce346c39180690d72315411088b307c64fd47258057121d01562ca8035003e29ac102871d13b603542f480a9048900d600f876d00aa041c01a8a6b07d65ef419381a70efe54a43a18595147a32d46298d190dd20c1201ac10700aa007c3b6877f006a1d0c398859516b2147c51e81a90bae3a84193839110ea1534091834906da2bd202ac01f0136007c1ee800f00aa0ad43bf8bd30e86296c367847f0bda3974623877d048e242c38793e11379015600f83dd0bda003cbc689db034e1c5c38e8e030efe2f4c65094bd14d61d0c1108e5d0efa243ca248a5d15e219bcb0386eb2a5a4d4c2d395370bfe48ea01fc7310e661cbc64f40278cee009cb174023803e08dc0114035804a3c5471d40258bda041a011cf291cca0f7200ec5d90bb602fa00ac7310e9e1db451e83750351004e57480ab15cd003e36c800f2b92004c0df94ef001e5e3401282b5002a08cc10f803500aa1b64ae48013037e00740da97e902626354094810700fa1d0c04c8022804b003c00a8233043e00d402a81290dc2004c09886d92b9206fc01281ab060e00740da97e90baa635408380bd0a520dbc467847f077500d601a8014804b00540128035801e1b64ae48013036a5fa4bc693bd020e04a428386c7001e08cc10f86d92b92004c0da97e90baa635401f8076804b004c007801506c208cc10f86d92b9206fc00e81b52fd204c42ea98d52f1a1cf409486e100aa14b415887410eae041c01186c7017a0094610836f060e11fc62c821307763804143822480470ad43b5807d1cca008c0f6803480fb33cc6e68d4b0662034a012c233043e1b1c28380bd004a00d62f6836e802b1b6400795c9002606fc00e82c7006a005203bc00f0db2572400981b52fd25e340bd93bc806b0fecb12401d852a60aa00ac00f0db2572400981b52fd204c40df8133024601ec2ea98d52f1a04a403b807d006a00b400a8287013e021400e808f00aa087c16380a50882031a052c07708261ca4052405580aa041a052c2c707f662ba047c129001e5e3401a8013026201dc01680150db2572403d81bf00fa1ae404f808531aa175409181b52fd20a1c00e81390d8e13b40f580a70bd20c1c08385071d09) (q (ReplayFast.packedGroup 6 0x3b5c01c80671f1a0e644cd8fc31eca119402680791d72038c04b935080f3189427188011f61019e76b802904ba188430f80671f8609fc1948f511eca0d444dc82d305b2036c75c40679dae00a42aa8f1108de188c3108465014e231446388590f821fbc21d956501663ec47de8f51063212f43224053839a3c4412e8169000a3de4312862103a2073c7d48eb901c60b6cb7187b70ff621741248f6504ee010c7c680a71f850016312862100a611bc08280671f1a0014798816913da071465c825d04f63f0c7b28f5100f23ee405388c5118e1fdc3f7824b01660dec76b88451f5101e603b97c8800b014c0338f8d000a5a0c76b80791f720ddc69b825d04f63c4404d8f5080f3014c0338f8d000a5a0c76b809d00f23ef42a180d31ea2035445180a72b5e3f0a06ad6831dae018c3f287c71d5a559475c8f1103ae4f42069c2690166565cbce40c789c63ae2002c05300ce3e3423780771f72001404ec60f1f7a01e625e8c6680ef04140b68377038a32e412e827b1f863d9403b8f5080cf0a0403c400580a611bc05f855500ce02042328fc3038a050c002408180c604b2002c3911dae014c031806d08ae3ec420484e12bda00147a880b30fde1f7c7568081064a3ae2002c40909c2190cb9284b30009019e2c6805308de02fc2aa8063111e221c44587f5114621643f080a71f86019c76b81f700a6188c310809d087601940738fb101663a4c2048ba11ea102fe2aa810500c6059c1e581c500e632e47c68fc304ba09ec7b28f5100ee3ee4046c76108ca08ec0534053811a02fc02985551e623ed47dc861308c203bc04ecfb91e62018c3d14053811a3cc47da80bf1f72184c07780630c4a188cb418ed70072014c75c8049013a042408d8f11012e63ba04ec0531d720124b418ed7007202347988fb5017e3ee4309846101de0fec7c680632872018cb4c87a11f8609a41318f5105da3d92029c0c71d265a0c76b808d1e623ed405f8fb90c26118407783fb1f1a02744ae8fa901a6053c0298fb10812068406c8a0481a700e4017849d1eca01341318e18818f5a0c0468fb5017e02bc0638eb901a64f440e040d3ad062b3a063cf312d063b5c7dc86130f650316057976481831894311814b021263ba05fc08d1e620fec7c68fb502da11c405f8fc30506397c0c78eb901fa3a4c2d686230aaa15cc7d88cab09ae5d1a05fc16d01de018c312862304e2118c05f8f5104f601cc07b80fd1d723a4c02480372bde024404c87870212052a05fc2710076026469b96831e223b5c04dc1fd016502361fd8f8d0c42187c05f8fb908e20c8c046809b1f860bfc13d8f651ea201dca71968303a2073c76b8fa91d720d4416e89b880ef00ec310861f00ee026409f8860817f04040b483fb1f1a3ed403186250c42118405f8cb900e63d9412e828304f601347e18f51014e00ec46288cd114601bc3fb865d01ca09247498eb905a602740e780da817f11840b486230c4211cc2338fc31f62029c462885908765eb42aa8da91f7d014e7dc8fb50c2603bc0f280531f7d01e6237810500f102f63f794230c3e5e5cba68e9309321c1a05bc45d014102ce312861f06a2089a053c6210c3e1d8413884650d09029621c8fb08143188c30f85450849027e0778ef8813709d404640998ae63ec4027806300ee1164bb3407d81de03b47da8f7904ea0d3203bc6230c4215542b98fb108b210ea038c26104ca3de41918fc280d7188c30f8425084e321c22884992f263ed2031c0631e620554779815b1dae05847c681631f7205441a0406380c607347798153035a3b5a031c06300d6188c78883fd1f1a05940ae81571f723b5c7798c5f2d06073c2aa85731d720df47d8405f8126015e0dc8e9280a3025c022c1ad1e2100d61f0830900a1006e2d98023006a006c03b8d930a3e187c3b78d950cee261c67240358036007c645401b80ee006c66b81c318f1006e00d83a900ee16cc08385d7021d006e362800f00ee147c3178ba7020e175c022801b100600d411083d10565006e03b801b020e175c2f3832b001e147c3178ba70c3e1dbc41887e900be509402b822107a24882022c0770036041c195800f0a3e18bc5d3861f0ede0c1c02288310fd2017e03b801b020e175c2f3800f0c5e015c11083d12c5648841ed83732cda493c2008385040a2c3a02bcc0500ab070c5d540459162200c2f386d70a3e175c01a83d1051639241528415015e120201ac8f510ea22c43628c050cee39945c9876906a2153200dc00f006a006c39b862f0c3e1dbc00f805b0a3e01145068a0b178e3534366822106560f44145805700e251a477e82b704de017c02a80b7024e1eb41ad892f0ff6208440d817f289220c43f4863b2c56105c3c587a5070a0b5c03e407187a20cac110851f0e6e201440f842d06aa1d6c6ed405f85160f4419582210d9a147c39b87a10f5a017c03882b7100a200c40f842d10620d54b15875b06fe3a1a03ec653049901c602a80b680bf0a2c1e8832b04421b3439b892f1516060405b40578cf6376a02ac3d10126121402a40458c5e007c02d8035003601145f980570b662f7c5ec8f8880af19bca968bff0ce2300a022c6cb044201146cc4035806a006c02b88b114ba003c5e34057806a006c6d2851f00e100d602b801b0e6e187c3b7847f00ee147c31c841f0bb625b43df8a610166) (ReplayFast.packedGroup 6 0x1884b418555002e3ec40298254802f5a0c798801701da03bc7bc8fb508d202fa00bd6830af215fc79880630c4a187c9ce83450e7a002c1758f5106be3e3413497990401001e0028f3100023eb401e806302da001c5758f11002e3efc0f28eb90092038404b80c0802f05b40038f3100023eb400b968b1f61005e03186230c42114cb998fb5094e027a003c16d1e6200047d6803d0c46188430f85550ae215ac2ba85731f7e3ec4027845304aa216c4308859109e228c3ee8423084a00a478880072f763b5c00b8fc3273a02d40058f50805300047d684530c42095442480051e62018c0eb97851d71001e24c80630c4a188c08687891d5a07ec04f80b11d723ed47498a4d00f656ea002cf31020e317c76b80011f5a18840028fb908ba18242a280a11f7e213442388590f92028cbe58f1102124f4451a855504aa3ec2002c0291f6a05b4735400180023ed40038059000a3cc4014c6130c163ee43d78fbe800b0134788800718be3b5c0028f7902d25534a6d8031005e00a40338fc300f202747c6839b0fe65e843e2809a80cf001caa6855502d2016462f8ed7007200147bc80011f6a03c431186210c3e09bc23186f701321a0c7dc88c50c0e21647df843b076e3ec202cc00718be00047da80051ef2188430f805902d25534a6d8067115e1fcc04e8fc304de118c37b8682813b00a401780311dae01e47c6839b04da02ccbd08f5080cf001c02c94db005200bc018954d02d201347888c5f1dae1f140338fc300f23e341cd97a101375c3c7a840798a5e517417483010eae5d72033c88d000e0164aa6855518be3b5c01c80051ef200047da80f100c609bc2318099025a3ee202cc0051ef2018c79880590fc6080a02cc00700023ed4311885f00b2538c2aa85732e8e3ec202cc85f000e317c76b8f31007200047da80051ef2018c31186211f72118402c8fb1018a10ec7c685552cc501660008fb51f7211843f988af009a001c62f8ed7000a3de402c85552cc63e3413680a701663f0cad78f5080b33ee476b8f11287a3ef4ba684c7038101360038c5f1dae00e40028f7900023ed40788063039a5264b7b93d11e623e347dc85550c2609b42308081111e22343fa88a311f64e6405980a71f6201347a88fc31eca0844bac4007800a3de40008fb501e2018c0038067039a075c0ec81db1e623ae47d4825905b650b402c4067800e3ee40028f7900023ed407880631e22019c7df81d303ca079c7988eb91f52184ca16895880cf3c440008fb5000e3ee4230860700ce3ec403c81cf1d7230340a440799e22019c7d880011f6a001c7dc86070bd211840028f7901e2018c798807903c63ae414280971dae032cb4187b70aaa222c096407988123ea40ce98a11409019e0008fb5000e3ee4303846100c6188cbd6855700a72164443812c800f00147bc80011f6a03c40b680531e62019c78880071dae0454b41939d2d1e5ec42b8856b0682002c7d88fbf1f1a3d4402784550c16153a033c0011f6a00147bc862302362ab469b81d72d1e3ea42aa8eb91f620b6cba384d700b1001e01c80531e6211c40b680051ef200047da80f100c6019c003809701263ae474980f304ba53a422a807880cf04340298f31007200047da80630c4a188c0338eb903ca3efc04f87dd0f0e013c03cd68d1f61019e0008fb5000a3de40318285072e3efc0f38fa880a700047da80051ef218943118621039a07440e78f111f523ae44ff82db0092025c7d880592d1e1ed408481150f1200e476b400180023ee40b698b4800311bc0028f7900c6014c798806700f2000462f8ed7013605ac7c6809d018a5e5c7d840c584da03b40278457001a4e6424a85550f8a163c0a781092f9502760028f7908de014c03380790002026c0b58f8d04da3cc40768063013a3ae40628fb1009e00342ab84e71f7d0316063809d9d2600147bc846f00a6019c03c8001013605ac7c6826d1e62317c0768063009203140a78555001a3ec426f8fbf0c12041a006c6230c42115c006409b98be01cca0180ff038101e601c80371dae3a4c0b380ff00e500060008fc308ca00147bc826f00a63cc4076809d1f62137c7df860900c6138c75c80492cbd00060298f31000a3de403c80011eca020c7d8809b013a09b41338f8d1ea20844320899506ad026e310803900760d6404d8ed71ea2198401983a12f41027602780ed00c6188c31093990f221f8c42c843b0aaa5a0c6e28ed6813700ec01b8f5117423a4a041c40909c257b404d400184c2000203cc0051ef2014c79880ed00c601b422b8fb10812137c27095ed1f7e182404d8f6500f2020a04dd759042e136416240838c4a188404e4067800a3de40298f3101da018c31286210106021c12e806701363f0c1948f650002115c7d884df1f7e182410087dd0fee027612482d705b23ea40f18eb881370974076806308ca00047b282771f1a029c42e9720800303b403186250c42000475c81e503c63efc7d4860905ae092403cc7fd0401000602686250c420b6412487f70ff61e443db80010199019e12e80870106014c798846f000a3de431286232806051c0a68c5f1e2200a4084811d0aaa3b5c03380391f1a0e644cd8fc31eca1194026807915223ae404b878680a711bc0028f7900c61894311816913da0734081825d1e22014caa694db18be15540148109023a)))) (q (q (ReplayFast.packedGroup 6 0x3ed400b8f3100323b5c026805100af00dc02b405181ca0004779804b009d013600c80511dad00660008ef3009600e4085804d1f7e00640158eb901ca013c04880971d2606bc788404f8c4a188c6694019809a3efc0008ef3021600e4230804b0c4a188c31088f102761f343ea8fb10f122244040860d1f7a06f47498091003101360008ef3021611842ad8607071e3994552402b80023bcc2ae84f31f61005e7da861301de11840038fad00023bcc03181fb0fba21640058fb12e9a12643f3400b8c4618842ae843a800f188c30f800700163ee422e80b708463b5c015800700163ee405b8ed70c46187c22e84250a823ef40dd8f3100023bcc0da8f11022618840208fb109c6137c75c8fbf0ab63e3a005c0070c46187c0268fb508ea013c798800b08461264bc9400b809a3ed423a804f1e6205dc081807304ba005c76b845f08a6002c7e18fb10ff205d452287ef00a73e340598f50809f01347da8475009e525c7c6404f802e3b5c00380011de6188c30f804f1f7a151c212868d1e1e56d422f8fb1070215547e1936d1ec9013e311861f000e014c749804f0932108c2298fb1009a3ed400b8ed700023bcc0858058809f039c0268fb500023bcc00b8ed7021600f402784531f6201662718eb92e8a375a029c04d1f6a11d4aef404f80023bcc02580631c1e18d47bc404d800e188c30f8c8708b6108c00b8ed70a8e3ef42508e93009a06dc788404d800e188c30f8c8708b6108c00b8ed70a8e3ef42508e93037a3cc42d3804980023bcc07786230c42155409d96971f62182c2b68fbe802f001c311861f02e6005c7e1845f084639ac0154029836a3c4200bc0170b323ed200bc61f0c46001c00b8029084500ae7da80298942127c74981bf1f79005e036845b08a63ed47d880c702e607147bc847900023bcc00b82e304f23e340678f64802f189431080ff1d26005c7b282d90786092200bc6630c7d001e0038f31109a1f2c0008ef3002e3ee40158ed702e6012407680ef00fa00a47bc8fb51eca3c44088835d1f1901260038f31109e1f7c00084491de500be3118621087100ae0038f31002e3ee442787df1b8a001c79888470f9221543fa80011de6018c03280ed01ce03bc7bc8e931f6a044448c83331f1a0d147de80b3098600ac7a84017800e3cc442387c900023bcc00b8ed702161514be5402981ce06cc7494017807a21340038f3100523c440038f3110a2227c00b81b503663ef4749860f094a177a014c7cb00023bcc02586250c463bdc089813d0aba1e1c7df8fb1012e00662798eb8802f213401e80011de6012c31286230a823ef40da8f1102261e1c04981bf1d25001e426803d000e005c7dc8545000a3b5a00bc8550ffe002c42887ad108e213401e80011de6012c03186250c460bcc7da801701ba040407a80fb00de3de475c8e9300e209b413380b901223d947c68f51054e1e1c1b1810b1dad005e1798fb502ee21543ff800b109a216401e86230c420294423885500023bcc02580630c42187c2358a3104ba01bc07280f11d723de472f8cb9041a09ec7e18f651f1a04fc7a8400b80023bcc310845d08b6117c2298fb91f6a3f0c7d8817702060ca40ba8a451eca3e3412f8f50800f211c3e480011de6001cadb8ed6800f213401e800580023bcc02586250c4606e40d68e931e22024c08987868003018c311861f00023eb400280071f7e002c76b81152d06155400b8fb12d1e3ee422e8029084a213c44485a10c020062014c00b1dae045400b8fb12d1e3ee400280011f5a150400cc1bb1f79005e002800b1dae317c0e78eb92d0615540e68f1100023eb4311845306fa037c02b400b800a0734788816900023eb401e86250c46043400581cf1d72012404b87870f1221343da80b71f72005cb9997cf1f69005e0008fad0c4600f400281cd1e22043400581cf1d72012431280970f0e213405b8fb90032218c31085550ae63c047d8400b800a0734788810d00023eb403186212a9a1554005885b1e023ec42b98fb90a8a576405b400b800a0734788810d00023eb401e86250c46213c05b8fb90ae601ac7d88547009e3ef43c48093037a3a4a003c00502d200047d6862103a60edc62f954d0f5e3ec476b85551f72115c12a9715014100160008fad007a18943118f31000a002c76b80071f7e07940ed8eb91e2201240708097021a1e1c7634007802e001c798860b0c123ed47dc84750b5d005e0058ed7000e001479880011f5a188c310861f0aaa05140a180171f7e182c3048fb51f725a3c7d8804f08a6095442d8859109e108c24c86352f763de47e1826f1521005e0058ed7000a00047d680630c3e15c40ed857b1f723c447d88545021a04aa005c0051e6200047d68621022a5a0c2aa800b1f7e15c40f281e703b60d2c2bb857b1f723ae47d48f111f621174070809704aa21243db96e312b25c8c1698f791eca4e74177837880175a0c2aa8167022a001c79880011f5a00f403186210c1618243028fb51f723ef423a968f2f6215ac7d882ef273a5eec0df804f08a609547c6800b1d26216403b8c2301ce1e42003c02f1e22001c76b9683002e15540148fb0800f00140178f1103ae3ae40008fad000e3ee422e8f3100c6028442787df1d5900be0008fad000e3ee422e8f31005e3b5c2a280a12ba6028a017c0011f5a001c7dc845d00c6) (q (ReplayFast.packedGroup 6 0x29c444d851f0b7a1a646bd890f119e1bf4286866f0c92242c99c887d0f3205fc022861700922a04b158ba8809301a46b6978d00fe153420a873528fe3732022c5b90efe14342828d7b12164ce430988c9008658ac034978d1406281c09c8b31195e17f410291b8808716342dc8bc517ba2b2c2f385fd040a180a01ec5b90056175c538877f0bda35ec48593390f321b8413786f70c2a554c60f84650b2e03b4020803d03f225844b2940e808319bc6a58d690bce54b4bc18206807b58ac03481f92f1a1f845018a0706a500ae3bf85b90bda35ec5ea890b2672356c1dc82b480431dfc37085b90d8e141c01085ed14e200ac23f897315321764061889b10d600f422f94a9077612b42de86152aa6233c057870f01ce058c2948947060e09bc14382a92a7239d44b240218efe16e428386c70dc200fc0078be7051601046bd80c3121e242c488866f10d2233c99c87990a5258ac034808f03e618541ca952d1c960084722947f082a12ac15789131a3501062dc8b150bde386c020884b1a3501065f386e1121e242c46793392c5e14a4b15866f060e0c0c034952d13de0fa437780d90746523a01fc0231ae900ee3378e1e80733d6c6dd40379a5e2c1c0028cdd1cd234b468a87431a3e00b467e403199fa5e34677800f12fe347c2ee85071832342c0028cdd1a5a1d0c3ae802d006100ce2f2840e806334a4c908d14805f0e941d18072805b147c2f685d71d4223d443a87311cca070c0d493e5000e1534138832b066e57ea015c47f0bb2141cc4583ba805307d40f94019889a0bd4bd2401787ca2eba006c03f158d002e3b881a4800f1dbc51e400585be008a000c0011de6001476b810b00163ee40038fad002e18840208fb100525e5c749400b802e002c75c802b1f62000477980051dae188c31084e71f7e158421f88630faa23c2005c00b1d26000477980051dae042c00c804b001900ae0058e930053000477980051dae042c00c80170096138c75c800d81be0244027400b800a3b5c0008ef30016218c3ea804d11e1002e0038fad002e5e5c7d88ef1005a002c7e18459005d002e00b80071f5a5dd415380ff000a3b5c0008ef32e523d4400587f30f8a24641a88f8d02f20bea005c0051dae189430f8a472c023d944cb8f8c800b00140038f3d1f59001600b80071f5a00047798fb90056003474980051f7a56947d88457001606ec4318f310faa3bdc014400d8056005c0038fad00023bccbcb81b903663ec47988f1108ae0dac00540058baa005c0038fad015e00347a8800504fa00da002c5d5015e00347a88031000e3eb40008ef30c4a18847c680051f8656e43218033081a102473f86411f620ac422b800b132a21847b287ff18d10016015801900c60234053860f118a00147984031802e001c7d6825d006e3e34138826d04c63f0c7bc8f652b7200c4176403782e2579c08b974f038d00360038fad002e11bc006826704d23de47c6810507950036006860f006e3cc2006c02b00c600347e18465011a3e3401c888d025900e600c80071f5a005c23780011de6012c0319399155203741e58f78801b006400b80071f5a0004779804b0c4a188c31080391f1a0034798810302de06b40218f111eca044c049985d04bd00360158019002e001c7d680011de6012c03180e7001a05047d8838101063d9201cc02b0032001c7d6801708de0004779804b00c605c40ba82e3038a3cc406e8f79001a07ec7d880bd0fbd00de022802b00320004779804b0c4a188c089809311d500ae00b80011de6156c2ae8fbf09be3ec200cc0071f5a005c01c8ed700763d4401b8e9300323ee407f84c10c420d6423780011de65e5c11880892b0a3ec403a8ca71f8615747c687611495006607f846f02e608c40394017800e3eb40008ef31f6a005c7dc847100563cc40778019007200dc76b8e9302e606cc78881bf1f7a1844a4a969680333ed40158f3101de005c7dc80071f5a000477980630c4600647df860b00923b5c08581fb0fba1f7c3f188590f961fbc4388c612d723ec42aa805080933ed40158f3100323efc0298e930092001c7d680171f7211c40008ef302e606d47de949506290066024802b1e62005c7dc8fb5020e18447de81b51dae169c00b8fb91f6a000477985550ada00647d840539f6a00ac7988049000e3eb40db8fbd0c22005c7dc81b31dae0004779810b01de018c75d87dd0fbe1f8c3e587ef10e25ae42aa80591f620146204974d09321f9cc39806d1f8656e4ba88052809b15542d340499f6a00047798f110226012475c809700a101260158f3100023bcc7888fb501de018c34d86a500ae024c749804d0f821f6402486111d765bec3ee88a100b23ec42798fbf0b6a17cc489818680b33ed40158f3100c63aec3ee88590c46188422a8438809300ac79880011de63ed407780071f5a005c7dc84710d461c143878fbd098e06fcba68ed71f62028c22a80190a9201242b0887527ee20c42de85a9030e3e346d9987a80af00047798113009618943118789009b1f7c0158f3100023bcc7da80ef089100ae0038fad002e3ee423882d08033188c3108c5c802f005c7988fb500323b5c0008ef30056044c022402b9f6a005c79880191dae013475c802b00ae06b402f8f1080570004779855b00563efa02bc0011de6012c3128623025e1f3402b8788809b) (ReplayFast.packedGroup 6 0x4c8407493c7086a20945a4401b8e621d0c2f680070a3e06a41938ea107220db443a9854803339942eb80118e661d0c3b685ed0a3e2a8c11a870f0e22011a005c28b0cee0cac1e88119005625c445d817d024620240e480af05490006007801b005e004400f800d0002016c00c800b1b110066007801f0022000402d802f003600340108106801762640834001801e007c0068001177201545eb4001801a007c00d86d1020e00bcbe1800f0046056439d8011093200646ae8ca503e60a2c1e8803f00022d0c102800b0052067c01e40298b1a1d5c2f482bd07622c140e2819f04720bda005cb43007e1d5c6528d5d09320ec46828a2d0cde1d2428d800a8033006c0178107001a007c00797c3002200a40e18c79001a007c00d8011005e003cbe1810700520cac00c40298a0e008c0ac84991aee00fc49c952d27da17a4b408f353066627200cc6d1001a007c00d8107005e5f0c00780232f06175439d801100520f4400087711cca141c0ac851f007e24e41d685e9063e4fb40cf801905ea56c49ce95f305750046008802f803e09ca008c01b003e003402086d1020e003cbe18507004600a40ac803f0022357449c80330bd214bc79a4011801a007c00d810700760104be18029001e008c01f815900220db439489d915ad0046006801f0036041c02085072f86003c011815909321cf43688029007e07c4343866f0eae11fcbc185d50d8e0e441d283f307f600bcbdd804307061bb426780d101920ac41808011064e0cf4af1844b0066068c20a85871a0a08fc25481370e92219c413838a808711fc3b785070d8e1b8c14686f907e2237c47e88d30e0a1c243b24041801e00ec00d801f001a041c02080290bca090c56b403b8036007c006800f020e00ec0218041808216cc011803f0a0e056423f876f0d8e357470381851896067c56b40438076006c083800d001e1cf40218e0703e61cbc33b85e50eee1ab435880451c1a239447088b51f924d046f44045808a1c843ab85d1035a000a022c73d26a601141fe835f063a000a022c133026262bc19f8729067606440cc81ad03c2000c225831113ce08642398bf0808700ec00d8107003e0034020d8991a2500ee00d8107001a007cbe1803b005200fe2af8f751bd100ee006801f0036041cbe1800f004605643688131007e00cc01d8d5c807f007c014403b801e003400f801b020e04c436897c3004605640198bd705165e0c0da873d093207c41288687168600ec2dd803d870608e4371805c80771d5c00d84990bd25914c4e85bb1dbd00ce283873d093224e42f48f3515ae3134375852d09260b2a011c5070d8e188433a86df0eba23946ae8bd703e6237c3b8828b269d0086c4c80228037007c9de801b004200344ed873b1c0e008e0e180368043006c00f8d892cf2353200dc01f0042353400f80231aee5e3400d4023803e17846c98023268235aa011c00d0e8e007c2f18c8b0bc236042c981ed126e088420a82931771008600f802100465e3400d80288047007c9de40218bca003c317801f001a0084030802300b6070cc788d1080570cac08c828b07a263f2011d3410319008600f8061001e18bc00f805b001a1d1c3b88e650a3a00846ec8c9706561d7a010c5e50aaa000c28e800d03861d1c00786d709164d1c0d784d518f22eac20a80ac801b00340108b7a801b003c0068021159500362dc8021005600340118032801b001401080bb0efe00ac0ef93c712164ce400685e300d258ac5904033801a1794010800500561dfc37085b90272141c05d85b9000607dc7b095528057633c00640238bde2d3a010c00d325200cc006c021005600346d3803e801b003c01585b90bda1dfc3708021004600ec01e851f0bae010c2f3978d00825e0c034800d17d62ea2021cd4b07be33ca020c5b9007a175c28f800f005617b43bf86e10046179cbc6978300d200345f58ce30a3e17b43bf86e10bae01a45f5832b07a2001c6968221244208f4045808703be065417c403d805600840118d5b07be340a01dc77f00561b8401095770b721b1c283847f0bb200941dd8869119e267cb17852904de00ec04a82d50552595a01dc5d908fe0eec36386e10962251c702870918b100ae01080230efe16e46ca8e53001e00ac6028ddb0d92141c23f85d91c2600f40208e7300760eac94f889910d2285c42984a8807716e43bf80230042394c0158ddb001e30147098507007a00045bd8d95051600ec73c86df103a05f42dd8eaa8083394c2ec847f0a0e362c07c8b151cf200ee0cf8eaa804355dc011877f0b7200846ca8e53001e30140158ddb0a0e384c01d803d8bb238d4608947d0bd6224a01dc47f05161b2401d8e790c421b7c9f1881d11ba2dec0be85290b761faa01dd52d27da19bc11f880b18da067c5bd402b8bce5e34bc1801b1ce50086011877f004200ac01f8dbb001e179cbc68be72f0607cc0348e4507a224d49dd880d007500ae007877f0b7217b46bd890f119e5124538889b0dc200ac28f85d70b7a1a6401e86fb0df214140208d4b0bce5e34bc18a26808316e4324817d0bae29c428f877f0bda35ec485933910fa0104034962b0e722f142f386d7112a1054021854880831dfcbc68bc502722cc418485bb010900f601e85b90056175c3bf80451a9601042f38555299e07dc00140458b721dfc37085d70bda))) (q (ReplayFast.packedGroup 4 0x2e00d8005002a0034000830d001a000400989db0012179c39d83130586007c055800b006d007e57d97d91635006e00282c3001a00040028e610e861b8428386c701ae39943ae801b150631647c08b01055a64845b4401b800a00340008e61004a5f0c1cf4015800a00040068e610002003400a80ab00363404006800101562c2c3a1802d1cd2087200dc00d00020054055801b0e86003c0549405121e233cb17867700625f0c01281f2801f1b1c28380010dc20034055800f0bda17bc00f8d0703e62c0c5d1875d006a096c0cf83a6803f003400080ab0e865f0c00f80371cca2a0a00ac01b00021cf40068743002a1794be187770d621b0c01480230bd217bc15585cb067614ac0138d6280471d0c05494051aaa008c4874029802a39a4161401580360004006802919c208746ac85ed0e860054a41402980365e34000800d003a07cc05480212bc9007600086e1001a1d0c2f6847f27b6007401283bb1aaa008e46783c680375e34000800d00460ad473280291a82175c00d402988160002011d78d000204e40068743056a00b4c6780388043003400087430eda095c6a085070d8e00844879335278e09ac2f483db162e067c37781dd080900863638001001a233c1ce8526803f02ac3a185ef15fe33dcc908cff0cea58bc47088dd1182) (q (ReplayFast.packedGroup 3 0x34000800b1cd2000c0028007001207cc01c80a91f02003c01082908013000400386e1001a000c00a80050e860024732802d18b2175c0088c7a80130004003800d0976242c9f0890f0bda1b840018015000a002415a801708fe00742ec947b0ad20e1a003c00d0002002c00a8e69000a07a410e87310e86001a001c00b002a08140028009001a00043a186d713b6179c73080030e361cb439d991b002607a410e8007800e00b4a728ce0802739843708013006e0dbc0558d550032320a009c97f1cc21d0c33b80131cca4f9449b88fd082a233c1118894802719dc370801703e617b425d89d90bfa243c344898525a1) (ReplayFast.packedGroup 0 0x400680051cc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36654 : (runProg 6 (evenMask 217) (s36654,get4 s36654 0) p36654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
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
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h91 h96 h103 h106 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u126 (R u96 (R u78 Z1542 78) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s36654 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,Z6719,(R u1 Z4 1)⟩,⟨(R (R Z783 u15 15) u32 32),(R Z4500 u120 120),Z7492,(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5187 u120 120) u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2455,(R Z5774 u106 106),Z2455,Z2455⟩⟩,⟨⟨(R u68 Z168 68),Z3716,Z6932,(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),(R (R Z4669 u112 112) u127 127),Z7662,(R u68 Z1013 68)⟩,⟨(R u53 Z1881 53),(R Z5333 u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2684,Z5954,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z377 68),Z3866,Z7140,(R u68 Z377 68)⟩,⟨Z1179,(R (R Z4957 u15 15) u91 91),Z7833,Z1179⟩,⟨(R u103 Z2028 103),(R (R (R Z5469 u91 91) u106 106) u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2885 u64 64),Z6218,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z619,(R Z4238 u120 120),Z7404,Z619⟩,⟨Z1349,(R Z5066 u112 112),Z1349,Z1349⟩,⟨Z2236,(R (R Z5571 u112 112) u127 127),Z2236,Z2236⟩,⟨(R Z3234 u64 64),Z6470,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3568,Z6787,(R u65 Z24 65)⟩,⟨Z882,(R Z4566 u106 106),(R Z7527 u94 94),Z882⟩,⟨Z1734,(R Z5216 u91 91),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5798 u112 112) u120 120),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3750,Z6978,(R u65 Z207 65)⟩,⟨(R u117 Z1067 117),(R Z4696 u120 120),Z7708,(R u117 Z1067 117)⟩,⟨Z1937,(R (R Z5378 u106 106) u120 120),Z1937,Z1937⟩,⟨(R u53 Z2729 53),Z6009,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z436,(R (R Z4095 u15 15) u112 112),Z7195,Z436⟩,⟨(R u96 Z1219 96),(R (R Z4976 u15 15) u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2091 57),(R (R Z5489 u91 91) u112 112),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2937 121),Z6282,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z639,Z4290,Z7427,Z639⟩,⟨(R Z1420 u32 32),(R Z5093 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2264,(R (R Z5668 u106 106) u120 120),Z2264,Z2264⟩,⟨Z3353,Z6519,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3601,Z6826,(R u68 (R u65 Z63 65) 68)⟩,⟨Z928,Z4600,Z7567,Z928⟩,⟨(R u103 Z1792 103),(R (R Z5270 u106 106) u112 112),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2601,Z5823,Z2601,Z2601⟩⟩,⟨⟨(R u78 Z268 78),Z3787,Z7027,(R u78 Z268 78)⟩,⟨Z1115,(R (R Z4911 u15 15) u106 106),(R Z7754 u94 94),Z1115⟩,⟨Z1963,(R (R Z5400 u112 112) u124 124),Z1963,Z1963⟩,⟨(R (R u117 Z2752 117) u125 125),Z6078,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z518 u15 15),Z4142,(R Z7252 u94 94),(R Z518 u15 15)⟩,⟨(R u121 Z1280 121),(R (R (R Z5018 u15 15) u106 106) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2147,Z5524,Z2147,Z2147⟩,⟨Z2999,Z6329,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4346 u91 91),(R Z7446 u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1473,Z5132,Z1473,Z1473⟩,⟨Z2319,(R Z5688 u112 112),Z2319,Z2319⟩,⟨Z3413,(R Z6558 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3649,Z6861,(R u4 Z147 4)⟩,⟨(R u4 Z976 4),(R Z4635 u120 120),Z7624,(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R (R Z5297 u112 112) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2648,(R (R Z5846 u112 112) u127 127),Z2648,Z2648⟩⟩,⟨⟨(R u4 Z339 4),Z3828,Z7079,(R u4 Z339 4)⟩,⟨Z1153,(R (R Z4933 u15 15) u120 120),Z7785,Z1153⟩,⟨(R u103 Z2009 103),(R (R Z5427 u91 91) u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2808 53),Z6146,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4177 u124 124),Z7290,(R u4 Z563 4)⟩,⟨Z1322,(R (R Z5037 u15 15) u112 112),Z1322,Z1322⟩,⟨Z2207,(R Z5552 u112 112),Z2207,Z2207⟩,⟨Z3072,Z6402,Z3072,Z3072⟩⟩,⟨⟨Z747,(R Z4406 u120 120),Z7466,Z747⟩,⟨Z1568,(R Z5165 u112 112),Z1568,Z1568⟩,⟨(R u126 Z2382 126),(R Z5755 u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3471,Z6638,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3534,Z6744,(R u1 Z9 1)⟩,⟨Z811,(R Z4504 u124 124),(R Z7502 u94 94),Z811⟩,⟨(R u65 Z1689 65),Z5194,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,(R (R Z5779 u106 106) u120 120),Z2461,Z2461⟩⟩,⟨⟨(R u68 Z172 68),Z3726,(R Z6936 u94 94),(R u68 Z172 68)⟩,⟨(R u53 Z1027 53),Z4673,Z7673,(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),(R Z5337 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2713 u120 120) u124 124),Z5970,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨Z387,Z3881,Z7163,Z387⟩,⟨Z1186,(R (R Z4961 u15 15) u91 91),Z7838,Z1186⟩,⟨Z2046,(R (R Z5474 u91 91) u112 112),Z2046,Z2046⟩,⟨(R u57 Z2920 57),Z6238,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4252 u127 127),Z7408,(R (R Z623 u14 14) u15 15)⟩,⟨Z1364,Z5076,Z1364,Z1364⟩,⟨Z2240,(R Z5576 u127 127),Z2240,Z2240⟩,⟨Z3319,Z6482,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3582,Z6791,(R u65 Z28 65)⟩,⟨Z895,(R (R Z4573 u106 106) u120 120),Z7537,Z895⟩,⟨Z1744,Z5227,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5803 u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3760,(R Z6996 u94 94),(R u65 Z214 65)⟩,⟨Z1079,(R Z4705 u127 127),Z7724,Z1079⟩,⟨Z1945,(R Z5383 u112 112),Z1945,Z1945⟩,⟨(R u53 Z2735 53),Z6030,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4106 u15 15) u120 120),Z7199,(R Z461 u14 14)⟩,⟨(R u57 Z1239 57),(R Z4994 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),(R Z5494 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),Z6301,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z645,(R Z4302 u124 124),Z7431,Z645⟩,⟨Z1447,(R (R Z5099 u91 91) u124 124),Z1447,Z1447⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5673 u112 112),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3372,(R Z6533 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3620,Z6836,(R u4 (R u1 Z89 1) 4)⟩,⟨Z940,(R Z4608 u120 120),Z7586,Z940⟩,⟨(R u103 Z1803 103),(R (R Z5274 u106 106) u124 124),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2608,(R Z5828 u120 120),Z2608,Z2608⟩⟩,⟨⟨Z281,Z3795,Z7038,Z281⟩,⟨(R Z1124 u94 94),(R (R Z4917 u15 15) u120 120),(R Z7759 u94 94),(R Z1124 u94 94)⟩,⟨Z1969,(R Z5405 u124 124),Z1969,Z1969⟩,⟨(R u53 Z2757 53),Z6094,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z541,Z4158,Z7261,Z541⟩,⟨Z1291,(R Z5023 u15 15),Z1291,Z1291⟩,⟨Z2157,(R Z5528 u120 120),Z2157,Z2157⟩,⟨(R u57 Z3003 57),Z6342,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4358 u91 91) u124 124),(R Z7450 u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5148 u106 106),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2336,Z5693,Z2336,Z2336⟩,⟨Z3420,Z6573,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3675,Z6875,(R u4 Z155 4)⟩,⟨(R u4 Z984 4),(R Z4648 u127 127),Z7639,(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),(R (R Z5307 u120 120) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2662,(R Z5853 u120 120),Z2662,Z2662⟩⟩,⟨⟨(R u4 Z346 4),Z3835,Z7090,(R u4 Z346 4)⟩,⟨Z1160,(R Z4938 u15 15),Z7791,Z1160⟩,⟨(R u103 Z2013 103),(R Z5445 u91 91),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2821 53),Z6170,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4186 u127 127),Z7315,(R u68 Z577 68)⟩,⟨(R Z1335 u94 94),(R Z5042 u15 15),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2216,(R Z5556 u124 124),Z2216,Z2216⟩,⟨(R Z3077 u64 64),Z6418,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z751,(R Z4420 u127 127),Z7471,Z751⟩,⟨(R u96 Z1587 96),(R Z5171 u127 127),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2401,(R (R Z5760 u106 106) u127 127),Z2401,Z2401⟩,⟨Z3477,Z6658,Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,Z6759,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4556 u106 106),(R Z7512 u94 94),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5204 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2469,(R (R (R Z5785 u106 106) u120 120) u127 127),Z2469,Z2469⟩⟩,⟨⟨(R u1 Z176 1),Z3732,Z6942,(R u1 Z176 1)⟩,⟨(R u53 Z1043 53),(R Z4679 u120 120),Z7680,(R u53 Z1043 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5356 u112 112),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R (R Z2717 u120 120) u124 124),Z5986,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z396 1),Z3885,Z7184,(R u1 Z396 1)⟩,⟨Z1198,(R Z4967 u15 15),Z7849,Z1198⟩,⟨(R Z2053 u39 39),(R (R Z5480 u91 91) u127 127),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2927 57),(R Z6253 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4275 u106 106),Z7417,(R u78 Z629 78)⟩,⟨Z1394,(R Z5081 u112 112),Z1394,Z1394⟩,⟨Z2245,(R (R Z5581 u120 120) u124 124),Z2245,Z2245⟩,⟨Z3327,Z6497,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z6800,(R u65 Z32 65)⟩,⟨Z903,(R (R Z4578 u106 106) u124 124),Z7544,Z903⟩,⟨(R Z1763 u106 106),(R Z5234 u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2576,(R (R Z5811 u120 120) u124 124),Z2576,Z2576⟩⟩,⟨⟨Z232,Z3775,Z7005,Z232⟩,⟨Z1093,(R (R Z4718 u120 120) u127 127),(R Z7735 u94 94),Z1093⟩,⟨Z1950,(R Z5390 u112 112),Z1950,Z1950⟩,⟨(R u117 Z2740 117),Z6046,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4112 u15 15) u124 124),Z7220,(R u78 Z472 78)⟩,⟨(R u57 Z1248 57),(R (R Z4999 u15 15) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R (R Z5499 u91 91) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2949 57),(R Z6309 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4312 u127 127),Z7437,(R u78 Z682 78)⟩,⟨Z1458,(R Z5108 u112 112),Z1458,Z1458⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z5679 u127 127),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3378,(R Z6541 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3635,(R Z6843 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z956,(R Z4620 u127 127),(R Z7595 u94 94),Z956⟩,⟨Z1818,(R Z5285 u112 112),Z1818,Z1818⟩,⟨Z2613,(R (R Z5834 u120 120) u127 127),Z2613,Z2613⟩⟩,⟨⟨Z310,Z3801,Z7068,Z310⟩,⟨(R Z1128 u94 94),(R (R Z4922 u15 15) u91 91),(R Z7766 u94 94),(R Z1128 u94 94)⟩,⟨Z1973,(R Z5411 u127 127),Z1973,Z1973⟩,⟨(R u126 (R u117 Z2784 117) 126),Z6118,(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩⟩,⟨⟨Z546,Z4166,Z7275,Z546⟩,⟨Z1302,(R (R Z5028 u15 15) u127 127),Z1302,Z1302⟩,⟨Z2161,(R Z5543 u106 106),Z2161,Z2161⟩,⟨(R u57 Z3013 57),(R Z6361 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z737,(R Z4382 u106 106),Z7456,Z737⟩,⟨Z1505,(R Z5152 u106 106),Z1505,Z1505⟩,⟨(R Z2346 u125 125),(R Z5698 u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,Z6594,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3692,Z6896,(R u68 Z160 68)⟩,⟨(R u4 Z990 4),(R Z4653 u112 112),(R Z7647 u94 94),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),(R (R Z5320 u91 91) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2667,(R (R Z5859 u120 120) u127 127),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z353 4),Z3841,Z7120,(R u4 Z353 4)⟩,⟨Z1165,(R (R Z4945 u15 15) u112 112),Z7808,Z1165⟩,⟨(R u103 Z2020 103),(R (R Z5450 u91 91) u120 120),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2865,Z6186,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z586 68),(R Z4196 u91 91),Z7384,(R u68 Z586 68)⟩,⟨(R Z1339 u94 94),(R (R Z5047 u15 15) u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2222,Z5561,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6438,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z755,(R Z4476 u106 106),Z7476,Z755⟩,⟨(R u96 Z1638 96),(R (R Z5175 u112 112) u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2413,(R (R Z5764 u106 106) u120 120),Z2413,Z2413⟩,⟨Z3491,Z6674,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,Z6782,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z4560 u106 106),Z7520,(R u65 Z851 65)⟩,⟨Z1723,(R (R Z5212 u91 91) u106 106),Z1723,Z1723⟩,⟨(R Z2478 u64 64),(R Z5792 u120 120),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u1 Z192 1),Z3738,Z6954,(R u1 Z192 1)⟩,⟨(R u117 Z1059 117),(R Z4690 u127 127),(R Z7695 u94 94),(R u117 Z1059 117)⟩,⟨Z1924,(R Z5373 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2724 53),Z5994,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4068 u15 15),Z7190,(R u65 Z422 65)⟩,⟨(R Z1208 u32 32),(R (R Z4972 u15 15) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5484 u91 91) u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2932 121),Z6266,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4284,Z7423,(R u78 Z634 78)⟩,⟨Z1410,(R Z5085 u124 124),Z1410,Z1410⟩,⟨Z2256,(R Z5664 u106 106),Z2256,Z2256⟩,⟨Z3337,Z6510,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3595,Z6815,(R u4 (R u1 Z37 1) 4)⟩,⟨Z914,(R (R Z4588 u106 106) u127 127),Z7557,Z914⟩,⟨(R Z1788 u39 39),(R Z5255 u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2584,(R Z5818 u112 112),Z2584,Z2584⟩⟩,⟨⟨Z251,Z3782,Z7018,Z251⟩,⟨Z1103,(R (R Z4728 u124 124) u127 127),(R Z7744 u94 94),Z1103⟩,⟨Z1957,(R Z5396 u127 127),Z1957,Z1957⟩,⟨(R u117 Z2745 117),(R Z6061 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z503,Z4126,Z7242,Z503⟩,⟨(R u121 Z1268 121),(R (R (R Z5014 u15 15) u106 106) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2138,(R (R (R Z5505 u91 91) u120 120) u127 127),Z2138,Z2138⟩,⟨(R u57 Z2956 57),Z6318,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4341 u91 91) u112 112),Z7441,(R u78 Z689 78)⟩,⟨Z1469,(R Z5114 u127 127),Z1469,Z1469⟩,⟨Z2310,(R Z5683 u120 120),Z2310,Z2310⟩,⟨Z3386,(R Z6549 u94 94),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3642,Z6850,(R u4 Z143 4)⟩,⟨(R Z968 u91 91),Z4628,Z7607,(R Z968 u91 91)⟩,⟨(R u4 Z1828 4),(R Z5292 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2635,(R (R Z5840 u112 112) u124 124),Z2635,Z2635⟩⟩,⟨⟨(R u103 Z327 103),Z3808,Z7073,(R u103 Z327 103)⟩,⟨Z1135,(R Z4928 u15 15),Z7777,Z1135⟩,⟨(R u103 Z2004 103),(R Z5423 u91 91),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u126 (R u117 Z2788 117) 126),(R Z6130 u94 94),(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩⟩,⟨⟨(R u4 Z555 4),Z4171,Z7283,(R u4 Z555 4)⟩,⟨Z1312,(R (R Z5032 u15 15) u120 120),Z1312,Z1312⟩,⟨Z2195,(R (R Z5547 u106 106) u120 120),Z2195,Z2195⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6374,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z743,(R Z4394 u112 112),Z7462,Z743⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z5157,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2350,(R (R Z5704 u120 120) u127 127),Z2350,Z2350⟩,⟨Z3443,Z6614,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3710,Z6912,(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),(R (R Z4659 u112 112) u120 120),Z7655,(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),(R (R Z5326 u91 91) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2679,(R (R Z5867 u124 124) u127 127),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z367 68),Z3860,Z7126,(R u68 Z367 68)⟩,⟨Z1172,(R (R Z4951 u15 15) u127 127),Z7819,Z1172⟩,⟨(R u103 Z2024 103),(R (R Z5465 u91 91) u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2880 u64 64),Z6206,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4226 u112 112),Z7399,(R u68 Z592 68)⟩,⟨Z1344,(R (R (R Z5053 u15 15) u120 120) u127 127),Z1344,Z1344⟩,⟨Z2230,(R Z5566 u112 112),Z2230,Z2230⟩,⟨Z3230,(R Z6453 u94 94),Z3230,Z3230⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4490,Z7481,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1649 96),(R Z5182 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2440,(R (R Z5769 u106 106) u112 112),Z2440,Z2440⟩,⟨Z3500,Z6682,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3527,Z6725,(R u1 Z5 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R Z4501 u124 124),Z7496,(R (R Z784 u14 14) u32 32)⟩,⟨(R u1 Z1663 1),(R (R Z5189 u120 120) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2456,(R (R Z5775 u106 106) u120 120),Z2456,Z2456⟩⟩,⟨⟨(R u68 Z169 68),Z3719,Z6933,(R u68 Z169 68)⟩,⟨(R u68 Z1015 68),(R (R Z4670 u112 112) u127 127),Z7665,(R u68 Z1015 68)⟩,⟨(R u53 Z1888 53),Z5334,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2689,Z5958,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z378 68),Z3868,Z7158,(R u68 Z378 68)⟩,⟨Z1180,(R (R Z4958 u15 15) u91 91),Z7834,Z1180⟩,⟨(R u103 Z2029 103),(R (R (R Z5470 u91 91) u106 106) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2914 57),Z6222,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4239 u120 120),Z7405,(R (R Z620 u14 14) u15 15)⟩,⟨Z1358,(R Z5072 u127 127),Z1358,Z1358⟩,⟨Z2237,Z5572,Z2237,Z2237⟩,⟨(R Z3235 u64 64),Z6473,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3570,Z6788,(R u65 Z25 65)⟩,⟨Z885,(R Z4567 u106 106),Z7533,Z885⟩,⟨Z1735,(R Z5217 u91 91),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5799 u112 112) u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3756,Z6986,(R u65 Z208 65)⟩,⟨(R u117 Z1069 117),(R Z4697 u124 124),Z7718,(R u117 Z1069 117)⟩,⟨Z1939,(R (R Z5379 u106 106) u124 124),Z1939,Z1939⟩,⟨(R u53 Z2731 53),Z6010,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z440,(R (R Z4096 u15 15) u112 112),Z7196,Z440⟩,⟨(R u96 Z1222 96),(R (R Z4978 u15 15) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2093 57),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2938 121),Z6286,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z640,Z4293,Z7428,Z640⟩,⟨(R u96 Z1431 96),(R Z5094 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2266,(R (R Z5669 u106 106) u124 124),Z2266,Z2266⟩,⟨Z3355,Z6521,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3602,Z6827,(R u68 (R u65 Z64 65) 68)⟩,⟨Z932,Z4602,Z7574,Z932⟩,⟨Z1793,(R Z5271 u106 106),Z1793,Z1793⟩,⟨Z2602,(R Z5824 u120 120),Z2602,Z2602⟩⟩,⟨⟨(R u78 Z269 78),Z3789,Z7028,(R u78 Z269 78)⟩,⟨Z1118,(R Z4912 u15 15),(R Z7755 u94 94),Z1118⟩,⟨Z1965,(R (R Z5402 u112 112) u127 127),Z1965,Z1965⟩,⟨Z2753,Z6082,Z2753,Z2753⟩⟩,⟨⟨Z526,Z4143,(R Z7253 u94 94),Z526⟩,⟨(R Z1282 u91 91),(R (R (R Z5020 u15 15) u106 106) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2149,(R Z5525 u112 112),Z2149,Z2149⟩,⟨(R u57 Z3000 57),Z6330,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4349 u91 91),(R Z7447 u94 94),(R u78 Z700 78)⟩,⟨Z1485,(R Z5134 u120 120),Z1485,Z1485⟩,⟨Z2320,(R (R Z5689 u112 112) u120 120),Z2320,Z2320⟩,⟨Z3415,(R Z6561 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,Z6865,(R u4 Z152 4)⟩,⟨(R u4 Z978 4),(R Z4636 u120 120),Z7625,(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),(R Z5300 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2649,(R (R (R Z5847 u112 112) u120 120) u124 124),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z340 4),Z3829,Z7080,(R u4 Z340 4)⟩,⟨Z1155,(R (R Z4934 u15 15) u124 124),Z7787,Z1155⟩,⟨(R u103 Z2010 103),(R (R Z5428 u91 91) u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2810 53),Z6149,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4178 u124 124),Z7295,(R u4 Z564 4)⟩,⟨Z1328,(R (R (R Z5038 u15 15) u112 112) u120 120),Z1328,Z1328⟩,⟨Z2210,Z5553,Z2210,Z2210⟩,⟨(R Z3073 u64 64),Z6406,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z748,(R Z4407 u120 120),Z7468,Z748⟩,⟨Z1571,Z5166,Z1571,Z1571⟩,⟨(R u78 Z2383 78),(R Z5756 u106 106),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3472,Z6642,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3536,Z6745,(R u1 Z10 1)⟩,⟨(R u1 Z814 1),(R Z4509 u127 127),Z7507,(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5199,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,(R (R Z5780 u106 106) u124 124),Z2463,Z2463⟩⟩,⟨⟨(R u68 Z173 68),Z3727,Z6939,(R u68 Z173 68)⟩,⟨(R u53 Z1032 53),Z4674,Z7674,(R u53 Z1032 53)⟩,⟨(R u117 Z1905 117),(R Z5339 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2714 u120 120) u124 124),Z5974,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),Z3882,Z7164,(R u1 Z389 1)⟩,⟨Z1189,(R (R (R Z4962 u15 15) u91 91) u120 120),Z7843,Z1189⟩,⟨Z2047,(R Z5475 u91 91),Z2047,Z2047⟩,⟨(R u57 Z2921 57),Z6242,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4258,Z7409,(R u78 Z626 78)⟩,⟨Z1365,(R Z5078 u106 106),Z1365,Z1365⟩,⟨Z2241,(R Z5577 u120 120),Z2241,Z2241⟩,⟨Z3321,Z6486,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3583,Z6795,(R u65 Z29 65)⟩,⟨Z897,(R (R Z4574 u106 106) u120 120),Z7540,Z897⟩,⟨(R Z1760 u106 106),(R Z5228 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5804 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3761,(R Z6997 u94 94),(R u65 Z218 65)⟩,⟨Z1087,(R Z4708 u127 127),Z7727,Z1087⟩,⟨Z1946,(R Z5386 u120 120),Z1946,Z1946⟩,⟨(R u53 Z2736 53),Z6034,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4107 u15 15) u120 120),Z7200,(R Z462 u14 14)⟩,⟨(R u57 Z1242 57),(R (R Z4995 u15 15) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),(R (R Z5495 u91 91) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u121 Z2945 121) u125 125),Z6302,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z651,(R Z4303 u124 124),Z7432,Z651⟩,⟨Z1450,(R (R Z5101 u91 91) u127 127),Z1450,Z1450⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z5674,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3373,(R Z6534 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3629,(R Z6839 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z941,(R Z4609 u124 124),(R Z7588 u94 94),Z941⟩,⟨Z1805,(R (R Z5276 u106 106) u127 127),Z1805,Z1805⟩,⟨Z2609,(R Z5829 u124 124),Z2609,Z2609⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3797,Z7042,(R (R Z303 u15 15) u39 39)⟩,⟨Z1125,(R (R Z4918 u15 15) u124 124),(R Z7760 u94 94),Z1125⟩,⟨Z1970,(R Z5407 u127 127),Z1970,Z1970⟩,⟨(R u53 Z2759 53),Z6102,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z543 u91 91),Z4160,Z7262,(R Z543 u91 91)⟩,⟨Z1293,(R Z5024 u15 15),Z1293,Z1293⟩,⟨Z2158,(R Z5529 u124 124),Z2158,Z2158⟩,⟨(R u57 Z3010 57),Z6350,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4359 u91 91) u124 124),Z7453,(R (R u78 Z704 78) u94 94)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5149 u106 106),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2342 u125 125),(R Z5694 u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3422,Z6578,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3677,Z6878,(R u4 Z156 4)⟩,⟨(R u4 Z986 4),(R Z4649 u112 112),Z7641,(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),(R (R Z5309 u120 120) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2663,(R Z5854 u124 124),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z347 4),Z3837,Z7093,(R u4 Z347 4)⟩,⟨Z1161,(R Z4940 u15 15),Z7794,Z1161⟩,⟨(R u103 Z2014 103),(R Z5446 u91 91),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6174,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4187 u127 127),Z7337,(R u68 Z580 68)⟩,⟨(R Z1336 u94 94),(R (R Z5043 u15 15) u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2219,(R Z5558 u127 127),Z2219,Z2219⟩,⟨(R Z3078 u64 64),Z6422,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z752,(R Z4473 u106 106),Z7472,Z752⟩,⟨Z1593,(R Z5172 u112 112),Z1593,Z1593⟩,⟨Z2402,(R (R Z5761 u106 106) u112 112),Z2402,Z2402⟩,⟨Z3479,Z6662,Z3479,Z3479⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,Z6761,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z4557 u106 106),Z7514,(R u65 Z843 65)⟩,⟨Z1706,(R Z5205 u124 124),Z1706,Z1706⟩,⟨Z2472,(R (R (R Z5787 u106 106) u124 124) u127 127),Z2472,Z2472⟩⟩,⟨⟨(R u1 Z180 1),Z3733,Z6943,(R u1 Z180 1)⟩,⟨(R u117 Z1053 117),(R Z4680 u120 120),Z7682,(R u117 Z1053 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5359 u120 120),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z5989 u94 94),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3886,Z7185,(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),(R (R Z4969 u15 15) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2055 u39 39),(R (R Z5481 u91 91) u112 112),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2928 57),(R Z6254 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4276 u106 106),Z7418,(R u78 Z631 78)⟩,⟨Z1398,Z5082,Z1398,Z1398⟩,⟨Z2248,(R (R Z5583 u120 120) u127 127),Z2248,Z2248⟩,⟨Z3331,Z6498,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,Z6801,(R u65 Z33 65)⟩,⟨Z908,(R (R Z4580 u106 106) u124 124),Z7548,Z908⟩,⟨(R Z1764 u106 106),(R Z5248 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2580,(R (R Z5813 u120 120) u127 127),Z2580,Z2580⟩⟩,⟨⟨Z244,Z3776,Z7009,Z244⟩,⟨Z1098,(R (R Z4719 u120 120) u127 127),(R Z7736 u94 94),Z1098⟩,⟨Z1951,Z5391,Z1951,Z1951⟩,⟨(R u117 Z2741 117),Z6050,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4118 u15 15) u127 127),Z7224,(R u78 Z478 78)⟩,⟨(R u57 Z1250 57),(R (R Z5001 u15 15) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),(R (R Z5500 u91 91) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2950 57),(R Z6310 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4330 u91 91) u106 106),Z7438,(R u78 Z683 78)⟩,⟨Z1459,Z5109,Z1459,Z1459⟩,⟨Z2295,(R Z5680 u112 112),Z2295,Z2295⟩,⟨Z3382,(R Z6542 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3637,(R Z6844 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z964 u91 91),(R Z4622 u112 112),Z7600,(R Z964 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5288 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2622,(R (R Z5836 u124 124) u127 127),Z2622,Z2622⟩⟩,⟨⟨(R u103 Z317 103),Z3803,Z7070,(R u103 Z317 103)⟩,⟨Z1129,(R Z4923 u15 15),Z7770,Z1129⟩,⟨Z1974,(R (R Z5412 u120 120) u124 124),Z1974,Z1974⟩,⟨(R u117 Z2785 117),Z6122,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4167,Z7278,(R u4 Z548 4)⟩,⟨Z1305,(R (R Z5029 u15 15) u112 112),Z1305,Z1305⟩,⟨Z2162,(R (R Z5544 u106 106) u112 112),Z2162,Z2162⟩,⟨(R u57 Z3014 57),(R Z6362 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z738,(R Z4384 u106 106),Z7457,Z738⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5153 u106 106) u120 120),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2347 u125 125),(R Z5699 u124 124),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3428,Z6602,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3696,Z6902,(R u68 Z161 68)⟩,⟨(R u68 Z999 68),(R Z4655 u112 112),(R Z7649 u94 94),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),(R Z5321 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2668,(R (R Z5861 u124 124) u127 127),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z361 68),Z3854,Z7123,(R u68 Z361 68)⟩,⟨Z1166,(R Z4946 u15 15),Z7809,Z1166⟩,⟨(R u103 Z2021 103),(R (R Z5451 u91 91) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2866,(R Z6193 u94 94),Z2866,Z2866⟩⟩,⟨⟨(R u68 Z587 68),Z4198,Z7386,(R u68 Z587 68)⟩,⟨(R Z1340 u94 94),(R (R Z5048 u15 15) u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2224,(R Z5562 u120 120),Z2224,Z2224⟩,⟨(R u128 (R u126 Z3196 126) 128),Z6442,(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩,⟨⟨Z756,Z4480,Z7477,Z756⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5177 u112 112) u127 127),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R Z2425 u15 15) u39 39),(R (R Z5765 u106 106) u124 124),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3493,Z6677,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z6783 u94 94),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z4562 u106 106) u112 112),(R Z7523 u94 94),(R u65 Z854 65)⟩,⟨Z1724,(R Z5213 u91 91),Z1724,Z1724⟩,⟨(R Z2479 u64 64),(R Z5793 u124 124),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u1 Z193 1),Z3739,Z6967,(R u1 Z193 1)⟩,⟨(R u117 Z1062 117),(R Z4692 u127 127),Z7700,(R u117 Z1062 117)⟩,⟨Z1925,(R Z5374 u106 106),Z1925,Z1925⟩,⟨(R u53 Z2726 53),Z5998,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4084 u15 15) u106 106),Z7191,(R u65 Z424 65)⟩,⟨(R u96 Z1210 96),(R Z4973 u15 15),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2083,(R (R Z5485 u91 91) u124 124),Z2083,Z2083⟩,⟨(R u121 Z2933 121),Z6270,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4286 u112 112),(R Z7424 u94 94),(R u78 Z635 78)⟩,⟨(R Z1415 u32 32),(R Z5087 u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2258,(R (R Z5665 u106 106) u112 112),Z2258,Z2258⟩,⟨Z3341,Z6513,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3596,Z6818,(R u4 (R u1 Z38 1) 4)⟩,⟨Z915,Z4592,Z7558,Z915⟩,⟨Z1789,(R Z5257 u127 127),Z1789,Z1789⟩,⟨Z2585,(R (R Z5819 u112 112) u120 120),Z2585,Z2585⟩⟩,⟨⟨(R Z254 u14 14),Z3783,Z7020,(R Z254 u14 14)⟩,⟨Z1105,(R (R Z4906 u15 15) u91 91),(R Z7746 u94 94),Z1105⟩,⟨Z1959,(R Z5397 u112 112),Z1959,Z1959⟩,⟨(R u117 Z2747 117),(R Z6062 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z514 u15 15),Z4128,Z7243,(R Z514 u15 15)⟩,⟨(R u121 Z1270 121),(R (R Z5015 u15 15) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2140,(R (R (R Z5507 u91 91) u124 124) u127 127),Z2140,Z2140⟩,⟨(R u126 (R u121 Z2977 121) 126),Z6321,(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4342 u91 91) u112 112),Z7442,(R u78 Z691 78)⟩,⟨Z1470,(R Z5128 u106 106),Z1470,Z1470⟩,⟨Z2313,(R Z5684 u124 124),Z2313,Z2313⟩,⟨Z3388,(R Z6550 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3644,Z6851,(R u4 Z144 4)⟩,⟨(R Z969 u91 91),Z4629,Z7613,(R Z969 u91 91)⟩,⟨(R u4 Z1831 4),(R Z5293 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2639,(R (R Z5842 u112 112) u127 127),Z2639,Z2639⟩⟩,⟨⟨Z328,Z3823,Z7076,Z328⟩,⟨Z1137,(R Z4929 u15 15),Z7778,Z1137⟩,⟨(R u103 Z2005 103),(R (R Z5424 u91 91) u112 112),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2789 117),Z6134,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4173 u120 120),Z7284,(R u4 Z557 4)⟩,⟨Z1313,(R (R Z5033 u15 15) u124 124),Z1313,Z1313⟩,⟨Z2196,(R (R Z5548 u106 106) u124 124),Z2196,Z2196⟩,⟨Z3061,Z6378,Z3061,Z3061⟩⟩,⟨⟨Z744,(R Z4395 u112 112),Z7463,Z744⟩,⟨Z1553,(R Z5158 u112 112),Z1553,Z1553⟩,⟨Z2353,(R (R Z5706 u124 124) u127 127),Z2353,Z2353⟩,⟨Z3446,Z6618,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3712,Z6913,(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),(R (R Z4660 u112 112) u120 120),Z7656,(R u68 Z1008 68)⟩,⟨Z1865,Z5328,Z1865,Z1865⟩,⟨Z2680,(R (R (R Z5870 u120 120) u124 124) u127 127),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z371 68),Z3861,(R Z7132 u94 94),(R u68 Z371 68)⟩,⟨Z1176,(R (R Z4952 u15 15) u91 91),Z7823,Z1176⟩,⟨(R u103 Z2025 103),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2881 u64 64),Z6210,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z595,(R Z4227 u112 112),Z7400,Z595⟩,⟨Z1346,(R (R (R Z5055 u15 15) u124 124) u127 127),Z1346,Z1346⟩,⟨Z2233,(R Z5567 u112 112),Z2233,Z2233⟩,⟨Z3231,(R Z6454 u94 94),Z3231,Z3231⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4492,Z7483,(R (R Z780 u14 14) u15 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5183 u120 120),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u103 Z2442 103),(R (R (R Z5770 u106 106) u112 112) u120 120),(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3501,Z6690,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3530,Z6726,(R u1 Z7 1)⟩,⟨(R u96 (R u78 Z787 78) 96),(R Z4502 u124 124),Z7497,(R u96 (R u78 Z787 78) 96)⟩,⟨(R u1 Z1668 1),(R (R Z5191 u124 124) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2458,(R (R Z5776 u106 106) u124 124),Z2458,Z2458⟩⟩,⟨⟨(R u68 Z170 68),Z3722,Z6934,(R u68 Z170 68)⟩,⟨(R u68 Z1016 68),(R (R Z4671 u112 112) u127 127),Z7668,(R u68 Z1016 68)⟩,⟨(R u53 Z1891 53),Z5335,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2690,Z5962,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z379 68),Z3875,Z7159,(R u68 Z379 68)⟩,⟨Z1181,(R (R (R Z4959 u15 15) u91 91) u112 112),Z7835,Z1181⟩,⟨Z2030,(R (R (R Z5472 u91 91) u106 106) u127 127),Z2030,Z2030⟩,⟨(R u57 Z2916 57),Z6226,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4242 u124 124),Z7406,(R (R Z621 u14 14) u15 15)⟩,⟨Z1359,(R Z5073 u91 91),Z1359,Z1359⟩,⟨Z2238,(R Z5573 u120 120),Z2238,Z2238⟩,⟨Z3237,Z6474,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3572,Z6789,(R u65 Z26 65)⟩,⟨Z887,(R Z4568 u106 106),Z7534,Z887⟩,⟨Z1736,(R (R Z5219 u91 91) u124 124),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5801 u112 112) u127 127),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3758,Z6987,(R u65 Z212 65)⟩,⟨Z1070,(R Z4698 u124 124),Z7719,Z1070⟩,⟨Z1942,(R (R Z5381 u106 106) u127 127),Z1942,Z1942⟩,⟨(R u53 Z2732 53),Z6018,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z450,(R Z4101 u15 15),Z7197,Z450⟩,⟨(R Z1231 u120 120),(R (R Z4992 u15 15) u106 106),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2095 57),(R (R (R Z5491 u91 91) u112 112) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),Z6294,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z641,(R Z4298 u120 120),Z7429,Z641⟩,⟨(R u96 Z1432 96),(R (R Z5095 u91 91) u112 112),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2267,(R (R Z5671 u106 106) u127 127),Z2267,Z2267⟩,⟨Z3357,Z6522,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3603,Z6831,(R u68 (R u65 Z65 65) 68)⟩,⟨Z935,(R Z4606 u120 120),Z7576,Z935⟩,⟨(R u103 Z1797 103),(R Z5272 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2606,(R Z5825 u124 124),Z2606,Z2606⟩⟩,⟨⟨(R u78 Z274 78),Z3793,Z7029,(R u78 Z274 78)⟩,⟨Z1121,(R Z4913 u15 15),(R Z7756 u94 94),Z1121⟩,⟨Z1966,Z5403,Z1966,Z1966⟩,⟨(R u53 Z2754 53),Z6086,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z532,(R Z4150 u106 106),(R Z7254 u94 94),Z532⟩,⟨Z1288,(R Z5021 u15 15),Z1288,Z1288⟩,⟨Z2151,Z5526,Z2151,Z2151⟩,⟨(R u57 Z3001 57),Z6334,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4354 u91 91) u120 120),(R Z7448 u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1487,(R Z5135 u124 124),Z1487,Z1487⟩,⟨Z2321,(R (R Z5690 u112 112) u124 124),Z2321,Z2321⟩,⟨Z3417,(R Z6562 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3671,Z6869,(R u4 Z153 4)⟩,⟨(R u4 Z980 4),(R Z4640 u124 124),(R Z7633 u94 94),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),(R Z5302 u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2660,(R (R (R Z5849 u112 112) u120 120) u127 127),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z341 4),Z3830,(R Z7085 u94 94),(R u4 Z341 4)⟩,⟨Z1156,(R (R Z4936 u15 15) u127 127),Z7788,Z1156⟩,⟨(R u103 Z2011 103),(R (R Z5430 u91 91) u127 127),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2817 53),Z6150,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4179 u124 124),Z7302,(R u4 Z566 4)⟩,⟨Z1329,(R (R (R Z5039 u15 15) u112 112) u124 124),Z1329,Z1329⟩,⟨Z2212,Z5554,Z2212,Z2212⟩,⟨(R Z3074 u64 64),(R Z6409 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z749,(R Z4410 u124 124),Z7469,Z749⟩,⟨(R u96 Z1581 96),(R Z5168 u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z5757 u106 106) u120 120),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3473,Z6646,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3539,Z6749,(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R Z4511 u127 127),Z7509,(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z5201 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2465,(R (R Z5782 u106 106) u127 127),Z2465,Z2465⟩⟩,⟨⟨(R u68 Z174 68),Z3729,Z6940,(R u68 Z174 68)⟩,⟨(R u53 Z1038 53),Z4676,Z7678,(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),(R Z5353 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2715 u120 120),Z5978,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z3883,Z7167,(R u1 Z392 1)⟩,⟨Z1192,(R (R (R Z4963 u15 15) u91 91) u124 124),Z7844,Z1192⟩,⟨Z2050,(R Z5476 u91 91),Z2050,Z2050⟩,⟨(R u57 Z2922 57),Z6246,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4266,Z7411,(R u78 Z627 78)⟩,⟨Z1366,Z5079,Z1366,Z1366⟩,⟨Z2242,(R Z5578 u124 124),Z2242,Z2242⟩,⟨Z3323,(R Z6493 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,(R Z6796 u94 94),(R u65 Z30 65)⟩,⟨Z899,(R (R Z4575 u106 106) u120 120),Z7541,Z899⟩,⟨Z1761,Z5229,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5806 u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z225,Z3762,Z7003,Z225⟩,⟨Z1088,(R (R Z4709 u120 120) u124 124),Z7728,Z1088⟩,⟨Z1948,(R Z5387 u124 124),Z1948,Z1948⟩,⟨(R u117 Z2737 117),Z6038,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4108 u15 15) u120 120),Z7210,(R Z466 u14 14)⟩,⟨(R u57 Z1244 57),(R Z4996 u15 15),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),(R (R Z5496 u91 91) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,Z6305,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z679 78),(R Z4304 u124 124),(R Z7434 u94 94),(R u78 Z679 78)⟩,⟨Z1453,Z5103,Z1453,Z1453⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5676 u120 120),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3375,(R Z6537 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3632,(R Z6840 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z942,(R Z4610 u124 124),(R Z7592 u94 94),Z942⟩,⟨(R u103 Z1808 103),(R Z5278 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2610,(R Z5831 u127 127),Z2610,Z2610⟩⟩,⟨⟨(R Z304 u39 39),Z3799,Z7048,(R Z304 u39 39)⟩,⟨(R Z1126 u94 94),(R (R Z4920 u15 15) u127 127),(R Z7761 u94 94),(R Z1126 u94 94)⟩,⟨Z1971,(R Z5408 u120 120),Z1971,Z1971⟩,⟨(R u53 Z2760 53),Z6110,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4163 u112 112),Z7269,(R Z544 u91 91)⟩,⟨Z1299,(R (R Z5025 u15 15) u120 120),Z1299,Z1299⟩,⟨Z2159,(R Z5531 u127 127),Z2159,Z2159⟩,⟨(R u57 Z3011 57),Z6354,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z732,(R (R Z4366 u91 91) u127 127),Z7454,Z732⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5150 u106 106) u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2344 u125 125),(R Z5695 u124 124),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3424,Z6581,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3689,Z6879,(R u4 Z157 4)⟩,⟨(R u4 Z987 4),(R Z4651 u112 112),(R Z7644 u94 94),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),(R (R Z5311 u124 124) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2665,(R Z5856 u127 127),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z351 4),Z3839,Z7098,(R u4 Z351 4)⟩,⟨Z1162,(R (R Z4942 u15 15) u106 106),Z7803,Z1162⟩,⟨(R u103 Z2016 103),(R (R Z5447 u91 91) u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2845 117),Z6178,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4190,Z7379,(R u68 Z581 68)⟩,⟨(R Z1337 u94 94),(R (R Z5044 u15 15) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2220,(R Z5559 u112 112),Z2220,Z2220⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6426,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z753,(R Z4474 u106 106),Z7474,Z753⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5173 u112 112),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2404,(R Z5762 u106 106),Z2404,Z2404⟩,⟨Z3488,Z6666,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,Z6779,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z4558 u106 106),Z7517,(R u65 Z845 65)⟩,⟨Z1712,(R Z5207 u127 127),Z1712,Z1712⟩,⟨(R Z2475 u64 64),(R Z5789 u112 112),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u1 Z181 1),Z3735,Z6944,(R u1 Z181 1)⟩,⟨(R u117 Z1056 117),(R Z4682 u124 124),(R Z7689 u94 94),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),(R Z5360 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2721 53),(R Z5990 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3954,Z7188,(R u65 Z415 65)⟩,⟨Z1205,(R Z4970 u15 15),Z1205,Z1205⟩,⟨(R u103 Z2057 103),(R Z5482 u91 91),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2929 57),Z6258,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4277,Z7419,(R u78 Z632 78)⟩,⟨Z1403,Z5083,Z1403,Z1403⟩,⟨Z2254,(R (R Z5585 u124 124) u127 127),Z2254,Z2254⟩,⟨Z3333,Z6502,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,Z6803,(R u65 Z34 65)⟩,⟨Z911,(R (R Z4586 u106 106) u127 127),Z7552,Z911⟩,⟨Z1765,Z5250,Z1765,Z1765⟩,⟨Z2581,(R (R Z5815 u124 124) u127 127),Z2581,Z2581⟩⟩,⟨⟨(R Z249 u14 14),Z3778,Z7014,(R Z249 u14 14)⟩,⟨Z1099,(R (R Z4720 u120 120) u127 127),(R Z7737 u94 94),Z1099⟩,⟨Z1954,(R Z5393 u120 120),Z1954,Z1954⟩,⟨(R u117 Z2742 117),Z6054,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4120 u15 15) u127 127),Z7233,(R Z490 u106 106)⟩,⟨(R u57 Z1251 57),(R (R Z5012 u15 15) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2131 u106 106),(R (R Z5502 u91 91) u127 127),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2954 57),Z6313,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4332 u91 91) u106 106),Z7439,(R u78 Z685 78)⟩,⟨Z1461,(R Z5111 u120 120),Z1461,Z1461⟩,⟨Z2299,Z5681,Z2299,Z2299⟩,⟨Z3384,(R Z6545 u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3639,(R Z6845 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z966,(R Z4624 u112 112),Z7601,Z966⟩,⟨(R u4 Z1825 4),(R Z5289 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,(R Z5838 u112 112),Z2623,Z2623⟩⟩,⟨⟨(R u103 Z322 103),Z3805,Z7071,(R u103 Z322 103)⟩,⟨Z1131,(R Z4925 u15 15),Z7771,Z1131⟩,⟨Z1975,(R (R Z5414 u120 120) u127 127),Z1975,Z1975⟩,⟨(R u117 Z2786 117),Z6126,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4168,Z7279,(R u4 Z551 4)⟩,⟨Z1310,(R Z5030 u15 15),Z1310,Z1310⟩,⟨Z2189,(R Z5545 u106 106),Z2189,Z2189⟩,⟨(R u57 Z3015 57),Z6366,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z741,Z4385,Z7458,Z741⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R Z5154 u106 106) u124 124),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨Z2348,(R Z5701 u127 127),Z2348,Z2348⟩,⟨Z3430,Z6606,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3707,Z6910,(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),(R (R Z4657 u112 112) u120 120),(R Z7650 u94 94),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),(R (R Z5323 u91 91) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2671,(R (R Z5863 u120 120) u124 124),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z365 68),Z3858,Z7124,(R u68 Z365 68)⟩,⟨Z1167,(R (R Z4948 u15 15) u120 120),Z7810,Z1167⟩,⟨(R u103 Z2022 103),(R (R Z5453 u91 91) u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2875,(R Z6194 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z589 68),(R Z4214 u106 106),Z7388,(R u68 Z589 68)⟩,⟨Z1342,(R (R Z5050 u15 15) u127 127),Z1342,Z1342⟩,⟨Z2225,(R Z5563 u124 124),Z2225,Z2225⟩,⟨(R u128 (R u126 Z3198 126) 128),Z6449,(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨Z757,Z4484,Z7479,Z757⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5179 u120 120),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2426 u15 15) u39 39),(R (R Z5767 u106 106) u127 127),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3495,Z6678,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z6785,(R u65 Z21 65)⟩,⟨Z859,(R (R Z4563 u106 106) u112 112),(R Z7525 u94 94),Z859⟩,⟨Z1726,(R Z5214 u91 91),Z1726,Z1726⟩,⟨Z2507,(R Z5795 u127 127),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z202 65),Z3741,Z6976,(R u65 Z202 65)⟩,⟨(R u117 Z1064 117),(R Z4693 u120 120),Z7703,(R u117 Z1064 117)⟩,⟨Z1928,(R (R Z5375 u106 106) u112 112),Z1928,Z1928⟩,⟨(R u53 Z2727 53),Z6002,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4088 u15 15),(R Z7192 u94 94),(R u65 Z427 65)⟩,⟨(R u96 Z1213 96),(R Z4974 u15 15),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2086 57),(R (R Z5487 u91 91) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2934 121),Z6273,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z637,(R Z4287 u112 112),Z7425,Z637⟩,⟨Z1418,(R Z5088 u91 91),Z1418,Z1418⟩,⟨Z2259,(R Z5666 u106 106),Z2259,Z2259⟩,⟨Z3351,Z6514,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3598,Z6824,(R u4 (R u1 Z39 1) 4)⟩,⟨Z916,(R Z4593 u112 112),Z7561,Z916⟩,⟨(R Z1790 u39 39),(R Z5268 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2598,(R (R Z5820 u112 112) u124 124),Z2598,Z2598⟩⟩,⟨⟨(R u78 Z262 78),Z3784,Z7022,(R u78 Z262 78)⟩,⟨Z1108,(R Z4907 u15 15),(R Z7749 u94 94),Z1108⟩,⟨Z1961,(R Z5398 u112 112),Z1961,Z1961⟩,⟨(R u117 Z2748 117),Z6070,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4130 u91 91),Z7244,(R Z515 u15 15)⟩,⟨(R u121 Z1271 121),(R (R Z5016 u15 15) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2141,(R Z5522 u106 106),Z2141,Z2141⟩,⟨(R u126 (R u121 Z2979 121) 126),Z6322,(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4343 u91 91) u112 112),(R Z7444 u94 94),(R u78 Z693 78)⟩,⟨Z1471,Z5129,Z1471,Z1471⟩,⟨Z2316,(R Z5686 u127 127),Z2316,Z2316⟩,⟨Z3390,(R Z6553 u94 94),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3645,Z6857,(R u4 Z145 4)⟩,⟨Z970,(R Z4633 u120 120),Z7618,Z970⟩,⟨(R u4 Z1833 4),(R (R Z5294 u112 112) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2645,(R (R Z5843 u112 112) u120 120),Z2645,Z2645⟩⟩,⟨⟨Z334,Z3826,Z7077,Z334⟩,⟨Z1146,(R (R Z4930 u15 15) u112 112),Z7782,Z1146⟩,⟨(R u103 Z2007 103),(R Z5425 u91 91),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2806,Z6138,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z560 4),(R Z4174 u120 120),Z7287,(R u4 Z560 4)⟩,⟨Z1316,(R (R Z5035 u15 15) u127 127),Z1316,Z1316⟩,⟨Z2198,(R (R Z5550 u106 106) u127 127),Z2198,Z2198⟩,⟨Z3066,Z6390,Z3066,Z3066⟩⟩,⟨⟨Z745,(R Z4396 u112 112),Z7464,Z745⟩,⟨Z1564,(R Z5162 u124 124),Z1564,Z1564⟩,⟨Z2359,(R Z5753 u106 106),Z2359,Z2359⟩,⟨Z3469,Z6622,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3713,Z6914,(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),(R (R Z4662 u112 112) u124 124),Z7658,(R u68 Z1010 68)⟩,⟨Z1871,Z5331,Z1871,Z1871⟩,⟨Z2681,Z5923,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z372 68),Z3862,(R Z7133 u94 94),(R u68 Z372 68)⟩,⟨Z1177,(R (R Z4954 u15 15) u91 91),Z7824,Z1177⟩,⟨(R u103 Z2026 103),(R (R Z5467 u91 91) u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2883 u64 64),Z6213,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z599,Z4230,(R Z7401 u94 94),Z599⟩,⟨Z1347,(R Z5058 u91 91),Z1347,Z1347⟩,⟨Z2234,(R (R Z5568 u112 112) u120 120),Z2234,Z2234⟩,⟨(R Z3232 u64 64),Z6462,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4493,Z7484,(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5184 u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u103 Z2445 103),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3503,Z6702,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,Z6727,(R u1 Z8 1)⟩,⟨(R u96 (R u78 Z796 78) 96),(R Z4503 u124 124),Z7501,(R u96 (R u78 Z796 78) 96)⟩,⟨Z1680,(R Z5193 u91 91),Z1680,Z1680⟩,⟨Z2459,(R (R Z5778 u106 106) u127 127),Z2459,Z2459⟩⟩,⟨⟨(R u68 Z171 68),Z3725,Z6935,(R u68 Z171 68)⟩,⟨Z1023,(R (R Z4672 u112 112) u127 127),Z7671,Z1023⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5336 u120 120),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2695,Z5966,Z2695,Z2695⟩⟩,⟨⟨Z384,Z3880,Z7161,Z384⟩,⟨Z1182,(R (R Z4960 u15 15) u91 91),Z7837,Z1182⟩,⟨Z2044,(R Z5473 u91 91),Z2044,Z2044⟩,⟨(R u57 Z2917 57),Z6234,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4250 u127 127),Z7407,(R (R Z622 u14 14) u15 15)⟩,⟨Z1363,Z5074,Z1363,Z1363⟩,⟨Z2239,(R Z5574 u124 124),Z2239,Z2239⟩,⟨Z3317,Z6478,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,Z6790,(R u65 Z27 65)⟩,⟨Z888,(R Z4569 u106 106),Z7535,Z888⟩,⟨Z1737,(R (R Z5221 u91 91) u127 127),Z1737,Z1737⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5802,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3759,(R Z6995 u94 94),(R u65 Z213 65)⟩,⟨Z1076,(R Z4700 u124 124),Z7723,Z1076⟩,⟨Z1943,Z5382,Z1943,Z1943⟩,⟨(R u53 Z2734 53),Z6022,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z456,(R Z4104 u15 15),Z7198,Z456⟩,⟨Z1235,(R Z4993 u15 15),Z1235,Z1235⟩,⟨(R u57 Z2100 57),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),Z6298,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z644,(R Z4301 u124 124),Z7430,Z644⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5096 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z5672,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3359,Z6526,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z6834,Z88⟩,⟨Z938,(R Z4607 u120 120),Z7584,Z938⟩,⟨(R u103 Z1802 103),(R (R Z5273 u106 106) u120 120),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2607,(R Z5827 u127 127),Z2607,Z2607⟩⟩,⟨⟨Z277,Z3794,Z7032,Z277⟩,⟨(R Z1123 u94 94),(R (R Z4914 u15 15) u112 112),(R Z7757 u94 94),(R Z1123 u94 94)⟩,⟨Z1968,(R Z5404 u120 120),Z1968,Z1968⟩,⟨(R u53 Z2756 53),Z6090,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z540 u91 91),Z4153,Z7260,(R Z540 u91 91)⟩,⟨Z1290,(R (R Z5022 u15 15) u112 112),Z1290,Z1290⟩,⟨Z2154,Z5527,Z2154,Z2154⟩,⟨(R u57 Z3002 57),Z6338,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4355 u91 91) u120 120),(R Z7449 u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5137 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2334,(R (R Z5692 u112 112) u127 127),Z2334,Z2334⟩,⟨Z3418,Z6570,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3674,Z6874,(R u4 Z154 4)⟩,⟨(R u4 Z982 4),(R Z4646 u127 127),Z7635,(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),(R Z5303 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2661,(R (R (R Z5851 u112 112) u124 124) u127 127),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z345 4),Z3833,Z7087,(R u4 Z345 4)⟩,⟨Z1158,(R (R Z4937 u15 15) u91 91),Z7789,Z1158⟩,⟨(R u103 Z2012 103),(R (R Z5444 u91 91) u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2819 53),Z6162,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4180 u124 124),Z7303,(R u68 Z574 68)⟩,⟨Z1330,(R (R (R Z5041 u15 15) u112 112) u127 127),Z1330,Z1330⟩,⟨Z2213,(R Z5555 u120 120),Z2213,Z2213⟩,⟨(R Z3075 u64 64),(R Z6410 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z750,(R Z4418 u127 127),Z7470,Z750⟩,⟨(R u96 Z1582 96),(R Z5169 u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z5758 u106 106) u124 124),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3475,Z6654,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,Z6750,(R u1 Z12 1)⟩,⟨Z833,(R Z4512 u127 127),Z7510,Z833⟩,⟨(R u65 Z1698 65),Z5202,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2467,(R (R (R Z5783 u106 106) u120 120) u124 124),Z2467,Z2467⟩⟩,⟨⟨Z175,Z3730,Z6941,Z175⟩,⟨(R u53 Z1041 53),(R Z4678 u120 120),Z7679,(R u53 Z1041 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5354,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R Z2716 u124 124),Z5982,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z395 1),Z3884,Z7168,(R u1 Z395 1)⟩,⟨Z1195,(R (R (R Z4965 u15 15) u91 91) u127 127),Z7846,Z1195⟩,⟨(R Z2052 u39 39),(R (R Z5478 u91 91) u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2926 57),Z6250,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4274 u106 106),Z7412,(R u78 Z628 78)⟩,⟨Z1367,Z5080,Z1367,Z1367⟩,⟨Z2243,(R Z5580 u127 127),Z2243,Z2243⟩,⟨Z3325,(R Z6494 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,Z6799,(R u65 Z31 65)⟩,⟨Z901,(R (R Z4576 u106 106) u120 120),Z7542,Z901⟩,⟨(R Z1762 u106 106),(R Z5232 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,(R Z5808 u124 124),Z2560,Z2560⟩⟩,⟨⟨Z228,Z3763,Z7004,Z228⟩,⟨Z1090,(R (R Z4711 u120 120) u124 124),(R Z7733 u94 94),Z1090⟩,⟨Z1949,(R Z5389 u127 127),Z1949,Z1949⟩,⟨(R u117 Z2738 117),Z6042,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4110 u15 15) u124 124),Z7212,(R u78 Z467 78)⟩,⟨(R u57 Z1245 57),(R (R Z4998 u15 15) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2125 121),(R (R Z5498 u91 91) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2948 57),Z6306,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4310 u127 127),Z7435,(R u78 Z680 78)⟩,⟨Z1455,(R Z5105 u106 106),Z1455,Z1455⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5677 u124 124),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3376,(R Z6538 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3633,(R Z6842 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z944,(R Z4612 u124 124),(R Z7593 u94 94),Z944⟩,⟨Z1815,(R Z5282 u124 124),Z1815,Z1815⟩,⟨Z2611,(R (R Z5832 u120 120) u124 124),Z2611,Z2611⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3800,Z7050,(R (R Z306 u15 15) u39 39)⟩,⟨(R Z1127 u94 94),(R Z4921 u15 15),(R Z7763 u94 94),(R Z1127 u94 94)⟩,⟨Z1972,(R Z5409 u124 124),Z1972,Z1972⟩,⟨(R u53 Z2763 53),Z6114,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z545 u91 91),Z4165,Z7274,(R Z545 u91 91)⟩,⟨Z1300,(R (R Z5026 u15 15) u124 124),Z1300,Z1300⟩,⟨Z2160,(R Z5542 u106 106),Z2160,Z2160⟩,⟨(R u57 Z3012 57),Z6358,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z736,(R (R Z4368 u91 91) u127 127),Z7455,Z736⟩,⟨(R Z1499 u125 125),(R Z5151 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2345 u125 125),(R Z5697 u127 127),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3425,Z6582,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3691,Z6895,(R u4 Z158 4)⟩,⟨(R u4 Z989 4),(R Z4652 u112 112),(R Z7646 u94 94),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),(R Z5319 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2666,(R (R Z5857 u120 120) u124 124),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z352 4),Z3840,Z7112,(R u4 Z352 4)⟩,⟨Z1163,(R Z4944 u15 15),Z7806,Z1163⟩,⟨(R u103 Z2018 103),(R Z5448 u91 91),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6182,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4194 u91 91),Z7383,(R u68 Z583 68)⟩,⟨Z1338,(R (R Z5046 u15 15) u127 127),Z1338,Z1338⟩,⟨Z2221,Z5560,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6429,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z754,(R Z4475 u106 106),Z7475,Z754⟩,⟨(R u96 Z1637 96),(R (R Z5174 u112 112) u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2407,(R Z5763 u106 106),Z2407,Z2407⟩,⟨Z3489,Z6673,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3548,Z6781,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z4559 u106 106),Z7518,(R u65 Z849 65)⟩,⟨Z1720,(R Z5208 u91 91),Z1720,Z1720⟩,⟨(R Z2477 u64 64),Z5790,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3737,Z6953,(R u1 Z186 1)⟩,⟨(R u117 Z1058 117),(R Z4684 u124 124),(R Z7692 u94 94),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),(R Z5362 u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2722 53),Z5993,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4064 u15 15) u91 91),Z7189,(R u65 Z418 65)⟩,⟨(R Z1207 u32 32),(R Z4971 u15 15),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2060 103),(R Z5483 u91 91),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2930 121),Z6262,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4282,Z7421,(R u78 Z633 78)⟩,⟨Z1404,(R Z5084 u120 120),Z1404,Z1404⟩,⟨Z2255,(R Z5663 u106 106),Z2255,Z2255⟩,⟨Z3335,Z6506,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3594,Z6814,(R u4 (R u1 Z36 1) 4)⟩,⟨Z913,(R (R Z4587 u106 106) u127 127),Z7553,Z913⟩,⟨(R Z1787 u39 39),(R Z5251 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2582,(R Z5817 u112 112),Z2582,Z2582⟩⟩,⟨⟨(R Z250 u14 14),Z3780,Z7017,(R Z250 u14 14)⟩,⟨Z1101,(R (R Z4726 u124 124) u127 127),(R Z7739 u94 94),Z1101⟩,⟨Z1955,(R Z5394 u124 124),Z1955,Z1955⟩,⟨(R u117 Z2744 117),Z6058,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z493,Z4122,Z7235,Z493⟩,⟨(R u57 Z1254 57),(R (R Z5013 u15 15) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2137,(R (R (R Z5503 u91 91) u120 120) u124 124),Z2137,Z2137⟩,⟨(R u57 Z2955 57),Z6314,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4340 u91 91),Z7440,(R u78 Z687 78)⟩,⟨Z1464,(R Z5112 u124 124),Z1464,Z1464⟩,⟨Z2302,Z5682,Z2302,Z2302⟩,⟨Z3385,(R Z6546 u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,(R Z6846 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z967 u91 91),Z4626,Z7603,(R Z967 u91 91)⟩,⟨(R u4 Z1827 4),(R Z5291 u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2634,(R (R Z5839 u112 112) u120 120),Z2634,Z2634⟩⟩,⟨⟨(R u103 Z323 103),Z3806,(R Z7072 u94 94),(R u103 Z323 103)⟩,⟨Z1134,(R (R Z4927 u15 15) u106 106),Z7772,Z1134⟩,⟨Z1976,(R (R Z5416 u124 124) u127 127),Z1976,Z1976⟩,⟨(R u126 (R u117 Z2787 117) 126),(R Z6129 u94 94),(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩⟩,⟨⟨(R u4 Z554 4),Z4169,Z7280,(R u4 Z554 4)⟩,⟨Z1311,(R Z5031 u15 15),Z1311,Z1311⟩,⟨Z2194,(R Z5546 u106 106),Z2194,Z2194⟩,⟨(R u121 Z3039 121),Z6370,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z742,(R Z4393 u112 112),Z7459,Z742⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R Z5156 u106 106) u127 127),(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨Z2349,(R (R Z5702 u120 120) u124 124),Z2349,Z2349⟩,⟨Z3441,Z6610,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3708,Z6911,(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),(R (R Z4658 u112 112) u120 120),Z7654,(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),(R (R Z5324 u91 91) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,(R (R Z5865 u120 120) u127 127),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z366 68),Z3859,Z7125,(R u68 Z366 68)⟩,⟨Z1169,(R (R Z4949 u15 15) u124 124),Z7812,Z1169⟩,⟨(R u103 Z2023 103),(R (R Z5464 u91 91) u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2878,Z6202,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z590 68),(R Z4216 u106 106),Z7389,(R u68 Z590 68)⟩,⟨Z1343,(R (R (R Z5051 u15 15) u120 120) u124 124),Z1343,Z1343⟩,⟨Z2228,(R Z5565 u127 127),Z2228,Z2228⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),Z6450,(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩,⟨⟨Z758,(R Z4488 u112 112),Z7480,Z758⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5180 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u103 Z2438 103),(R (R Z5768 u106 106) u112 112),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3498,Z6679,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z6786,(R u65 Z22 65)⟩,⟨Z864,(R (R Z4564 u106 106) u112 112),(R Z7526 u94 94),Z864⟩,⟨Z1729,(R (R Z5215 u91 91) u112 112),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5796 u112 112),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3745,Z6977,(R u65 Z206 65)⟩,⟨(R u117 Z1065 117),(R Z4695 u120 120),Z7707,(R u117 Z1065 117)⟩,⟨Z1935,(R Z5376 u106 106),Z1935,Z1935⟩,⟨(R u53 Z2728 53),Z6006,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4093 u15 15) u112 112),Z7193,(R u65 Z428 65)⟩,⟨(R u96 Z1216 96),(R (R Z4975 u15 15) u120 120),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2089 57),(R (R Z5488 u91 91) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2936 121),Z6274,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z638,Z4289,Z7426,Z638⟩,⟨(R Z1419 u32 32),(R (R Z5092 u91 91) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2261,(R Z5667 u106 106),Z2261,Z2261⟩,⟨Z3352,Z6517,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3599,Z6825,(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,(R Z4595 u112 112),Z7562,Z917⟩,⟨(R Z1791 u39 39),(R Z5269 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2599,(R (R Z5822 u112 112) u127 127),Z2599,Z2599⟩⟩,⟨⟨(R u78 Z263 78),Z3786,Z7023,(R u78 Z263 78)⟩,⟨Z1114,(R Z4909 u15 15),(R Z7750 u94 94),Z1114⟩,⟨Z1962,(R (R Z5399 u112 112) u120 120),Z1962,Z1962⟩,⟨(R u117 Z2751 117),Z6074,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z517,Z4134,Z7245,Z517⟩,⟨(R u121 Z1279 121),(R (R (R Z5017 u15 15) u106 106) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,Z5523,Z2145,Z2145⟩,⟨(R u121 Z2981 121),Z6326,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4344 u91 91) u112 112),(R Z7445 u94 94),(R u78 Z696 78)⟩,⟨Z1472,(R Z5131 u112 112),Z1472,Z1472⟩,⟨Z2318,(R Z5687 u112 112),Z2318,Z2318⟩,⟨Z3412,(R Z6557 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3647,Z6859,(R u4 Z146 4)⟩,⟨(R u4 Z973 4),(R Z4634 u120 120),Z7623,(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R (R Z5295 u112 112) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2646,(R (R Z5844 u112 112) u124 124),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z335 4),Z3827,Z7078,(R u4 Z335 4)⟩,⟨Z1151,(R Z4932 u15 15),Z7783,Z1151⟩,⟨(R u103 Z2008 103),(R Z5426 u91 91),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2807 53),Z6142,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4175 u120 120),Z7288,(R u4 Z561 4)⟩,⟨Z1317,(R (R Z5036 u15 15) u112 112),Z1317,Z1317⟩,⟨Z2200,Z5551,Z2200,Z2200⟩,⟨Z3068,Z6394,Z3068,Z3068⟩⟩,⟨⟨Z746,Z4398,Z7465,Z746⟩,⟨Z1566,(R Z5164 u127 127),Z1566,Z1566⟩,⟨(R (R Z2374 u14 14) u62 62),(R (R Z5754 u106 106) u112 112),(R (R Z2374 u14 14) u62 62),(R (R Z2374 u14 14) u62 62)⟩,⟨Z3470,Z6634,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3715,Z6928,(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),(R (R Z4664 u112 112) u124 124),Z7660,(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),Z5332,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2683,Z5947,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z373 68),Z3863,(R Z7135 u94 94),(R u68 Z373 68)⟩,⟨Z1178,(R (R (R Z4956 u15 15) u91 91) u106 106),Z7827,Z1178⟩,⟨(R u103 Z2027 103),(R (R Z5468 u91 91) u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2884 u64 64),Z6214,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z618,Z4233,Z7403,Z618⟩,⟨Z1348,Z5059,Z1348,Z1348⟩,⟨Z2235,(R (R Z5569 u112 112) u124 124),Z2235,Z2235⟩,⟨(R Z3233 u64 64),Z6466,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4499 u120 120),Z7486,(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5186 u127 127),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2450 u112 112) u127 127),(R (R (R Z5773 u106 106) u112 112) u127 127),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3505,Z6716,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36654 ok36654)
