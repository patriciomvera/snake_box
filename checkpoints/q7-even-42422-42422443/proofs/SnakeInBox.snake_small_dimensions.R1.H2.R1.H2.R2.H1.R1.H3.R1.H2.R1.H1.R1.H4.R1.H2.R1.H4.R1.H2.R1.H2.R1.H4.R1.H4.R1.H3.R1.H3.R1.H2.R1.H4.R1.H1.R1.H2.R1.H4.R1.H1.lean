import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s29077 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162383) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 1117012563281772634) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 8855446063959214129210) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018337) (lf 8191201122429109239820) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1646761) (lf 3342661) (lf 1646761) (lf 1646761)) (node (lf 3959775243) (lf 15302115428) (lf 3959775243) (lf 3959775243)) (node (lf 4899528773) (lf 1022401787203895308) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 7305658333195195957270) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 6862999539014284247086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966907023) (lf 1022420479841370138) (lf 14966907023) (lf 14966907023)) (node (lf 2089199) (lf 8191246169420499304480) (lf 2089199) (lf 2089199))) (node (node (lf 14698111115) (lf 1144013270459334708) (lf 14698111115) (lf 14698111115)) (node (lf 31339772796967) (lf 9371909858729212428340) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769431) (lf 1022435875017654328) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 7305793463174249873470) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 1144046255673950320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564857) (lf 9371927886321861476428) (lf 1564857) (lf 1564857)) (node (lf 15101206689) (lf 8191075022739054264334) (lf 15101206689) (lf 15101206689))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 1035953269224816740) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638012101) (lf 1022399588314824718) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 7969840201240773361690) (lf 811051) (lf 811051))) (node (node (lf 10256632912558071889926) (lf 1294471) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11879702697) (lf 9150422825756193669166) (lf 11879702697) (lf 11879702697)) (node (lf 15101206733) (lf 1022421579755667488) (lf 15101206733) (lf 15101206733)) (node (lf 16175145137) (lf 7674674287159932289060) (lf 16175145137) (lf 16175145137))) (node (node (lf 846764701211852940) (lf 918836587625283642) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 94300641405253634983526424) (lf 963872580610506806) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6376087635) (lf 1022431477776384068) (lf 6376087635) (lf 6376087635)) (lf 16712016057))) (node (node (node (lf 1220741) (lf 3457325) (lf 1220741) (lf 1220741)) (node (lf 1035923583082487942) (lf 963865988372807726) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13356277955) (lf 126458870415456) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 6789122476433113088020) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11745239183) (lf 3359083) (lf 11745239183) (lf 11745239183)) (node (lf 6936768500368374268044) (lf 7896017206044386557996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504387) (lf 1022405086275698708) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 8560036935707285307424) (lf 1663147) (lf 1663147))) (node (node (lf 5972893719) (lf 1080958476085460999) (lf 5972893719) (lf 5972893719)) (node (lf 3691405347) (lf 8855446057362144362542) (lf 3691405347) (lf 3691405347)) (node (lf 6107586627) (lf 1022425978070679588) (lf 6107586627) (lf 6107586627)) (node (lf 2056439) (lf 8191327237512327004198) (lf 2056439) (lf 2056439))) (node (node (lf 122606218043535) (lf 1035940073541779532) (lf 122606218043535) (lf 122606218043535)) (node (lf 11584834534455803985946) (lf 1035945568885194806) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510305357) (lf 6051171644292049518604) (lf 6510305357) (lf 6510305357)) (lf 14093884494345342271550))) (node (node (node (lf 598057) (lf 3227961) (lf 598057) (lf 598057)) (node (lf 15637749927) (lf 126454441230390) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878448541828) (lf 9371954915616207143002) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 8560117993903508357140) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 3408249) (lf 5436219409) (lf 5436219409)) (node (lf 91277957943850287122169894) (lf 8486421102795223040044) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062963875027697860) (lf 1022408384944848918) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676909) (lf 7010609512704666730528) (lf 15906676909) (lf 15906676909))) (node (node (lf 14564139161) (lf 1144009971790233646) (lf 14564139161) (lf 14564139161)) (node (lf 93091568025196665124454420) (lf 8264979113515059462196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748119) (lf 1022420481317765168) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 8560289146082511536176) (lf 7852564533) (lf 7852564533))) (node (node (lf 1319071) (lf 15435874309) (lf 1319071) (lf 1319071)) (node (lf 12685107381) (lf 8265060181606887161914) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 7305631306099873546252) (lf 14967070935) (lf 14967070935)) (lf 3293443)))) (node (node (node (node (lf 548871) (lf 3178773) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 1080987064797626464) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 9150666026733141884986) (lf 17114325167) (lf 17114325167)) (node (lf 6510223393) (lf 8560262104693537964044) (lf 6510223393) (lf 6510223393))) (node (node (lf 1812045835) (lf 3293511) (lf 1812045835) (lf 1812045835)) (node (lf 11611234443) (lf 17046945918) (lf 11611234443) (lf 11611234443)) (node (lf 5436416069) (lf 1022408384273760268) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899561) (lf 8191147084731138834454) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161207443) (lf 1089543) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 8412526041208705155118) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074081079438) (lf 1022431474957811738) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129856913457) (lf 8191327234213792120864) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 120409073901723) (lf 1105974) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307581975) (lf 9371954894725486215220) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509769) (lf 1022424880169648188) (lf 123709622509769) (lf 123709622509769)) (node (lf 2039929) (lf 7674737355146901635140) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 3244321) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 11544018988) (lf 1368103) (lf 1368103)) (node (lf 1548473) (lf 123159664394326) (lf 1548473) (lf 1548473)) (node (lf 843875) (lf 7305658328797149446158) (lf 843875) (lf 843875))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 1144046257351671920) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262142083443769540) (lf 1022407284896333838) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941731) (lf 6125057710773940551712) (lf 1941731) (lf 1941731))) (node (node (lf 118207768879251) (lf 131951999623280) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849681) (lf 9371864819434403758126) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948553) (lf 1022435873407041568) (lf 16174948553) (lf 16174948553)) (node (lf 974965) (lf 8191201135623248773156) (lf 974965) (lf 974965))) (node (node (lf 103364428988556) (lf 1008908580172857402) (lf 103364428988556) (lf 103364428988556)) (node (lf 12416622745) (lf 1144016568389681206) (lf 12416622745) (lf 12416622745)) (node (lf 6107586587) (lf 1022431477910601798) (lf 6107586587) (lf 6107586587)) (lf 2089211))) (node (node (node (lf 122887) (lf 3522863) (lf 122887) (lf 122887)) (node (lf 3288670247) (lf 98966650142772) (lf 3288670247) (lf 3288670247)) (node (lf 8338874188302428700867) (lf 126459138850916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 8191075026037589147668) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11745353871) (lf 3375473) (lf 11745353871) (lf 11745353871)) (node (lf 8707709974640019669132) (lf 8486313016404165951532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 1022418280415428628) (lf 44535388921869) (lf 44535388921869)) (node (lf 925805) (lf 7231916398394055458848) (lf 925805) (lf 925805))) (node (node (lf 3825475609) (lf 810743599498428462) (lf 3825475609) (lf 3825475609)) (node (lf 12148170899) (lf 8855473078959908634670) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1044959919126413348) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 7969840213335401267248) (lf 2056419) (lf 2056419))) (node (node (lf 8191210140627843104918) (lf 14362386518) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911211163) (lf 1144034160575987766) (lf 105015911211163) (lf 105015911211163)) (node (lf 191321466421324) (lf 7969633027961332547596) (lf 191321466421324) (lf 191321466421324)) (lf 17114800369))) (node (node (node (lf 1253511) (lf 3391803) (lf 1253511) (lf 1253511)) (node (lf 12416589993) (lf 12483543098) (lf 12416589993) (lf 12416589993)) (node (lf 12027736542807803314182) (lf 8855464099248444571744) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273498697) (lf 8191327227616722354196) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14026940559) (lf 3187075) (lf 14026940559) (lf 14026940559)) (node (lf 97318524510375) (lf 123156845821996) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062962225558880396) (lf 1022424877619511318) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523751535) (lf 7969840204539308245024) (lf 8523751535) (lf 8523751535))) (node (node (lf 50031738707979) (lf 98965106638900) (lf 50031738707979) (lf 50031738707979)) (node (lf 99517816152213) (lf 8265060178308352278580) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 1022425978875985968) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 8191201146618365050936) (lf 2023543) (lf 2023543))) (node (node (lf 15100813465) (lf 16107217008) (lf 15100813465) (lf 15100813465)) (node (lf 12685107381) (lf 123157785346106) (lf 12685107381) (lf 12685107381)) (node (lf 14967070879) (lf 8560009903114404757516) (lf 14967070879) (lf 14967070879)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3326229) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 1080989263820882020) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551866527) (lf 119860458373196) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321433) (lf 6125039686479826386958) (lf 15101321433) (lf 15101321433))) (node (node (lf 9597722763) (lf 3342673) (lf 9597722763) (lf 9597722763)) (node (lf 12550758563) (lf 1144031963700510806) (lf 12550758563) (lf 12550758563)) (node (lf 7047094345) (lf 1022421578413490188) (lf 7047094345) (lf 7047094345)) (node (lf 9150634525732254580904) (lf 8560117995003019984918) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1243006692703223812) (lf 95668115906606) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 62125695688745) (lf 11677384750) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 1022407286104293408) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 7969741127546529169444) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12684894363) (lf 123154362794038) (lf 12684894363) (lf 12684894363)) (node (lf 93696104730988573316399126) (lf 9371972909123995729972) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762043033) (lf 999902478013808700) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466033208) (lf 8191327255104513048646) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597603) (lf 3195173) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1026915283644481580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12416589985) (lf 136353804124246) (lf 12416589985) (lf 12416589985)) (node (lf 1892579) (lf 7969840194643703595022) (lf 1892579) (lf 1892579))) (node (node (lf 11611021453) (lf 3457381) (lf 11611021453) (lf 11611021453)) (node (lf 95119232770189) (lf 95669054717996) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107521035) (lf 1022420479036063758) (lf 6107521035) (lf 6107521035)) (node (lf 1958115) (lf 7674584212968361459744) (lf 1958115) (lf 1958115))) (node (node (lf 7895918115861830975622) (lf 810742499852582956) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833297) (lf 125356003328046) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579145) (lf 1130531060557086752) (lf 132505178579145) (lf 132505178579145)) (node (lf 811091) (lf 8560081975002093977638) (lf 811091) (lf 811091))) (node (node (lf 105014166282391) (lf 1144016568860000314) (lf 105014166282391) (lf 105014166282391)) (node (lf 16711622809) (lf 14362001462) (lf 16711622809) (lf 16711622809)) (node (lf 12765570287405265141786) (lf 1022435876628267088) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 208914994790460))) (node (node (node (lf 1171591) (lf 3260721) (lf 1171591) (lf 1171591)) (node (lf 3825541157) (lf 1008905283181477940) (lf 3825541157) (lf 3825541157)) (node (lf 11953940561512800755716) (lf 131956831289446) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798918) (lf 7674584206371291693076) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731791) (lf 3482023) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994347) (lf 1144008871808253996) (lf 34637904994347) (lf 34637904994347)) (node (lf 5436448781) (lf 1022425976996937748) (lf 5436448781) (lf 5436448781)) (node (lf 7315693645) (lf 8191147090228696973344) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805780631) (lf 837765197262700590) (lf 10805780631) (lf 10805780631)) (node (lf 1482805) (lf 9372062977818008420398) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 1022420480646676518) (lf 48934106587207) (lf 48934106587207)) (node (lf 1728691) (lf 7305793455477668479024) (lf 1728691) (lf 1728691))) (node (node (lf 1318945) (lf 15033171973) (lf 1318945) (lf 1318945)) (node (lf 9224218816401005428890) (lf 1080989262411497526) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701911) (lf 7969669056758351577100) (lf 69825498701911) (lf 69825498701911)) (lf 16712081633))) (node (node (node (lf 1253509) (lf 3522875) (lf 1253509) (lf 1253509)) (node (lf 1400875) (lf 1116994972773449786) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 9372026978707803340900) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 6789122477532624715798) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14027202705) (lf 3416479) (lf 14027202705) (lf 14027202705)) (node (lf 105015240155279) (lf 136350985551916) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966988999) (lf 1022439171270885398) (lf 14966988999) (lf 14966988999)) (node (lf 8523735087) (lf 7674701306558673305632) (lf 8523735087) (lf 8523735087))) (node (node (lf 1270064576834265098) (lf 1008905279020367879) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068439) (lf 1130525564072607792) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147447) (lf 8191327247407931654200) (lf 8121147447) (lf 8121147447))) (node (node (lf 2617548835) (lf 17046741118) (lf 2617548835) (lf 2617548835)) (node (lf 1548461) (lf 136351925076026) (lf 1548461) (lf 1548461)) (node (lf 140202699579551) (lf 7969741114352389636108) (lf 140202699579551) (lf 140202699579551)) (lf 3227913)))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 1080990363332509798) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819341473) (lf 131955086458956) (lf 12819341473) (lf 12819341473)) (node (lf 15101321377) (lf 7010483402019495477262) (lf 15101321377) (lf 15101321377))) (node (node (lf 10403045515) (lf 3277145) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350181) (lf 1117012564959494234) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270279) (lf 1022435872064864268) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 8191327228716233981974) (lf 892971) (lf 892971))) (node (node (lf 12147925139) (lf 102265185673274) (lf 12147925139) (lf 12147925139)) (node (lf 11216124826914795094032) (lf 1116988373153005614) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396644407632368042000) (lf 1022413883174158368) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175177961) (lf 8191147092427720228900) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805747853) (lf 139646432886789) (lf 10805747853) (lf 10805747853)) (node (lf 66524279136309) (lf 9150666023434607001652) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117012018962432152) (lf 1022431477373730878) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 16712114409))) (node (node (node (lf 172037) (lf 3162407) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 810743601041932334) (lf 127005338427555) (lf 127005338427555)) (node (lf 855787295642878112) (lf 131956025983066) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 64328208785445) (lf 5903633724897170210836) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1171471) (lf 3457383) (lf 1171471) (lf 1171471)) (node (lf 103915728511117) (lf 9371729710346070769708) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 1022435872199081998) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 6789149504627947126816) (lf 1859787) (lf 1859787))) (node (node (lf 1253401) (lf 11543814188) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 8265105211006091182126) (lf 1466419) (lf 1466419)) (node (lf 8855446076609772716176) (lf 1022418281489170468) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056437) (lf 8560118003799113007142) (lf 2056437) (lf 2056437))) (node (node (lf 105014032031887) (lf 13690830855) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064422427) (lf 15435874358) (lf 33539064422427) (lf 33539064422427)) (node (lf 1126021967331868826) (lf 1130525566756962392) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1720444884563640414))) (node (node (node (lf 139271) (lf 3408183) (lf 139271) (lf 139271)) (node (lf 7046897705) (lf 1294390) (lf 7046897705) (lf 7046897705)) (node (lf 125907840344261) (lf 139654083887216) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394310) (lf 7010555462912068419604) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288473613) (lf 3473779) (lf 3288473613) (lf 3288473613)) (node (lf 34637904994319) (lf 8264979109117012951084) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323589) (lf 1044959918052671508) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177957) (lf 7674674284960909033504) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416393365) (lf 981880385338818606) (lf 12416393365) (lf 12416393365)) (node (lf 31339638464533) (lf 1144013269854765108) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1022431475763118118) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 8191246178216592326704) (lf 8121131109) (lf 8121131109))) (node (node (lf 158336117121040) (lf 15301640197) (lf 158336117121040) (lf 158336117121040)) (node (lf 4094124085) (lf 1117024657037197366) (lf 4094124085) (lf 4094124085)) (node (lf 15101321431) (lf 6789122472035066576908) (lf 15101321431) (lf 15101321431)) (lf 139654621692128))) (node (node (node (lf 1384593) (lf 3547567) (lf 1384593) (lf 1384593)) (node (lf 3154468899) (lf 1008918477321011276) (lf 3154468899) (lf 3154468899)) (node (lf 127008023044291) (lf 9372063014101892137072) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 8191075027137100775446) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (node (lf 105015105904783) (lf 9150611975841031946284) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040730767) (lf 1022408385213284378) (lf 16040730767) (lf 16040730767)) (node (lf 16175194287) (lf 8191237162221244547104) (lf 16175194287) (lf 16175194287))) (node (node (lf 14698143899) (lf 1035926877187244039) (lf 14698143899) (lf 14698143899)) (node (lf 9002857885867424759956) (lf 136351522422836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 1022421581366280248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 7969885255928744820796) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476983971) (lf 1080981567239487574) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705591) (lf 9371909862027747311674) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338137) (lf 8191147079233580695564) (lf 6510338137) (lf 6510338137)) (lf 3195149))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 1117012563415990362) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 9371954898024021098554) (lf 12819325087) (lf 12819325087)) (node (lf 53332689952801) (lf 7969849200743446724620) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7379454317793767374980) (lf 3162439) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11745468587) (lf 15436333158) (lf 11745468587) (lf 11745468587)) (node (lf 5436416071) (lf 1022405085738827788) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915945) (lf 7674593214670058078230) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161191059) (lf 3506559) (lf 14161191059) (lf 14161191059)) (node (lf 8781442908838841073806) (lf 98967723868206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040845455) (lf 1022421579353014298) (lf 16040845455) (lf 16040845455)) (node (lf 17114718383) (lf 7969930276531855818784) (lf 17114718383) (lf 17114718383))) (node (node (lf 14698373275) (lf 102263507337270) (lf 14698373275) (lf 14698373275)) (node (lf 34638441930791) (lf 8265123228703135580212) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691792317210438467608) (lf 1022439173552586808) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783975) (lf 7969930293024530235454) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335431) (lf 3244315) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 783720903766032428) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564849) (lf 9371954907919625748556) (lf 1564849) (lf 1564849)) (node (lf 1013431976446263456) (lf 8560009904213916385294) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1155085) (lf 3277149) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 1144039660281905252) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564335817) (lf 1022401787338113038) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 8191201130125690634266) (lf 614443) (lf 614443))) (node (node (lf 10256777027746147745798) (lf 117658348478550) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 132503030849705) (lf 9371783754641110941742) (lf 132503030849705) (lf 132503030849705)) (node (lf 16174948557) (lf 1022424878290599968) (lf 16174948557) (lf 16174948557)) (node (lf 132506789224625) (lf 7969822192339821985828) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 87971266199692) (lf 12483338298) (lf 87971266199692) (lf 87971266199692)) (node (lf 11511308765289750265880) (lf 1008908577555300406) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6376087627) (lf 1022435875822960708) (lf 6376087627) (lf 6376087627)) (lf 16711884985))) (node (node (node (lf 1351813) (lf 3522861) (lf 1351813) (lf 1351813)) (node (lf 1035923583015338118) (lf 981880386882322478) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13624713411) (lf 131956428636256) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 6936696429023057936404) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 96217938911371) (lf 3391851) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 8043591158634331406380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504331) (lf 1022407285298987028) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023323630321834) (lf 6789194540624220913696) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214797333) (lf 1116987274514333740) (lf 2214797333) (lf 2214797333)) (node (lf 3691405331) (lf 9371954891426951331886) (lf 3691405331) (lf 3691405331)) (node (lf 6107586579) (lf 1022431475628900388) (lf 6107586579) (lf 6107586579)) (node (lf 2023651) (lf 6936804530807277813808) (lf 2023651) (lf 2023651))) (node (node (lf 122608365592719) (lf 1117004866834595916) (lf 122608365592719) (lf 122608365592719)) (node (lf 11584825526706189451290) (lf 1117010363385823286) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 794715) (lf 6493893502061884063756) (lf 794715) (lf 794715)) (lf 17114718431))) (node (node (node (lf 79791760605869320014184452) (lf 3277113) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 131951999451190) (lf 11879653541) (lf 11879653541)) (node (lf 1026932878649892996) (lf 8486529214475047567450) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 7010609506107596963860) (lf 1908841) (lf 1908841))) (node (node (lf 9731956877) (lf 3424633) (lf 9731956877) (lf 9731956877)) (node (lf 91277957943850287122169870) (lf 8855355984270085161004) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 936861435992506508) (lf 1022413882503069718) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906480301) (lf 7231970441589584003104) (lf 15906480301) (lf 15906480301))) (node (node (lf 7969822190145161576596) (lf 1144009971319816199) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973740197) (lf 8855274923874838855732) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 1022421580829409328) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712114405) (lf 7010609525898806263864) (lf 16712114405) (lf 16712114405))) (node (node (lf 15100813471) (lf 15436128358) (lf 15100813471) (lf 15100813471)) (node (lf 12685107373) (lf 9371864826031473524794) (lf 12685107373) (lf 12685107373)) (node (lf 140202699612375) (lf 7674566187574735667212) (lf 140202699612375) (lf 140202699612375)) (lf 3326211)))) (node (node (node (node (lf 155659) (lf 3195157) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1144037459580928096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 9372026955618059157562) (lf 17114325151) (lf 17114325151)) (node (lf 53332287299617) (lf 5903633721598635327502) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1812062219) (lf 3342663) (lf 1812062219) (lf 1812062219)) (node (lf 11745452195) (lf 981902377114878038) (lf 11745452195) (lf 11745452195)) (node (lf 5973286981) (lf 1022413881831981068) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579048063176) (lf 6936804516513626652694) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7748434236364146507923) (lf 117656804573189) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 8855247898978539700270) (lf 1450033) (lf 1450033)) (node (lf 1071978771065159822) (lf 1022435873004388378) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129454063665) (lf 8560262115688654241824) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8043618172539877081226) (lf 117656670355510) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 93696104730989123407855654) (lf 8486529193584326639668) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930391) (lf 1022425979681292348) (lf 136904298930391) (lf 136904298930391)) (node (lf 66527500640313) (lf 8191327254005001420868) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597579) (lf 3277089) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 963864888861179948) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685025441) (lf 125358687682646) (lf 12685025441) (lf 12685025441)) (node (lf 811075) (lf 7674638246268285353998) (lf 811075) (lf 811075))) (node (node (lf 9887797121270329483268) (lf 3375461) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 90673421238059478307602444) (lf 1144050655398183032) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 1022408384407977998) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 6493992592248802672672) (lf 2056429) (lf 2056429))) (node (node (lf 118208171548823) (lf 131951999639664) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879686313) (lf 117659421818926) (lf 11879686313) (lf 11879686313)) (node (lf 16175079633) (lf 1022439171941974048) (lf 16175079633) (lf 16175079633)) (node (lf 958515) (lf 7969930278730879074340) (lf 958515) (lf 958515))) (node (node (lf 103364831641740) (lf 1026922978548154426) (lf 103364831641740) (lf 103364831641740)) (node (lf 16711622837) (lf 13690830902) (lf 16711622837) (lf 16711622837)) (node (lf 6107521051) (lf 1022435875957178438) (lf 6107521051) (lf 6107521051)) (lf 2056411))) (node (node (node (lf 188423) (lf 3178801) (lf 188423) (lf 188423)) (node (lf 3825541159) (lf 837768497341087796) (lf 3825541159) (lf 3825541159)) (node (lf 1613893) (lf 131956697071716) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 8560009907512451268628) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 6420178585566483398790) (lf 3408241) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 9371756731943835041836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 1022420479438716948) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 7305703374689027883040) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972959257) (lf 95666437537838) (lf 5972959257) (lf 5972959257)) (node (lf 12550824099) (lf 9371981913024715604014) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 1022413883576811558) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 8191201142220318539824) (lf 2056403) (lf 2056403))) (node (node (lf 8191210140627843104910) (lf 14362402902) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224227824150620029098) (lf 1035951066443415606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911)) (lf 2089209))) (node (node (node (lf 1384583) (lf 3440955) (lf 1384583) (lf 1384583)) (node (lf 15637815465) (lf 963872585442574394) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821732469624815622) (lf 8855473106447699329120) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 6051252714582900473878) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 97318524510351) (lf 125355869110316) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062963875027648652) (lf 1022425977131155478) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584210991) (lf 8191201133424225517600) (lf 7584210991) (lf 7584210991))) (node (node (lf 1270046982567772170) (lf 837768495663366196) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 101716973625493) (lf 8412634130898297126964) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 1022431476434206768) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 7674701319752812838968) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319057) (lf 16107233392) (lf 1319057) (lf 1319057)) (node (lf 12685107373) (lf 125356808634426) (lf 12685107373) (lf 12685107373)) (node (lf 140202699612319) (lf 7231862344203410636812) (lf 140202699612319) (lf 140202699612319)) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 3162391) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 1117018060839911524) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551768223) (lf 123158993305676) (lf 140200551768223) (lf 140200551768223)) (node (lf 123710025179297) (lf 6493974567954688507918) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10403029131) (lf 3178841) (lf 10403029131) (lf 10403029131)) (node (lf 12550758539) (lf 1008926173902405722) (lf 12550758539) (lf 12550758539)) (node (lf 7047159881) (lf 1022424876948422668) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579047833768) (lf 7969840199041750106134) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10182836929063844724740) (lf 98966650789940) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 62125695688721) (lf 963865983540707374) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192781) (lf 1022408385615937568) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312604388730732592) (lf 6789194542823244169252) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094669) (lf 125353251864630) (lf 10403094669) (lf 10403094669)) (node (lf 1515577) (lf 8855473082258443518004) (lf 1515577) (lf 1515577)) (node (lf 1117015867454570696) (lf 1022439173821022268) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130793) (lf 8191327260602071187536) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 1035922482899238956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1515697) (lf 123159932829786) (lf 1515697) (lf 1515697)) (node (lf 1859779) (lf 7969849201842958352398) (lf 1859779) (lf 1859779))) (node (node (lf 13758505101) (lf 3359079) (lf 13758505101) (lf 13758505101)) (node (lf 103915728511141) (lf 8264925065921484406828) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679563) (lf 1022424877082640398) (lf 1679563) (lf 1679563)) (node (lf 2056431) (lf 7969732118148251156512) (lf 2056431) (lf 2056431))) (node (node (lf 963853893275631750) (lf 94567060127788) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16174686377) (lf 131953073193006) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353741) (lf 1022408385884373028) (lf 132506252353741) (lf 132506252353741)) (node (lf 811059) (lf 6936804525309719674918) (lf 811059) (lf 811059))) (node (node (lf 87421577519247) (lf 1144016568994218042) (lf 87421577519247) (lf 87421577519247)) (node (lf 1116994424494424216) (lf 14630469686) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122610245066907) (lf 1022439175163199568) (lf 122610245066907) (lf 122610245066907)) (lf 2089087))) (node (node (node (lf 1237127) (lf 3309873) (lf 1237127) (lf 1237127)) (node (lf 7046766629) (lf 1144013272002838580) (lf 7046766629) (lf 7046766629)) (node (lf 112713432342723) (lf 136354877866086) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563847118798886) (lf 6936723450620822208532) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473615) (lf 3359091) (lf 3288473615) (lf 3288473615)) (node (lf 34637904994343) (lf 7527109346167288709164) (lf 34637904994343) (lf 34637904994343)) (node (lf 5167947789) (lf 1022431474555158548) (lf 5167947789) (lf 5167947789)) (node (lf 7315693613) (lf 8560081971703559094304) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393367) (lf 918829990555516974) (lf 12416393367) (lf 12416393367)) (node (lf 33538930286643) (lf 837768490630168628) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587159) (lf 1022421580158320678) (lf 48934106587159) (lf 48934106587159)) (node (lf 9224480056518695862450) (lf 7969876242132420296752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 158331889188880) (lf 15033475168) (lf 158331889188880) (lf 158331889188880)) (node (lf 9224227823600260169882) (lf 1144039658134208566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 6051252709085342334988) (lf 69825364451415) (lf 69825364451415)) (lf 2040049))) (node (node (node (lf 1384581) (lf 3244349) (lf 1384581) (lf 1384581)) (node (lf 3154485291) (lf 1144016570537721914) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 9372063007504822370404) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 7010483406417541988374) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7674638256168252850316) (lf 3441021) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131403519221903) (lf 139649520484396) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027382927) (lf 1044959918186889238) (lf 14027382927) (lf 14027382927)) (node (lf 16175194343) (lf 7969849211738563002400) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671579283) (lf 1008905281637974068) (lf 10671579283) (lf 10671579283)) (node (lf 134702322458773) (lf 125356405981236) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 1044959919931719728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 7969849227131725791292) (lf 8523800679) (lf 8523800679))) (node (node (lf 11208532131) (lf 17046683655) (lf 11208532131) (lf 11208532131)) (node (lf 12685058221) (lf 139650460008506) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 7010555458514021908492) (lf 17114587295) (lf 17114587295)) (lf 3260681)))) (node (node (node (node (lf 1335429) (lf 3293463) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 1117019160351539302) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564861) (lf 136353133035596) (lf 1564861) (lf 1564861)) (node (lf 15101272273) (lf 7305631307199385174030) (lf 15101272273) (lf 15101272273))) (node (node (lf 11476787339) (lf 3293529) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 1144034162723766362) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 1022439170599796748) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 7674566195271317061658) (lf 909411) (lf 909411))) (node (node (lf 12147957909) (lf 102265185689658) (lf 12147957909) (lf 12147957909)) (node (lf 97318524526761) (lf 1144009971319881774) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396716473473078722576) (lf 1130500274231050272) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175177937) (lf 8560081973902582349860) (lf 16175177937) (lf 16175177937))) (node (node (lf 12684894357) (lf 139646903238710) (lf 12684894357) (lf 12684894357)) (node (lf 66524279136297) (lf 9372026952319524274228) (lf 66524279136297) (lf 66524279136297)) (node (lf 9150593986187843141784) (lf 1022435875420307518) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 16712114393))) (node (node (node (lf 303109) (lf 3227943) (lf 303109) (lf 303109)) (node (lf 783718705347707014) (lf 837765198806204462) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4765294659) (lf 136354072559706) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 6789077440436839301140) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1215980696489771014) (lf 3539303) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 130304007577741) (lf 810742494550982700) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663171) (lf 1022439170734014478) (lf 1663171) (lf 1663171)) (node (lf 1859755) (lf 7010510433512864399392) (lf 1859755) (lf 1859755))) (node (node (lf 1677910037) (lf 11543085063) (lf 1677910037) (lf 1677910037)) (node (lf 3691421747) (lf 8265123225404600696878) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1022420480512458788) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 7969840207837843128358) (lf 2007267) (lf 2007267))) (node (node (lf 122606218076303) (lf 13691314252) (lf 122606218076303) (lf 122606218076303)) (node (lf 34638576115739) (lf 16107044918) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126021967331803290) (lf 1044959922616074328) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1720444884563640382))) (node (node (node (lf 204817) (lf 3424567) (lf 204817) (lf 204817)) (node (lf 11342766245) (lf 119857371365430) (lf 11342766245) (lf 11342766245)) (node (lf 918844288368394372) (lf 139654620758136) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 8191147083631627206676) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5435957261) (lf 3539315) (lf 5435957261) (lf 5435957261)) (node (lf 61027123601455) (lf 9371783753541599313964) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912724033677) (lf 1022401787874983958) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 7969822190140798730272) (lf 16175177933) (lf 16175177933))) (node (node (lf 14563877013) (lf 1080959577006932014) (lf 14563877013) (lf 14563877013)) (node (lf 33538661720085) (lf 7527109350565335220276) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641470535) (lf 1022435873809694758) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121131061) (lf 8560181059691454447664) (lf 8121131061) (lf 8121131061))) (node (node (lf 1297089471455625232) (lf 15301910628) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4094124077) (lf 1144046255204073526) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162911) (lf 6936696424625011425292) (lf 123710025162911) (lf 123710025162911)) (lf 3162371))) (node (node (node (lf 1646737) (lf 3195205) (lf 1646737) (lf 1646737)) (node (lf 3959808043) (lf 14362591318) (lf 3959808043) (lf 3959808043)) (node (lf 15503909063) (lf 1022395190134030348) (lf 15503909063) (lf 15503909063)) (node (lf 136904835916005) (lf 8560009908611962896406) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 105015105872015) (lf 9150620983040286703660) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966939847) (lf 1130494776270176282) (lf 14966939847) (lf 14966939847)) (node (lf 17114718439) (lf 8560172043696106668064) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550627475) (lf 1035926879402246196) (lf 12550627475) (lf 12550627475)) (node (lf 9002839869819446395028) (lf 139650057355316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 1022424879901212728) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 7969930291925018607676) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013854883) (lf 1117010364258517078) (lf 12013854883) (lf 12013854883)) (node (lf 69823216705583) (lf 8265123232001670463546) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338129) (lf 7969822179145682452492) (lf 6510338129) (lf 6510338129)) (lf 3244301))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 1144034161180262490) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 8486529196882861523002) (lf 17114325179) (lf 17114325179)) (node (lf 6510288977) (lf 7969930265536739541004) (lf 6510288977) (lf 6510288977))) (node (node (lf 1138699) (lf 3211591) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 16107421808) (lf 11611234467) (lf 11611234467)) (node (lf 5973286983) (lf 1130491476795719692) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803301) (lf 6789194535126662774806) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403111059) (lf 3539327) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651726) (lf 7896017207143898185774) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159878) (lf 1022424877887946778) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958063) (lf 8191291205416773091360) (lf 1958063) (lf 1958063))) (node (node (lf 102815008776339) (lf 112159246352438) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930775) (lf 8855419039062914973748) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900403601495359512) (lf 1044959920468590648) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114783959) (lf 8191291221909447508030) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597575) (lf 3178785) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 810742501530304556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564833) (lf 9150666036628746534988) (lf 1564833) (lf 1564833)) (node (lf 1859683) (lf 6936714440123032567822) (lf 1859683) (lf 1859683))) (node (node (lf 9887652990688889487364) (lf 3318163) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90673421184014633310388236) (lf 1144040759793533030) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638077641) (lf 1022405085873045518) (lf 15638077641) (lf 15638077641)) (node (lf 13355938164704931299370) (lf 7969930273233320935450) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 84023517546404981246148614) (lf 119857371734106) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879702673) (lf 112161863598126) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 1022425977802244128) (lf 14027432081) (lf 14027432081)) (node (lf 16174948529) (lf 8560118002699601379364) (lf 16174948529) (lf 16174948529))) (node (node (lf 103364831690900) (lf 963872583899070522) (lf 103364831690900) (lf 103364831690900)) (node (lf 11511308765289616048152) (lf 1080966172666970166) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6376087579) (lf 1022439174357893188) (lf 6376087579) (lf 6376087579)) (lf 136904835801273))) (node (node (node (lf 1613957) (lf 3359023) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 1080959578684653614) (lf 1384489) (lf 1384489)) (node (lf 14161584323) (lf 136354475212896) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 7010483405318030360596) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10671480971) (lf 3457387) (lf 10671480971) (lf 10671480971)) (node (lf 8707655931444491223180) (lf 8264952087519248678956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 1022408384810631188) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 6936768493214165762080) (lf 1941613) (lf 1941613))) (node (node (lf 3825410069) (lf 1144008872278605868) (lf 3825410069) (lf 3825410069)) (node (lf 12550840499) (lf 8486529190285791756334) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 1022435873675477028) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 8191183127821809025072) (lf 2023635) (lf 2023635))) (node (node (lf 7010483411371519295630) (lf 1144026464464650316) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11584834533905444192282) (lf 1008926169741606966) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 745549) (lf 6936615359831718608908) (lf 745549) (lf 745549)) (lf 17114587327))) (node (node (node (lf 1106053) (lf 3309881) (lf 1106053) (lf 1106053)) (node (lf 12416524453) (lf 136350046027830) (lf 12416524453) (lf 12416524453)) (node (lf 1630279) (lf 9150666044325327929434) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 7674692292762348781588) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715087) (lf 3449251) (lf 10805715087) (lf 10805715087)) (node (lf 91277957943850287122137102) (lf 117659287601196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707800064226900869260) (lf 1022418280549646358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994217999302828) (lf 7305757417884556427296) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1269787) (lf 1144009971924451374) (lf 1269787) (lf 1269787)) (node (lf 101716973740181) (lf 9371783757939645825076) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653084887) (lf 1130507971886301232) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712114357) (lf 7674692312553558081592) (lf 16712114357) (lf 16712114357))) (node (node (lf 15100813471) (lf 15435874311) (lf 15100813471) (lf 15100813471)) (node (lf 1548475) (lf 117660227125306) (lf 1548475) (lf 1548475)) (node (lf 122610245099679) (lf 7969714092754625363980) (lf 122610245099679) (lf 122610245099679)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 3277077) (lf 286731) (lf 286731)) (node (lf 88255274414891845003001860) (lf 1035953267547095140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015911243935) (lf 9372062984415078187066) (lf 105015911243935) (lf 105015911243935)) (node (lf 12986944728738332016672) (lf 7305586271203111387150) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 2885902347) (lf 3211601) (lf 2885902347) (lf 2885902347)) (node (lf 12550791339) (lf 1008923974879150166) (lf 12550791339) (lf 12550791339)) (node (lf 7047028805) (lf 1022418279878557708) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579048063144) (lf 7674674279463350894614) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1220629) (lf 126452897726469) (lf 1220629) (lf 1220629)) (node (lf 26941189365777) (lf 9371756733043346669614) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071978771065127054) (lf 1022439171539320858) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13577312605488510992464) (lf 8560289137286418513952) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805797013) (lf 117656804573238) (lf 10805797013) (lf 10805797013)) (node (lf 93696104730989123407855638) (lf 8855464075059188760628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509721) (lf 1022431477239513148) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496543863466164312) (lf 8560262135479863541828) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1335443) (lf 3326241) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 981879287370694700) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548465) (lf 126458199326806) (lf 1548465) (lf 1548465)) (node (lf 811043) (lf 7969786151448175050766) (lf 811043) (lf 811043))) (node (node (lf 11610988683) (lf 3391845) (lf 11610988683) (lf 11610988683)) (node (lf 97318390292645) (lf 783720896786710572) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107537483) (lf 1022413881966198798) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 6789140497428692369440) (lf 1941707) (lf 1941707))) (node (node (lf 118208171532435) (lf 136350046134392) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879686289) (lf 119858445107246) (lf 11879686289) (lf 11879686289)) (node (lf 15101206673) (lf 1130525562998865952) (lf 15101206673) (lf 15101206673)) (node (lf 974947) (lf 8191327236412815376420) (lf 974947) (lf 974947))) (node (node (lf 88521357615247) (lf 1035930177937129530) (lf 88521357615247) (lf 88521357615247)) (node (lf 136901614280873) (lf 1008918473160097846) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232909840411) (lf 1022439174492110918) (lf 52232909840411) (lf 52232909840411)) (lf 2056379))) (node (node (node (lf 319495) (lf 3211569) (lf 319495) (lf 319495)) (node (lf 7046766631) (lf 12080889908) (lf 7046766631) (lf 7046766631)) (node (lf 11953832472922519257092) (lf 136354743648356) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 6493992585651732906004) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 837764092583657516) (lf 1433647) (lf 1433647)) (node (lf 5436448837) (lf 1022421578950361108) (lf 5436448837) (lf 5436448837)) (node (lf 7584194605) (lf 7674638256163890004000) (lf 7584194605) (lf 7584194605))) (node (node (lf 5973155865) (lf 95666571755566) (lf 5973155865) (lf 5973155865)) (node (lf 12550824083) (lf 9150666020136072118318) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 1022418281623388198) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 7969849220534656024624) (lf 1859795) (lf 1859795))) (node (node (lf 8191210140627843072142) (lf 14630821978) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9224227824150620029082) (lf 1144037459110920246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034775) (lf 5903633720499123699724) (lf 53332690034775) (lf 53332690034775)) (lf 2089201))) (node (node (node (lf 1646727) (lf 3473723) (lf 1646727) (lf 1646727)) (node (lf 15637881001) (lf 1008908581716361274) (lf 15637881001) (lf 15637881001)) (node (lf 12027736550504451858438) (lf 9371981940512506298464) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66527500754985) (lf 6125039690877872898070) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14026940557) (lf 3375485) (lf 14026940557) (lf 14026940557)) (node (lf 105015240155303) (lf 126455380754476) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966989003) (lf 1022431474689376278) (lf 14966989003) (lf 14966989003)) (node (lf 8523735143) (lf 7231979448788838760480) (lf 8523735143) (lf 8523735143))) (node (node (lf 1270064574753816586) (lf 12080685108) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 134702591025317) (lf 8486421107193269551156) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631447) (lf 1022435874480783408) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 7969849224932702535736) (lf 8121147495) (lf 8121147495))) (node (node (lf 1843361) (lf 16644087928) (lf 1843361) (lf 1843361)) (node (lf 12685058221) (lf 126456320278586) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 7969732107153134878732) (lf 17114587351) (lf 17114587351)) (lf 3178761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1144039658604183652) (lf 125906229436579) (lf 125906229436579)) (node (lf 1144019321196232862) (lf 125358016593996) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15101321425) (lf 6789122473134578204686) (lf 15101321425) (lf 15101321425))) (node (node (lf 11476770955) (lf 3211609) (lf 11476770955) (lf 11476770955)) (node (lf 6862972516324592599178) (lf 1026940572411920474) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512069) (lf 1022425976460066828) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052578913616040) (lf 8191201127926667378710) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1243022086067363844) (lf 98966650806324) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 11215841098488869093392) (lf 1008901980485500974) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192777) (lf 1130494776672829472) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194321) (lf 6936768495413189017636) (lf 16175194321) (lf 16175194321))) (node (node (lf 12684845205) (lf 131950321729590) (lf 12684845205) (lf 12684845205)) (node (lf 31339772813353) (lf 9150620987438333214772) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008925627905540248) (lf 1044959920737026108) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712130777) (lf 8560262142076933308496) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1089541) (lf 3260709) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553286) (lf 1116987276192055340) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1515681) (lf 125358956118106) (lf 1515681) (lf 1515681)) (node (lf 1859747) (lf 7969930266636251168782) (lf 1859747) (lf 1859747))) (node (node (lf 13758734477) (lf 3408231) (lf 13758734477) (lf 13758734477)) (node (lf 97318390243469) (lf 8486285994806401679404) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 1022425976594284558) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 8191093047033168429088) (lf 1958091) (lf 1958091))) (node (node (lf 963857191877664902) (lf 837764097616855084) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16174686353) (lf 136351119769646) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556881) (lf 1130494776941264932) (lf 123709085556881) (lf 123709085556881)) (node (lf 13651122103079349665842) (lf 7674674288259443916838) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 105014032031895) (lf 13690830853) (lf 105014032031895) (lf 105014032031895)) (node (lf 1531963) (lf 15033172022) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 1044959922079203408) (lf 122610245001371) (lf 122610245001371)) (lf 69826975096895))) (node (node (node (lf 1368199) (lf 3375413) (lf 1368199) (lf 1368199)) (node (lf 3825606697) (lf 102265185058870) (lf 3825606697) (lf 3825606697)) (node (lf 125907571876035) (lf 139653412798566) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563297027211302) (lf 6789194534027151147028) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5435957263) (lf 3391859) (lf 5435957263) (lf 5435957263)) (node (lf 26941189316623) (lf 102266124582956) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 1022435872601735188) (lf 114912724082829) (lf 114912724082829)) (node (lf 893005) (lf 6936804522011184791584) (lf 893005) (lf 893005))) (node (node (lf 14563877015) (lf 11678031918) (lf 14563877015) (lf 14563877015)) (node (lf 33538930286629) (lf 12080037940) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 1022424878693253158) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007157) (lf 8560172052492199690288) (lf 2007157) (lf 2007157))) (node (node (lf 1297089471455625232) (lf 15033171975) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1548349) (lf 1117019159478976566) (lf 1548349) (lf 1548349)) (node (lf 15101321435) (lf 6125039685380314759180) (lf 15101321435) (lf 15101321435)) (lf 2040033))) (node (node (node (lf 1646725) (lf 3162431) (lf 1646725) (lf 1646725)) (node (lf 3959791659) (lf 13691502668) (lf 3959791659) (lf 3959791659)) (node (lf 14430036163) (lf 9372026979807314968678) (lf 14430036163) (lf 14430036163)) (node (lf 108807751456828358694338600) (lf 7674566193072293806102) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (node (lf 105015105904807) (lf 8265123224305089069100) (lf 105015105904807) (lf 105015105904807)) (node (lf 16040845521) (lf 1022405086678351898) (lf 16040845521) (lf 16040845521)) (node (lf 17114734831) (lf 8191210140623480274976) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671579275) (lf 1026919680013271092) (lf 10671579275) (lf 10671579275)) (node (lf 6936804533563976614036) (lf 126455917625396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 1130531061630828592) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 8191210156016643063868) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476967587) (lf 17046757502) (lf 11476967587) (lf 11476967587)) (node (lf 1564735) (lf 8043744288718243676218) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161194654) (lf 7674638245168773726220) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3293449)))) (node (node (node (node (lf 1597573) (lf 3326231) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 1144040758115811430) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819308721) (lf 139651667968076) (lf 12819308721) (lf 12819308721)) (node (lf 123709622460577) (lf 7674566188674247294990) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 33538393350157) (lf 1026943870946803808) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399365) (lf 1044959917515800588) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 7969714100451206758426) (lf 909387) (lf 909387))) (node (node (lf 810731505810817156) (lf 112160790339660) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11879702701) (lf 102266258800686) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461164236816) (lf 1022418281220735008) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177905) (lf 6936804524210208047140) (lf 16175177905) (lf 16175177905))) (node (node (lf 12684894349) (lf 139646432886791) (lf 12684894349) (lf 12684894349)) (node (lf 66524279136281) (lf 9372062981116543303732) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117015867454455960) (lf 1044959920871243838) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 16712114361))) (node (node (node (lf 565253) (lf 3260711) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 918829992099020846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5033730115) (lf 139652607492186) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280612) (lf 6051252713483388846100) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9961448974183116652550) (lf 3178857) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915460010125) (lf 7527082324569524437036) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794251) (lf 1044959917650018318) (lf 1794251) (lf 1794251)) (node (lf 2056395) (lf 7674593220167616217120) (lf 2056395) (lf 2056395))) (node (node (lf 2214797335) (lf 11543830572) (lf 2214797335) (lf 2214797335)) (node (lf 3959857203) (lf 8855419035764380090414) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 1022421580024102948) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 7674701309857208188966) (lf 2007251) (lf 2007251))) (node (node (lf 122608365592731) (lf 981896878013235276) (lf 122608365592731) (lf 122608365592731)) (node (lf 11584834534455804051498) (lf 16643981366) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1126020317460381850) (lf 1044959923018727518) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1720444884563509310))) (node (node (node (lf 335889) (lf 3473719) (lf 335889) (lf 335889)) (node (lf 11879653543) (lf 123155906297910) (lf 11879653543) (lf 11879653543)) (node (lf 8412634141899923931268) (lf 8486529212276024311894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 6936804515414115024916) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288604689) (lf 3252619) (lf 3288604689) (lf 3288604689)) (node (lf 34637770711055) (lf 112161729380396) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 1022405086409916438) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177901) (lf 8191183119025716002848) (lf 16175177901) (lf 16175177901))) (node (node (lf 12416458905) (lf 1116988374025961518) (lf 12416458905) (lf 12416458905)) (node (lf 93091568025198314593337380) (lf 102266661453876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 1022439172344627238) (lf 52232641372183) (lf 52232641372183)) (node (lf 958565) (lf 7969930285327948841008) (lf 958565) (lf 958565))) (node (node (lf 10805829785) (lf 15301640199) (lf 10805829785) (lf 10805829785)) (node (lf 4094074925) (lf 1144050653250650166) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 7010483400919983849484) (lf 17114603743) (lf 17114603743)) (lf 3195139))) (node (node (node (lf 1384601) (lf 3227973) (lf 1384601) (lf 1384601)) (node (lf 3154468875) (lf 14631026778) (lf 3154468875) (lf 3154468875)) (node (lf 8486466154191170060422) (lf 1022398488668962828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659657) (lf 6936714444521079078934) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 131404458745999) (lf 9371981911925203976236) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966939791) (lf 1022413882771505178) (lf 14966939791) (lf 14966939791)) (node (lf 1958119) (lf 7674737335355692335136) (lf 1958119) (lf 1958119))) (node (node (lf 14698111123) (lf 1144013269854748677) (lf 14698111123) (lf 14698111123)) (node (lf 9002857884217955877012) (lf 8043744285419708792884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1022425979412856888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114800375) (lf 8191291220809935880252) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013887651) (lf 1008926172358901850) (lf 12013887651) (lf 12013887651)) (node (lf 69823216672815) (lf 9150566947541339553850) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338081) (lf 7010609501709550452748) (lf 6510338081) (lf 6510338081)) (lf 3260685))))) (node (node (node (node (node (lf 286727) (lf 3260687) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 1035951068658057312) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 9371972912422530613306) (lf 12819226783) (lf 12819226783)) (node (lf 6510288929) (lf 8191327223218675843084) (lf 6510288929) (lf 6510288929))) (node (node (lf 1006739467) (lf 3260743) (lf 1006739467) (lf 1006739467)) (node (lf 12550774955) (lf 16644292728) (lf 12550774955) (lf 12550774955)) (node (lf 7047028807) (lf 1022407284762116108) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899593) (lf 7969786155846221561878) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013723795) (lf 1105925) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715618958) (lf 8264952088618760306734) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 999913480043151502) (lf 1022425977399590938) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1974385) (lf 8560226086891635212320) (lf 1974385) (lf 1974385))) (node (node (lf 102815008776331) (lf 1089590) (lf 102815008776331) (lf 102815008776331)) (node (lf 31339772698647) (lf 9371927873127721943092) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900407449987383320) (lf 1022421581634715708) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16577781975) (lf 8191327250706466537534) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1204363) (lf 3211553) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855876) (lf 837764099294576684) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12685090993) (lf 119861129461846) (lf 12685090993) (lf 12685090993)) (node (lf 827491) (lf 7969732108252646506510) (lf 827491) (lf 827491))) (node (node (lf 9887797105876965343236) (lf 3375457) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 90673421238059478307651596) (lf 1117024659587399792) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143177) (lf 1130491476929937422) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 8191327230915257237530) (lf 1958125) (lf 1958125))) (node (node (lf 10256777044238889312262) (lf 126454441500774) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16174686383) (lf 8855355985369596788782) (lf 16174686383) (lf 16174686383)) (node (lf 15101206729) (lf 1022431475360464928) (lf 15101206729) (lf 15101206729)) (node (lf 8892402629997261095088) (lf 7674692301558441803812) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 103364831690892) (lf 981886982408585274) (lf 103364831690892) (lf 103364831690892)) (node (lf 12416622761) (lf 1116994970222805046) (lf 12416622761) (lf 12416622761)) (node (lf 6107586635) (lf 1044959921273897028) (lf 6107586635) (lf 6107586635)) (lf 9187586568371679461560))) (node (node (node (lf 1105927) (lf 3457327) (lf 1105927) (lf 1105927)) (node (lf 2751782949) (lf 1144009973467955246) (lf 2751782949) (lf 2751782949)) (node (lf 14161600707) (lf 139653010145376) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 7674566191972782178324) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11745222795) (lf 3285391) (lf 11745222795) (lf 11745222795)) (node (lf 8707709976289488486540) (lf 8412526040109193527340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448843) (lf 1022413882368851988) (lf 5436448843) (lf 5436448843)) (node (lf 7584194661) (lf 7010555469509138186272) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972893717) (lf 1144008872412823596) (lf 5972893717) (lf 5972893717)) (node (lf 12148170915) (lf 9371972905825460846638) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 1022439172210409508) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 8560118009296671146032) (lf 2023603) (lf 2023603))) (node (node (lf 8191075032088930599054) (lf 1144026464598868044) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103916399648923) (lf 1117012562409111606) (lf 103916399648923) (lf 103916399648923)) (node (lf 794701) (lf 7674485122781442850828) (lf 794701) (lf 794701)) (lf 9408965512754617893054))) (node (node (node (lf 1187975) (lf 3359035) (lf 1187975) (lf 1187975)) (node (lf 15637749925) (lf 139648580960310) (lf 15637749925) (lf 15637749925)) (node (lf 12027664485213765386246) (lf 8486529217773582450784) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500755045) (lf 8560145015501272629268) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456911) (lf 3473785) (lf 11879456911) (lf 11879456911)) (node (lf 91277957943849737030778894) (lf 119858310889516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062963875027697804) (lf 1022420479572934678) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584211047) (lf 7674692299359418548256) (lf 7584211047) (lf 7584211047))) (node (node (lf 50031738707987) (lf 98964972421172) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996995749) (lf 112162266251316) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881943) (lf 1022424879364341808) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547829) (lf 7969840217733447778360) (lf 16443547829) (lf 16443547829))) (node (node (lf 1319065) (lf 15436144742) (lf 1319065) (lf 1319065)) (node (lf 103916399665325) (lf 119859250413626) (lf 103916399665325) (lf 103916399665325)) (node (lf 17114587355) (lf 8191075021639542636556) (lf 17114587355) (lf 17114587355)) (lf 3514795)))) (node (node (node (node (lf 548875) (lf 3293461) (lf 548875) (lf 548875)) (node (lf 125905424130211) (lf 1035953267681312868) (lf 125905424130211) (lf 125905424130211)) (node (lf 140200551866543) (lf 117661435084876) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025179345) (lf 6051252710184853962766) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5033385995) (lf 3244369) (lf 5033385995) (lf 5033385995)) (node (lf 11745452171) (lf 1026938373388664918) (lf 11745452171) (lf 11745452171)) (node (lf 5973352521) (lf 1022420478901846028) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 8191183113528157863958) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10182836929063844724740) (lf 94568604278828) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 62125695688749) (lf 837765192095285294) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978770662473870) (lf 1044959918455324698) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510992432) (lf 6936723459416915230756) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805797005) (lf 119855827861558) (lf 10805797005) (lf 10805797005)) (node (lf 93696104703966975552176150) (lf 9150611980239078457396) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136903762043081) (lf 1022435875286089788) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466164280) (lf 7969930297422576746566) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1008900885134966828) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548449) (lf 131955757547606) (lf 1548449) (lf 1548449)) (node (lf 1876195) (lf 7010609502809062080526) (lf 1876195) (lf 1876195))) (node (node (lf 13758472331) (lf 3424613) (lf 13758472331) (lf 13758472331)) (node (lf 97318390292621) (lf 6862972516317008347180) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107521091) (lf 1022418280012775438) (lf 6107521091) (lf 6107521091)) (node (lf 1941675) (lf 6936714450018637217824) (lf 1941675) (lf 1941675))) (node (node (lf 711652314142883974) (lf 136350046150776) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16174686381) (lf 123156980039726) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556937) (lf 1044959918857977888) (lf 123709085556937) (lf 123709085556937)) (node (lf 974899) (lf 6789194543922755797030) (lf 974899) (lf 974899))) (node (node (lf 88521357582479) (lf 1116994971095728186) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622825) (lf 1144026463994478646) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 1044959921408114758) (lf 50033349713947) (lf 50033349713947)) (lf 892989))) (node (node (node (lf 581639) (lf 3244337) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 981883685417205812) (lf 3288670245) (lf 3288670245)) (node (lf 11953940559313576148996) (lf 139653278580836) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273252903) (lf 7231862348601457147924) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140973581) (lf 3457393) (lf 1140973581) (lf 1140973581)) (node (lf 26941189349415) (lf 11543167020) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 1022424877485293588) (lf 44535388872717) (lf 44535388872717)) (node (lf 893029) (lf 7969786161343779700768) (lf 893029) (lf 893029))) (node (node (lf 10268893333) (lf 837765197128482862) (lf 10268893333) (lf 10268893333)) (node (lf 837768498751226002) (lf 9372026949020989390894) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1761367) (lf 1130504672680280102) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 8191210149419573297200) (lf 1859763) (lf 1859763))) (node (node (lf 8191210140077751713934) (lf 14630838362) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150619963546) (lf 1035953265466703926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701915) (lf 6493929530858903093260) (lf 69825498701915) (lf 69825498701915)) (lf 2089185))) (node (node (node (lf 1187973) (lf 3506491) (lf 1187973) (lf 1187973)) (node (lf 8560118009301034123428) (lf 1080966175754420282) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13490512067) (lf 9371981942711529554020) (lf 13490512067) (lf 13490512067)) (node (lf 66528037642341) (lf 6493974572352735019030) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027071633) (lf 3391869) (lf 14027071633) (lf 14027071633)) (node (lf 97318524477583) (lf 131952938975276) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415695) (lf 1022435872735952918) (lf 14027415695) (lf 14027415695)) (node (lf 7449927727) (lf 7305766425083811184672) (lf 7449927727) (lf 7449927727))) (node (node (lf 1270064576834265106) (lf 12080701492) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 134702591025301) (lf 119858847760436) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 1022439173015715888) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 8560145035292481929272) (lf 8121147479) (lf 8121147479))) (node (node (lf 1335331) (lf 16644104312) (lf 1335331) (lf 1335331)) (node (lf 1548469) (lf 131953878499386) (lf 1548469) (lf 1548469)) (node (lf 14967038111) (lf 8191093036038052151308) (lf 14967038111) (lf 14967038111)) (lf 3211529)))) (node (node (node (node (lf 1138821) (lf 3227927) (lf 1138821) (lf 1138821)) (node (lf 99517413531813) (lf 1144039658738401380) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819341489) (lf 126457528238156) (lf 12819341489) (lf 12819341489)) (node (lf 123710025113761) (lf 6936696425724523053070) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 13624254603) (lf 3227993) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 1035947771666677850) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 1022431474018287628) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 7674701301061115166742) (lf 909421) (lf 909421))) (node (node (lf 10268876947) (lf 10604290102) (lf 10268876947) (lf 10268876947)) (node (lf 91882494582086001678942224) (lf 1035923578652377134) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192721) (lf 792721501991600160) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194289) (lf 7969786163542802956324) (lf 16175194289) (lf 16175194289))) (node (node (lf 12684845197) (lf 136348368306230) (lf 12684845197) (lf 12684845197)) (node (lf 31339772813337) (lf 9371981916323250487348) (lf 31339772813337) (lf 31339772813337)) (node (lf 1117015867454570648) (lf 1022424880303865918) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130745) (lf 8560289168072744091736) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 106501) (lf 3309861) (lf 106501) (lf 106501)) (node (lf 96218610196643) (lf 1144008873956327468) (lf 96218610196643) (lf 96218610196643)) (node (lf 1450145) (lf 126458467762266) (lf 1450145) (lf 1450145)) (node (lf 57731139018789) (lf 8191327224318187470862) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 9150368781461153497132) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698520779) (lf 1022431474152505358) (lf 14698520779) (lf 14698520779)) (node (lf 1958059) (lf 6494001599448057430048) (lf 1958059) (lf 1958059))) (node (node (lf 963857191810515078) (lf 11543085061) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8855234388183685070992) (lf 139649654702126) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178579089) (lf 1022413883442593828) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023669) (lf 7969822193439333613606) (lf 2023669) (lf 2023669))) (node (node (lf 122606218076311) (lf 13691297868) (lf 122606218076311) (lf 122606218076311)) (node (lf 34638710399003) (lf 15301640246) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126021967331868874) (lf 1022439175700070488) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 69826438225983))) (node (node (node (lf 1630343) (lf 3424565) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 112160789856310) (lf 7046832169) (lf 7046832169)) (node (lf 125907840311491) (lf 136355548954736) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 6936768486617095995412) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731789) (lf 3424627) (lf 2214731789) (lf 2214731789)) (node (lf 61026184060967) (lf 8043618180232095678508) (lf 61026184060967) (lf 61026184060967)) (node (lf 112713566560397) (lf 1022439171136667668) (lf 112713566560397) (lf 112713566560397)) (node (lf 892973) (lf 7010591498306157215776) (lf 892973) (lf 892973))) (node (node (lf 10805780629) (lf 963865986829303854) (lf 10805780629) (lf 10805780629)) (node (lf 33538930286613) (lf 1080962874132054068) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 1022425978204897318) (lf 52232775720983) (lf 52232775720983)) (node (lf 991349) (lf 7969885249331675054128) (lf 991349) (lf 991349))) (node (node (lf 158336117121048) (lf 15033491552) (lf 158336117121048) (lf 158336117121048)) (node (lf 33539064504365) (lf 1144040757645852726) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025195679) (lf 6493974566855176880140) (lf 123710025195679) (lf 123710025195679)) (lf 1974497))) (node (node (node (lf 1253521) (lf 3350935) (lf 1253521) (lf 1253521)) (node (lf 3020251147) (lf 981896879556739148) (lf 3020251147) (lf 3020251147)) (node (lf 15503777987) (lf 9372063008604333998182) (lf 15503777987) (lf 15503777987)) (node (lf 108807751488355205487591464) (lf 7969714098252183502870) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 96218744414351) (lf 8855446056262632734764) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966988943) (lf 1022407285701640218) (lf 14966988943) (lf 14966988943)) (node (lf 1974511) (lf 7674728328156437577760) (lf 1974511) (lf 1974511))) (node (node (lf 12550660251) (lf 1026919680147488820) (lf 12550660251) (lf 12550660251)) (node (lf 9002857885867424759972) (lf 131953475846196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 1022420481854636088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 8560145037491505184828) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013838499) (lf 1035945570965700694) (lf 12013838499) (lf 12013838499)) (node (lf 34638576148527) (lf 8265105217603160948794) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 7969786150348663422988) (lf 1843297) (lf 1843297)) (lf 3326217)))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 1144040758250029158) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819308705) (lf 8486466156383682871372) (lf 12819308705) (lf 12819308705)) (node (lf 15101272225) (lf 7969714093854136991758) (lf 15101272225) (lf 15101272225))) (node (node (lf 11476885643) (lf 3391835) (lf 11476885643) (lf 11476885643)) (node (lf 33538124849165) (lf 1144037461258649696) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270277) (lf 1022398488803180558) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 7969732114849716273178) (lf 909355) (lf 909355))) (node (node (lf 1237015) (lf 1294469) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 8264979110216524578862) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027432137) (lf 1022420480244023328) (lf 14027432137) (lf 14027432137)) (node (lf 16175145169) (lf 7010591500505180471332) (lf 16175145169) (lf 16175145169))) (node (node (lf 12684796045) (lf 139647037456438) (lf 12684796045) (lf 12684796045)) (node (lf 11511025036863824265240) (lf 12482723894) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 1022425980218163268) (lf 1794139) (lf 1794139)) (lf 16712016089))) (node (node (node (lf 1155205) (lf 3309863) (lf 1155205) (lf 1155205)) (node (lf 1035920284480454790) (lf 11678236718) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5570601027) (lf 125359358771296) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076771388835266596) (lf 6493974571253223391252) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10671497359) (lf 3211625) (lf 10671497359) (lf 10671497359)) (node (lf 130303739076749) (lf 98967589650476) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 1022399588717477908) (lf 1663115) (lf 1663115)) (node (lf 2056363) (lf 7969741125347505913888) (lf 2056363) (lf 2056363))) (node (node (lf 3825410071) (lf 1026915281966759980) (lf 3825410071) (lf 3825410071)) (node (lf 3959873587) (lf 9150566940944269787182) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 1022424878559035428) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 7969930279830390702118) (lf 2007219) (lf 2007219))) (node (node (lf 105014031999119) (lf 1008918475777507404) (lf 105014031999119) (lf 105014031999119)) (node (lf 11584834534455804051482) (lf 17046683702) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9224371956382669815962) (lf 5903597691702104670220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1720444884026638398))) (node (node (node (lf 598033) (lf 3211577) (lf 598033) (lf 598033)) (node (lf 12416524455) (lf 125354929586230) (lf 12416524455) (lf 12416524455)) (node (lf 1026930679425286276) (lf 8412724223781565628506) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076843046387410583718) (lf 7674674278363839266836) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436088337) (lf 3375481) (lf 5436088337) (lf 5436088337)) (node (lf 91276186993368266130636814) (lf 8043699245025388494892) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886822541) (lf 1022407285433204758) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 8560118000500578123808) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563942553) (lf 1144009971319816197) (lf 14563942553) (lf 14563942553)) (node (lf 93091568025198314593337364) (lf 7896044232040197341236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110882003) (lf 1044959919260631078) (lf 122610110882003) (lf 122610110882003)) (node (lf 958517) (lf 8191327243009885143088) (lf 958517) (lf 958517))) (node (node (lf 10805829777) (lf 15301927012) (lf 10805829777) (lf 10805829777)) (node (lf 1423171021246464044) (lf 112162668904506) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 15101321375) (lf 7231844329804901122060) (lf 15101321375) (lf 15101321375)) (lf 3227907))) (node (node (node (lf 1646745) (lf 3260741) (lf 1646745) (lf 1646745)) (node (lf 3959775267) (lf 15033679968) (lf 3959775267) (lf 3959775267)) (node (lf 1646665) (lf 1022399588180606988) (lf 1646665) (lf 1646665)) (node (lf 128108608659625) (lf 7969732112650693017622) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 7010555477762724118670) (lf 9150666019036560490540) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845511) (lf 1022418280818081818) (lf 16040845511) (lf 16040845511)) (node (lf 16040911023) (lf 7969885240535582031904) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627467) (lf 1144013269854748679) (lf 12550627467) (lf 12550627467)) (node (lf 9002857885867424645268) (lf 8265105214304626065460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 1022431476971077688) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 8191327249606954909756) (lf 16712130791) (lf 16712130791))) (node (node (lf 8338730055520019054755) (lf 1080983766396960858) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1432213954964701230) (lf 9371927876426256826426) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 53332690018385) (lf 7969840193544191967244) (lf 53332690018385) (lf 53332690018385)) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p29077 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40e2872c1ab034a024c05b50e38dda194a870c05100aa0c0a86fc6d3040e0a8a86ec0570ae9436e25f80c5014143662c88574a1af01ac0118222a1ab0eac1ba50d387f60fdc4cd50cd8c521bbc3bc90cca1a31d74867c27b20270fec80950cd845a194a80bc32f0595404e378872e9e3b05148094f0f8eba1b3c3d84e7d9e3a39f41c38f0e908323444204fa784f63e9a397c7b1202e1cba433c5d30f711fae3f58866a1970d3c3a950c984f60fdc1de50c58082010c86250c78082010c1a283e906f943161d590c387de0dd2860c84710d9235e472853b11ad3f567ea8734a17f081c69d50bd848e357a854d0a900c542ee03190a901551a16379865a8c8718bc3b186850c8522c646888b0900301244748801017542e63768650a16f20b428d47f191ba1fc4031482d9122075443b882ca11b146c846806285db1d74367862706f60de410083d50c7a1ec445788e511e508f6176823ca16b158c2b481cca167224c409c8e91025235647888d50e6926b64d683d912f51fce3f98062a12f075484b8816a15742ac08890b1912a202e475880a9847171461150af87b22b62856cacb07b22b6a855c48b0b0d42a684987eea14f20a40ed50a58b864282851c5c50b8626fa850c5c51825427e07b81228ff30554097417182e21fe242dc8e510b5427647288d791ae1cd244bc8dd112d426e4748800a133075444b909791ba20a284ac8b910d9424e47587f8a123014402b850892630f6c1ec8930a11f03bc04147f38fe60444463880ca01f018c8078898a11b1fc446e888e86630cc4041508b80a20c22419c8dd1065285e50a8a17010542260748082a10f05840415085866a0ccc04143c184ea0f6c1e050838f561c0425e87c70e8a16da838c7ab0b7616e435a9070a10341ac2de86c30a9a152c144907f850a00ca7e0c1771f8141f61a6834b207d41ee1fc88a8a0f303c4041487190f221c283bc31d0609407642e88b991a222e247cc3f920391cbe47c88670f761cbc1de50759f9623b2839c70f06160c02838c7450f8d41be1f2905ca0db1dcc37687b8a0d71ae43a685bca0d312f436150678e0a1b0a832c5230a11418e25984e09f3712840414f998f5a3e641e88f9b06960d34821481f91d2207a830c82b20bf403c0314f998f5a1b0414882931f314106414886191ba218244dc89b10cb229443248c58dd21ee2352c8c50d4923be3d6875106960d3482085be8fcb1f9447747eb8fd623b43d8505d8f5a0a3420083cea0b70d2c1a6903f0d854166064850aa0ab1b8c82a5057850e0fac82ac0b5058d227647d889c91531ddc3de47e78fce22a2808c06320220e92829c105026d165e37487770f71164e2c9807f0b2d41463d684110f8d15ee46487108aeb15ec3a28574a09f1bc43bb83fd0f75413625f84bb0065412e3b986ed0f7519563148654a09318c437e847b0f0e1982823c26104b61912822c6310c6a08f2460c6a511da23ec46048a18fce228244fc8f1113d410e2619041898200ca81fc4b9096a00ca81ec6650ca540ee45b88fea07318cc31a8032a06f15142f285bea06b23bc47888ca9e3f09641298f1ea0673e7446448458d9a409c387884511f62322818c6e31fed40be37487baa05b07ec121502b81920a3420683049093405c47c47e98fd2212245bc8e5116d40a613d82e0a04f09cc18782e0a04b23fc3dc5023865e0b0a810c3f10585407e05a82c8a03b0cfc1de501b84f6406619f83c4a02f23ec476484791a2211a80ac0fd0239404e1d180632023218c807c8c70fe50dfe021825b03e6088a1bac3750e7e0dfa087c14301f2043c0eb900d901605c6475882682df05c4005816ea017035c0e94101820604043a95009868a0f2a803c7470ea215ca802d0051d860964769500584aa095c76f5003890a123c77e5001808205640414fff8cae126c7f44ffb83e60882434c3db10d13bee7fd8efb09123c1a1e4c6df0db61a3a17ac2f507923ff60fc82949ff712442468ef689f713ec7fc847d09e211042704ff9892a125c2704ff78f5a0a1c3614ff58dfa3fce25986c29fd301547f44ff180aa097c0414fef84aa0e7a7f6c5b50d853fae25b86c29fd308fc018847c9fcf015c24d80829fcb06640ce837c9fc712943d0871f0d2520c647588309fbb01547ee4fe184b63f82000c00d00020824369820c9fc301540f9823e9fbf0bb47ed4fdd847e006c0414fdb80aa0974120488391d2220a297c52f01053f661d783b101053f5e25280829fab235c472886a9fa706247e8c4031f853ebe3d585d51f5d3f3e03b85949f9b1c142874fcb91f6219a7e4c33f0eee0f147e3cfad0f751a3634685be9f8b11d40194fc38f5a3f0614383e3079d3efe06483049f4b189c3b086d31f493ee63d581790bd23ee27dec62f0c853eee3d584b70b793ee625e85ba9f6f03240e54f9f8f563e7a7dac3ab06f1229e7ce88a69f67115c0194fb18f5615142f08faf897a16da7d4c7ab0a8a178425e85be9f471d7c36b83dd0f6121a67d487eb11da3e8c43487e511fa1ef43df87290d2e1ec27d1c3bf0e563e8a7d6c8fd1f5723c44344fa990ce23e41df872f0f793e9e19e83bc9f4b081c31f4fa387821a643d84fa18f5a0f941e54f9f897a15142df48c38d4a23f447888c29f3b23ec47c4f9b8b7a1d441e84f998b7a1a362a5854d00651a2e34580810d19) (q (ReplayFast.packedGroup 6 0x4676071919ca38b190422f51c381ee04428e0c0f7236146fe3a981f7044546f612d823aa377044c00580a4a3731e941d951b78a9e16528dac0f9022146ce33f8f9aa36323648d7c815235b202c08851ab8b4a208a8d4c38703e208ca8d3c44111d219ec22f4803810e200a8bfc11322fe048a401c0bb234a200a411c0fb02da048c40b8822a34b424c05347338e5a1ccc8d1c7bb23133eb41de4fc58a9246242b9812d1f8946861318222a2fb41348be519f84ca08827cdc0451f354236247860b01be42328cec091016d466e259911aa33331042e18c36a32f15142bb5195914a1e3a62fc5d10ba6317a8c9c0d301a23b328c8c08b0175463e06f80d51c25393e01c803d0076393a8c6c48f1b69462e6d58d5b0c9e36ea8c4c5490aed461e3b9904b2076234a474c49511d1461645288fea30707c41045181856a08828bfc80b102945f637e86c2a2f71bc43e0517990ae0d7a8bbc58118ad45d60828130a2e70cec1c65171840218f28b7c6fd0f0e11ec32c516d894e1a528b5c2070ec218f27d3c3d91f4d45a63cc8658a2530f8c89451678eda42728b2c2830609458e06b80aa95c71b54571514987d245228b0c84f10c20e9284fc767213d457e290915d8966448637e9120a2b71d9c7de51158ec644528acc091006544ce3819132a2af02d410e82caa2ab1dfc3304b498de22d228a9c401228945460a7812ea29f08743224ae38dae2b8a8a6d03b2199407680e838aa29718a43bc909ca2930d141e6514785260f3a8a2c28d1ff5450e05a86e305060c7416351418eae315a830d06103a544fe040807d0b393ed63b28fb4a27b1b0416343bf867e0efa89dc25f048144e638087c6a26f01dc29c5135868a0de2879c3eb21e544ce20487c6a263202c3f6512f843a1b843254f9983063e62896c4b7223544ae0c18fbaa2530a1c1e55127850e3fea892c2110585448e25b85b6a22b1dfc88a512188f614127fdc3e11ff5447e222845aa23b1004875511b8dc602d4273511985f6198288bc8b10c75445633d91138cb2197c35386ff2213411c884823aa223198c2bf878ca21f21243d8510d8dfe1962885c18307ca3e62884c1f30c89441e130823aa20b113443b8062813b027428451038f1a440644388dea1ff1b7c22c8fbca1fb0e4c1bb50fb8132032a87cc7e511c143de136868ea1eb1d64333878ea1e70a1c1e850f187d20f42877c305060e0a2c11f50ed90a61fba875c28d0795438e75f864f1e1542ee06e90b98fde214c18c509f843a0dda840c87b0899409e29084b30a09407e19283210105406e25e85b6a02f09ac3474fc9865a0cac04148fb8a8a16da478c5810f1923ae13d83c48a0f1ad428348e9888211f2472c0372175238e3d59080813b014404e4845861e2112346c7ab0d1913ee02b84fa91bb0fe47e448db8c52438a46cc04b213d234e31490b891a31b7480b423d80aa08f2467c6eb204d231e371901e91670fdc80d463b8c4e18ea328c6290ca1082e01d820a841b00ec106420980760822226c03d0899113e01e844e815300dc05440a5806e0292053c037014d02ae01b80aa824b012c09241238096048a093c04b024d04860258120822700e408940bd809202f205dc049017508c6026823084670134119422f809a08ba08ac0390229114601e8450846b013411a411180720442234c04f08d111ae027846a88cf013c233446d809e11b2329c6290ca522b647888ac8feb23ec3fa488791f622ca43fc8c710fd20f6463883c906b231c41a47fd918e1ff2428c8c710a1201e463880690fb231c44347df91ba1f7a43cc8dd10f920ee46e883a902f237440b484390f2210a352c8d10d4922be46888ce914b2394471485791ca215a440c8e5115d21de43b8880912321dc448488b90ee222a429c8a510a520fe452883e906f229441b47dd91d61f7243dc8eb10f5208647588208fb723a43ed487591d221d241cc8e910711cd646d87348fef236439a47f591a61cd2031c7f700c51fbe3fa80628fdb1fbc03147e38fda018a00ac7e300291f863f080148fbf1f7c00a47dd8fba0052841c2010c7d40f63738629207918f6313863c8c7f189c31f47f980a61fe2342c6310d09415e37190569f831eb47e050538bce420a816c0552059411e3179046a02b010480a502b8e0a40aa81bc05320a540263d590369ff71eb480442f584b63fea04fc09f05e93ffe1308ffe9fc709b47f1423b80aa08ea11fc055047d090e02a824288fb015c23e47c78f521f1a120c0550481088602182208b771eac2dd45b98f5616e21e9c7ad07a516fe3d585be8b6f1eac2db45bd8f5616f20ffc63503fd112631984488cc318c4330413180a604c2099c053026504de0298136826b014c09a40cb80a2032a05bc03f016d0476020811c825f014c09746458c5e1912324c62f0c91197e318865e8cbb18c432e465b8c62196a32cc6310cb1087e021821e844f010c11342238086088a112c04304491176022845c88b7011422d4461808a118222fc04508bd118e022846287971eb41e543cd8f5a0f321e7c7ad079d0f463d683d08c8f18bc323464b8c5e192a86bc04321ad190e36c8642a0d71eac835504580aa41123edc7db00290276065809b013a1b0a223c47d0c66111c3a950e98ea6042c87345498a8e152401950e78d76439a855c147007a42aa873c6b90142) (ReplayFast.packedGroup 6 0x47be8f78114a647134c05353218096418298fc04f087644121b7c26d0d210d9608e836506de1d4a8dac6fd0cb5025e0a191b4812b025404b86c2a63b128c0aa85670b29471625091c4a4af096c92b47f380721fca98dc43b0c9e11a2267c1b921f502a604384cf01514c6627784f90d85471e25191c6a62f120421d8467089a21ec44253158eae1ec2989d0a51866171c60842f38bd216da175c2eb05e61b0a8bac1b722e94c462ac8122a5b303e41ac81128557092c96c42a185421a6415550998c0e4262987c865073d1fbe02684870c9e1fbc986c83f04654c2e22f802f02394c26018802d08be01fc08e5307827a03ec84b8120a163051c08890b10b054c1608287f89f9f01ec7e75303897a16f2106c24703e20832980c13b23814bfe06e90a6a5fb075480681109faf03c47eb52fb807a122c82f52f9811602f297bccc50c9e334297ac55919e54bce31e88ad11694bc631b8c3ea5df026481c52e78d764b9a976c053020a40e40ba812ea5d7332c69c8d7706b63322974c0d1196d4b9e16492c7058d4b963858d26a5c733040a38d28a5c319ac62452df86ae051408952dd82764b6e07b8120a5b30e0c1cf4b8f8cce31425c6c62f0c622e2c5c7866b17194afe0859038a5774aec6d384891b6942f695f90bd1a914b5e1ad9182a5ab1c8434552d38296050c66a52d181c6024406552cf808600fc16452cda0be1e2c43183a4a597035c964c08901494b1e317863523414b160ad859ca54f03840698cb6972b4a9c5ca52c386b62dca665d2c319960d5466152c386ae0d6469d52c19aa20d5c66252bf84a6093469952bd807a00ec69f52bb892212346d052b981ae037c64b51bb901646ea95bd29918614ad635886b90a094ace1b58c68a56301340248caaa51f1c2c94752afa55e35cc1248d5ea55f095c1268d4a8ac712642b152ada55a36c43008db2a55b182c3018db6a1ef1c8c87b52ab99a2156465f50ab81f242aa900c6c724014aa6626866518a542ce09190b30b054a9e3328b98a54b199c5c952a3a13602f2950c0d7011249e6052817103a931ae8f4882498d318bc31a927898cf31a4633866f18d531a6333866b18d121567e58854a53f18dc691529d827a048a94dc04f009633aa94cc62f0c6230b43338c2aa52f1d0c3a6857909e215da944d295251234a294ac6090c0e36c2949c62f0c6a099c11152918c5e18cc22f45638c6218cc2b1847ca51f0b5418b528da1260292945c38719b94a263028d26a4e7010493952879a9233641ac8d84a50b127422f528380c621dc2285281893a03b426d8538a4ff18bc3188c4f18b2199462a527d9a7218dc6bd527b847e0c02876d0ed062949e61328222a4ef34746888359198149d66d68db70ab233c2939c0ff012640e2938c62f0c6249be03f807d0d1d49b60c0817d006549ae374876b0f75453e3b3914e97ef174c2e78bf697eb2fd42e88bfaa01f403c2c1489b8746226c2c252698d4e1abc182526786fe495c932c6e11f79498e0aa856924c312642cc525f8882117a92ec87f1131496e12f823ea4b303f40a78132a02b053c80a525783e6087a92ac34b05220f2a883c661220e1962929c64b04ce3ef2928c6df08ae192a927c6e3059148663ac9218a2d31dfc8b487529e533804794829b1e9523be3928438839f014c02881ce8d1b0624477868ca49b12dc2dd468d83121a341e948ef8ea223ba346c6c105220a4c346524b8eee1eea904d20911bd49261328226a48f1b3c33390fca48b443c3dc52438e0217cc828524188f645bc91e857d0cc21fe4130802d047523be2df84c311dd48fe2a28572a47b11ec3c3857290cf1dd443350a78fe2429a91dc66f0f1948e61aa863ca46f06241e64ff58c623fd291ac8a50f1948ce25b9008a463036418a80a521262132917c7bb0d3e0ef2916c78f114a2332915c6a50fed48a6133822688c71284231522786761fd2912c2750779488e331830b0e1d4806374876b0cde48043dd52218a42418a87ec90111fe22c4452863d0f1e080487e521f8e8e0dda906d20d1201487610e86e10585486e45688caa32b465447f52178cde18f490b878ea43319bc31d5217915a238288bd11711cd485638686050f1945c64589170a4270d2408c8378a4231b7c27084e91f7a03b434486870105483e16582c704220a24019520d915e1c3a905c7450f4d48267ce87b8a40f1d7c1ec87b0a40b40cc3dc50838896420a901c5451f75453e370914ea40340cc38651ff95d247f62e18ae6a3f703440e951f99fea11f2084c133020f04240838752a3ef47a43f151f58d1e455434a44eb89d61ab4271482d81be20b428c51f386960a441e851f182260e7c8f7c865101d475e240843b0222475c22642318c9e08c28f6c6e10c8947ae06f888f0a313fce22f845b0dbe3fca8f4c8130241479e06b8037009603dc3f951e58d5e1b042735099a132160a8f1c36b023947563d284a70d22192c3d291d50db21a428f0c7670c950f2624d865707923fca40ec88b10391436086835906f62dca283c5070a19214e37d87c6862f1fbc4298316a3bf03c429c51dd8242004411751db8d4e1ad427351d995e2160457251d790ee20428eac7a50d2520060458800a3a7121c3f851d18d5a1b0416151cf874e10e28e6c4d509ba1b0a8e5c14701ee156409251c98966139a8e3c61b0a71))) (q (q (ReplayFast.packedGroup 6 0x44063b686e70cd6194c880878ea7d71b3415353e989d6139c022903ea7cf177c7db4fb3842a3eca929c64b24a6087a9f2c76b0eea30c282cc70520b14f8e146840d07a545c633787590d8e4834935830b120245c4161485d84f60cfc116838b05c2211c42e521f8e6e487a892c28522494f861fc8a58a7bf22c4457863d05321c3a9eec15302614f6e331870ea7b302fc28353d781fa04c29eac76b0eee2ef2821c6cf0eba18f21a4c7510692410c2df53d38bae4f469e7926d0b7216ec2a684c300654f3e2a584c10b6d4f3625b93cb816a4f2637184e8a78f08440ff53c58c62279c81c53c38e9a1b0a9e0c34521e514d629980b523ca13ac84188c68a5f14d429753bf8d8e19bc45888af2432133438653bd8982130c9368033277704640d24863a7761d442db431386ea474416081930b790c46906926b06220c4c4808863108e013402482e6a77716ec2db873d0a960ddc108926ca7733eac1e24863a4d62404458921911fe2294906866f0ed64edc3c6814d25f6218c7f753b78cde4ed68ca926aa76709b434a520d8dd21b1c935866f24194076116901d2763199c866538f8d9e0f643af833d1e1e443c476869f271d4ebe14186dd0d854eb6290919aa7571d843379392a3431b8c92791a1058d4ea637586f118b14e9e36886c7183148b6916870ea74b175c0bc85bea5e71b1c33292f3273d4e8e1fe9393230a49aa86fc3dd04e60c3c7d190df1087210c47b510fa21e1eea9d0d20720ea3e9a9cfc6652199489619e83d724494e7618e832f16654b8633792e0a7270e643b8878e9137053444d52118ec648421e4c261079145f6318917c9f8b17bc7e253678d924e4a92ec48b24b942660a59098a6c312549b04585828e161298fc481263d0e8609f83a08fdf09343f7436582b20d928b4c63122d147c60a291f0a11b052c846444780ae111a7e3c7771f8d455e1f991569007033c401509781f6425a97ec76b26cd2fde2fe92fc97eb2fdc5fa51e7827a479a8fdc14923f5475613691d48e671a6c39948458dd62112087c039021d4e5e19f9396a4971ba49255379828a4de20a8c05302a14b660a292d8a637123498d531182824c42054c0d501514b5e12392d6a54304f4950532b82860442118c24d0461469e25091a6a1eb1db487a531d829e4caa973c60f263946e613691b885e712f41795183848e460a90cc6c724314a8e35492e6a3c705648f1518184c646028c9c0d52325463e070918e95c71b24571514387e2450a46dc77311b5236609d88d891a71dcc469423d84ba08f2425c0d306324a8c425525f892a497a9cdc49f2521214e3c18852a25f1d9c89742f580860bd29ccc70501920c227e3c3f91f8e23e29cbc27507f20ef2461c6291186412a9b8c34926e141f681f907d02f60f429c9d10f249541fe05a862f096e238c27486c302fa060422b907e83bf059447141dd83be0774041538f9f960ef28abc767043a231c9288289050a00cc1a4811906f9416e9c786c918864e443648c43065e1b5460986cf187e416c362939317d2455c9cb93990d2e1ddc5da539987ea0fec59786f905060c029cbc33f1769455e1ea83d922ae2dc29c9c6c918860cbc36a90571825416e3648c4320b64e463e68c46a0b7416c5da46978d2e1a648d1505b8d92310c82d93930fa6311282dc6c513ae274c1fe83f9165e2fa49c887ad051a1d3c36486d51886304c37c905aa72b05dc82e5393976a1ddc34b87bb04522ed448088ff1172216c9c98b7106760e641c5539384521a5c36486cf0dae310c61f8ae9229e198c33c865318814e461fa83f917d244a49c7c6d715d14e36253859ca7174334620508784d2421a9c4c263043d4dbe302936ea6ab116c9aa845ea70f128c2cc5385809605043f8515b843e456c1105383849a18dc0f8820aa7031d8c322537f8bde15d29bec7050a1121e607c81470221002601e88790fe20024226537b8d6e1b04287417182e2402a9bcc3590229200e2698802a6ef1a9c35b82c2a6eb21444154fd784d63f5a9b9c0f104d61c8c19b5371868e00ca8dec1f32379423e37b84b30db61b0a0a8c151211d4dbe24484cd24bb49742264ff7a1e63fdc9b6c17f02f640e2183d09b102602ec005812085ff0c1c35b82fea6d71bac17143bf91fa3eac1df44e389c6139c36f925e914f2314453860ca6d31b2490353678eae49129b2c27b11b923ee2f288faa35f03dc8d751c38276470a9b1c45b267e110c282536188823fca9afc63718554d7633383a487430e8496d8120a6b746d423e5357810e4d5a9acc57d0f0216729abc0cf014d4d5636f864485630ac4361535383aa20064008824a6a3008400c815b0946020a9a7c49901054c8609e9320a69b1ffc9a5c8910a310b2e26280a685830b0435782caa69304949a3c81d08d546b640c887d08cd16162c291ad1129497692e8582a37305848dc534589c24c4a9a1c4a108bd4d0624d847c98d731ac0e9533f8882125422d533d893e165299dc089014d4bf60a192fca6731e142f69138a12f04f484b8122a66f09b40415335827e096409083a325b7219440d51af827646bc96d5333819e200a998c087265f033c05d52fd81ee4bf2996c43b0aba119a995c0fd037e04c2994c2671fcd474e02791d2a64f07dc1a7436d802e007c041436386da0d8c3a95325890614628ddd0932375) (ReplayFast.packedGroup 6 0x48ea450c81b024521be0648407063a1c148b247c190e2241443788a10a7a174c3e0869d8d3a16c2a94c6c1060544c68988112aa4f0f54a92c7710eae1a5aa90c0c90605544623d857caa1f09d4a904697867e0fe434b87b12a1e5442a91c07102364fe227ec4fd0d8554863748fc6856f01e403b83b2855b0ab415b86c2a8230634a088082aa3f1444a8b551d81fe4fca340c12b02360ea40b144738d021e1c37984730cb1546e0b2915ea77b10cc1615365909e0c528afc6f126c9438635686c1259e1ad418e91d121c208449de47f58bb2457a316c62d06821fd2a8cc0af02ea069aa33c78d0e1a15fca335517815e12e427355138dbe40fca898032aa2b19ac469551388ae13828b9c39922e54fde36c876727ed544634b910eaa1f23b434f8fcb11f10a96139830f054953f601094fcaa1b20940eb550b823a01f4111550982ca069aa83c165116554163c487d8a98f531c83f54798dd24d9aa10c6fb0f06508209bc137206e51e2a81c66f27bd540642b835ca9ff2b647d18b60a0ef1c0c83b54fd80d20472a7dc077066d53e6197905688a714c422984e0a9ef11d422454f580a601440e25179a2f223caa79c3fd293953c618e94e2a2273ef499f91128cfb19fc33e8082a9bf0fe419f85b70b7a172c0b294df0f7953be13a8fc6a9db19ac3b888b7114a515c1c1878e83b30fbc1bc41d783ae016c0ec54eb82564e3284ac66b1166425486654e987ba443aa6ec5450bc23ea40bc94dca9cf3f8418054e58df23faaa71c28324395386a459312a9bf3eb41e254dd8f0e11ec91e94dba60a15f2a6cc22d28ad535e3b588c4a9ab1ba443354d3a02a0722915c3fb24d5215619e8275040e0f0c42a8360a3470fec378827b23454096187870e8b4748ac84e85a320490c16064870520b21b0418254d18bde0722455cfcb1155533e37c87ab0db6524a7dbc5e91f6d533636c8fbca997115c2245111a2de444491e54c9a0fe0cbca63c6b720a94fb61f293eca98b1bb432a501387b609d436b9012a987174c5465083a1062342a60d015034152fe2f38852a97b1b1c35254bb84ba0cdaa5cc73b0c5e0bd41bb54b7830643caa5ac28320d152ce1bf8302a96305e47cf54af8f0a1d4aa56c4bd0bd216ea7cfc5e51f3d4fdea4093f6a9570d9c3a954a983fe00caa53c5450bc616faa52c6c10b79528e2f39138a7af053c9eb54a18de2443aa4fc6f70a461c9aa4ec6f10f750a3e835828f0b791cd606481cc8e671ccc39a909d10e223fc91747338d421cca9d7c6f9275d526e24f859ca93302d40d344df8bd610440c484dea92f19e439354958f0a17c4828431f87e60c7aa17c5eb285d524e25b8fbb20d60a3e2a5854d051e1b0aa48c6db0a464722207c34507d2103aa47c523291b12cc272431f863e0a0c82a548b8a46466aa44c3f3068a0a1c7fb88c7042241f27aec6091eb9521e20994858be644e2875d42b09d1103e20790eaa44f1dc4913547b8f0a1c0ca3d54838be6214aa3dc5f128f5520602280430c954fde9fb8644a8ff1044a39547d83a20682a3dc4130f8d51e62a68fbaa8ef12dc2735475839640548ce81a0a2cf18a48b3547382ee45221a4c34928e31ae43a94349868e0d22a37c179288d50162ef9404a8db1bf432c546ba6e21d4aa34c4bd0b75519e2888622a8cb1e048cb5463807e01040d154618922429a905c73d241543c61a290f0a80b1484a0253e7881a4f9aa2fc04d00920b92a2ec73f0e8e1e9a41ec05500ae1982117c22f107a2062a05c6e72815516e11688cea8b323a428254578dce19ac3b68652a8ab0a2c0ff545387d23e62a28c6e10c8d513e09e882ca01b40340ea544d8cd61db43c7544b8dbe191aa24c165288f12f42ea85baa19700bc01890ca851f0a3c1458032a88b130c2609371006608441bb544388964882a20c6d311622104a2082a70896028c27554418da618eaa1fc3f3287b02d48f290548baf05e42eb85b8a87715143a952538062115c92953c38e0a12f42ea93d105164f0a834c70520d150e622f84eaa86f037c84b543581be4c1aa19c07f00fa1a5290dd21924361c32a17c1792499498e9318506906f02d40f4942e8fc320dc3f053c7868e4f1aa18c6fb0f06196aa07c0ff023907a61f981e90236503aa17c6e30d6e476c92792cf042e14baa16c5dd22714f1e14293c6a8571ab436082c8a80718bc370912f2806507aa14c28b047207fa271c50509d612542715427808600fc1605425831603fc0d55423816602bc065540d8cc65032a10c2290cb5507626487108c8b4784a0e8644a83f44bc8a7941d8942116aa0dc52123915066017818aa82f0b040c983749fd71b6c7f5541581d602daa09c2110591504610b8374a81f02d40d5540d8cb608a44675101845a4402a05c66b0e1d3ece3b38fb289bf0f4c35b86c10f8e1d142df44d789ae137c36152178d8e485aa04c6c70cde4864a03d21b0e1d50162599058a807110c36154018d4e1ad427053ff893e117a9fec6eb0e1d4fee3bf865aa7f306ac07590e49f671b7c7de8fb30c894fde10a8032a6974d2c03153f58ec619ec88a86450c92125422086df08b54fce0ad811ca7e31ad42df48c98a2213aa443c8871191027635b86bb0d8202729e1d3c30b6d4fbe3358c6e8dff1bfc11c81ff2452196a803c05300a207323fcd0070ff215f29f6c1770799)) (q (ReplayFast.packedGroup 6 0x303a1cdc33f0ee2077c1c895270eae09fc22185a30c4e41ec47f909d273a30644db89bb164a14ec36e839a8b4717dc9894443888612dc89693cd093a117c22294df04e209ec9ce905488871b8c05a91430d9e170c313844329e62404458952d095613a48418c388887170ca458b3c8723077c2e383b90ee20e421dcc5c303bd0e6e1418c12871b522c5c2427faa4a0f643ab81df2a4e0fe43b886e924d61b2448088ff0b86171c45788a504fe485433186e9071a453c1c8c67f182a30d413d84b7225a4f34a6f849d0a96117a1c6c96d16de2d9c5b9896f0f5644b4371851120fe1c4435b830b20a90a063d5906884ff49ac47f88a52402181448241df87f2077c93588fd0fca4da4140827f2a662ba2140c3f903be0cfc3b8926b11fe216c1c8827f05020e6c3648901115e1ba4a93838d02ca30cc4eb89d316e230fc37092230d6e1b04471438d87f2077c19f877124d623fc42d839104fe0a041cd86c911fa3eac48088af0dd2549c1e2827116e2488c61f4281867e1dc41fc87570b8a077c364947904fe1ba4a938281077216a42d18627071a01044eb8b71214a455c61f438d82ca54bc88f4281867e0fe43ab85c503be1b2413f926b11fa3eac48088af0dd2549c8af83c504e20a0491188a285032c1c8a18b6884ff0cfc3b883f903be49ac47f885b114a110c13f816705020e643ad9393071a1e4433888950a7a0f643994281850209fc0b2844303da0fe40ef86e92a4e1d5ca3c95330d9217141dc85ab1186069c0d294630b9224f455f8add15da046408d80af016619f47d94895828242ca140c44304fe05940f6833f07f2077c93588ff11fa1f94a9387570d92481c2e285a9034e06948a580b5016217245b389bb182e453c897811b236509fe13f833f07f2077c93588fd1f560f1434c827122be110c3f28901115e1ba4a9392070b8a17249118b6722862c0a13fc33f07f2077c93588fd1f560f1413a827f05021a8434c844311fe1dc43ab85c5213a150c2a0853d0ee249ac47f885b072224dc56e8ae50fba2254598866b0fea2bb2598d26b11fe229448088af0dd21dc4386878d276a123c1ce85828fc300ec3f0820c8723013402583908b93110c0f683f903be49ac47f95270ee20cfc2e487570b8a228c0b285a9034e427405a86271829228e1fc926b11fa3eac47f88a5120222c43b8833f22be0f14350909d0a8214f433f93b724024864482839d26dd19fe60a91431661172622181df2a662bac49d8937271d110ea9381ed07f2077c93588fd0fca1dc43ab94790d92481c2e488a321c205941dc81a7034a02d4058867f18222d9c897941f08861114a6f467f8eae0fe4a3c83b90d9249ac48088af0dd21dc497d914f225e507c08d8663004a110c2228f9b0e1a537c33f84c7118630da97dc3f902ca1b2493588fd0fca481ca238b6ea1c30fe493588fd1f56240445786e92a4e0cfc8af83c504e24384911d14f24464872870c6e1259e2dbc4b78b030f564f0a451c5c903be0fe4a9381ed24d6240437488a302ca069c05a90e1277e26e41cd50e182ca511c61a48a38b921d5c0ef83f90d9249ac47e87e5240e549c7d588ff12021ba43b8833f22be0f1413886a1213a228c9df839b22e21b8c4dc48a38a7607b45b98c35166243849d245c98eae077ca998ae72892505a1cdc75724d623fc452890111621ba43b8920d276e480490c8905277e03841ce839b25f6228c2e4541795ce0fe493588fd1f5623fc3b8833f078a1a8484e853b0bae28a29d2c5d50b6d4e3e1fc926b11fe229448088b10ee20cfc3138759241a4edc9009219120a4274070839d0736122c29e900ea23f05940d480b514f10c7e19f94f322be240418f88fe98270b1c05686d18f5612f483485bd02fa40e22d7c1e102f2069218fd09d0b5e54b20efc1df063e304c4f489eb2a4a54cc2e283d915de1b4460c4c13863e077ca9987d713ae274c57495250b8a0f64609915716e10c7e0ef952707f21dc418f8c4318665494a9986d907b22ba45b8832f296a453ca7189010cc619e459788b927150c7e18f87d713d227ac60c95252a660f6457786d1a2ae2dda18fd5270ee21e2426287d718724504a92953307b22bbc5bb953b229e0874897941f11fe198c250911f098222943c785bd29be0e4c13d939d282d077ea9383f90ee20cfca9981df0da2310c82d8ae9187e1d5c9c785c5065e189c5b88c1320aa0c7c1388b2f0de253cc8af890111fe54d435246d18b8a1f5c57793ad1831077ea9995270da24e946218c3313ae274c5748c13065e1b748a184b720aa2cbc35b81df22bd4e96a9381ed0fae2bbc60c91432932546c59946d1aa4e54cc1fc8771067e54dc31387590da24e946218c3315d21eac19786dd296a240447f88b1213a14eca9c8b2f05060b0c100863d0cce31043189068a96b1eac82594f318822cbc31894b4a74b1b443ac86272a4e0fe43b8833f03da1f5c61c8aef271e2ddca9d890111fe427429d9539166643849d28a84aa7753cc599886f150954e613d952d0956537aa9bcc4b0fae30faa9ac5af213954ce1ed9524aa6321bc597552f83c2069235ac6b509d154b6378827b0d4948f62f7923caa571d6c9c947318e6216bc91dc2750d9a1a9221fc3f924d6240445888ff0ee20cfc3138759241a4edc9009219213a03841ce839b0a2a10fc88249058eb2) (ReplayFast.packedGroup 6 0x9e65e1873f296e4f0c18f876b1786449c1fa87bd11fa1f94787889f120222c447f93c102ca0a1c1f086cf076a29943aa82790dc645c4a7c8535188509e63788297063e4f0c367876b0c4e0d443aa931304f230449df87d7187109e62e283df10e62eac4da89b904f21a942d384af096242741a0834284f31a8c13c827d0b6215042a187de978728a45e18bc794ca1f5c53f4bc3a2a60c7c9e186cf0ed61d5459f87b925fa2404a818a84967f1ba43788b328a6b0fa414388c70a6a010c4f58836920b1daca6b918512092a668b78bec887b54b41cf843d2102217a532ca6514e3247c4908a690b86514c53e4a65863e28d60ef8a58863f0c7c9da93c3292e3c3c4768f9d146a2f0c59f876514e2451453283f5115128d65e18765178d0c7e5e1831f167e4f0ca4793b5292e3c3c4768fcb0eca1cec39c923d0b9e2a6425e93af146a4e5c532523d97864f0c9da94971e1e23b47ce923c9787523c2e187650e7a0bcc61d4b3fa92e1cfc9ba8b3f178641a4a064bc3a786523c9da8f0f11da3e743b2873d20f62f0aa06c76517e14dd63b28a86978f4dd45384b3fa786523c9da94971e1e23b47ce86cf0eca1d5439e85cf167e433c1798bc717f92cfe1798b3ea47b41eca064bc38bee2c6437883fb0f7e412c2e585d117aa48f45e14b31880e2cc2a4bd49707aa1d945f883db15e21d944f689ef291e171c60d85c306c630eaa4bc7650e7e525a9bad3b5291e1d942e585cf26ea2a62424c8490f7d1a5e1ed8696a92f41a45434b2196320fe4590548f8eca31143eb831e978f0fa49ca8bc7209e2cfaa44c52309661b6c270546382f23eeaa23c73d0e6e176c2be53d58bbe141a7eac33f1faa23e27ccc31d05810c7e18f93b50eca315c61d86e9288e518c9ea876517e24f0c36789ed13de1d5488783d51f31518ea2393b50eca315c9e186cf063e30ec31387550e7a2ef49ea924b28f224041ed953915e22cd48a18c1b0b8e3ebc6225447a76a1d945de83fd07f2511c59a523787c248daa06c76514c90c7e9da8765063e4e7e3d987d8863f4ed49e187650eaa1cdc18f86cf18ae27bc4f68bf1288e2ef437483e1166a0ff482793671202171442388b918364e7c41b8c5315e21bf4a0693de863f2a1c3678627177a4f5418f85c5166a501460d523b8c4e0f6c91d88f51e1d512637487bea6d709cc187936aa88f454c5f853b58eca511c54343738e7a2b7a1b1c0b50e7a1cec39c8737279a3eec8968373093a0d8c1d493b4a88f1cdc9d2876518b5507e0f081a0a82f1cf417954118e7a175a899c5ed22654f0e3b293c30ece31329f6c7770d2d4f0e3b38bb70e7e4f0c62781df17d641a454053c38ece1cdc54093a5881652121b9c3ef016a44b49e6849d274a06ac1b9811b276b3f2416053a587de079c0f594109fd71be47f551118eaa1cf488848378dc620da91ed16f247a53ac340539d8816214a920c6fd248120de41b9488a727013c0269082a46f100c91b434386861f7a9c7c3e107994dd639f873d07d2060c1e886c10b7d4dbe1938726a66f1cf47d752fba4be14228cac76b232a535a954d0330f752e3e6258b8f18ad494e97092a8a48f0fbc0f68438a447126423e521d8f021e9a8fec099031547de2529336a3bb0a2c1404ff58dfa1cdc39c865b1fea0ba612e81f905d208ea5d0d16f174146ce3be87c69077205c41d91dca2ff04d40978781020d45ae24f804500a2039c8435117a1ea199c88b5131828e03e4898511f8a461382884d50111e5419e1469066a15342a496550fd81ee1fca870c4ad0d49114e25a8452a1931d3ca5c50b38dbe494a7f5c7ab1fd50e3636c838ca14b0fb4a7850838ee65312834c40327d9406e36d948e9f6f1b4c8b54c719fce020c0288506982701348fb450d872614325b4c75d248d2cf63ac90fc95cb0e9c5724b3183c210e2593c66718e12c2e1fb8a469607148c2824ae584ce0dd256fc5e72035252620494a2927b509c3d594c6927703247e649378dce1c3246bc3f71619230e05a82c09147102499c47af88164ce2399c33f21911a860bc81c68d3703dc8bf468584f60ef2340c7872a2119fe37b85088cfb101c2e4c0c9038916a60f08179080e3eda2d1c6e90e19110e06b9060887f13d436143b9896613a21c6c6f3292d09fe0f0868083bf077ca99827f071a171c56e43918b86171c56f438d84fe54941ec95330eae077c1fc8771071a1ebc1dc8abf0ece10fc1c8893d0dbe520425b86a10c521a6c46e94df15da05943a28679299e4424342443f8bee1ecca8243b98eae54cc262952507f21dc43d7893b15d624dc313843f15de0e461c8907b2096174457694dd15c90e4649c893d096e1eac19f890111fe427429d8fbb29be54e40c0817d04e22ac481c94e4871b077ca9991fd04ff077c2e3839104fe549c3b8838d0772110c89794f1283e111426094df04e209ec90e832f164d110e1dc952507b22d9a1dcc38d072209fca9283d903be17dca9387b30ee21e2405a83b9043a23443ec43b9896e02d41dc827b22be537c0b2854d035252640ab811c87734f3402291430f561b84585894929910e361c8827f2a4a0f64a9383b918221b8405a838d0ece0874a4088d113fe455a1cdd37503a50e460ef85c707221b3c313827f0eae077ca938771067e110c2d185a920f60e6c48088ff11ae54e22d4c5d11f62)))) (q (q (q (ReplayFast.packedGroup 6 0xa3618f840f27860d0c1b9828d17d22cbc989866f0d9e12cc2a088cd119622043f292191e1e112c1ed93cb15d11506375870f0e1a0c2c1878511287e2ba2146c343081e0dcc40d840f06e64c4c14693c3063e0dcc2a0428d86e6103c9e1828d1e1e0f6c8ff428d8eaa4f0c18f840f06e619bc004873711ea23cc45285a70a860a3438087c7081628fa2a1c8af0cde1b3c375870f061e47fa2a0c6e3016a19bc36785c3165a12cc37584e709d21444225921a8a671b8c875437386e600221e0c3db078241d4787440f8f9e00221a1c34300121f3c2a0836307d20024207947f0e7e1cdc2028ffb271e449c92a86af0d6e1b04149817b0f8e14cc2e18b2e8a672a1451486eb063e4f0c39e830f2626170ca0489d713a6112c29980328a830d8c1f48009081e0c7c9e1873f0e7a1cdc61c89cf139a2cb437584051ff64e3c89392550d5e1adc360829302f62b9c01987c7061e4c4ca04844b0a67138421ec4f108910d8e3e68008851b17b459540098012150460e828d07e627d44f88363187a14cc004828d0a824eb460e428d80122bcc00493c3087a0c7c3aa854318b20a345f983db1e1e23cc4528695166e2efc1f783270ec91a569e18009051a2fcc1ed8f0f11da3f2c3998bbe851b00242a18c590a82307439f873d225630f483485c3051a311a2a1c0090a8609d41398bf322a62cda2a1c75527860c7c004843d0d2a1c1c2a18541183a1cf437983db17e644ac8a98c3d166e4ea42e194092886311a379c6cf1e1e23d44588841115e18ec9f587130896028c288948c8d2b0c2c1878b3707de454c5f983db1e1e23cc45287de8a8700242a08c1d27861b3c21e831f0eaa1b6c62c854317e60f6c78788f511e622bc4528695166e1bcc18583ef0fbf2efc3b2c7710f1e2a241c98b308de700242a08c1d0db631649e1854317e60f6c78788f5115e09d4367843d0eaa1c4c28894408d2b4ea4812454380120c7c2a08c1d0db6316435793c30d9e10f439e912b07d243c47fd8c3d02f605fc1fa9153166e4ea418788450b8650243878229188e112c46685211102229427590430d2a064c10085428d2b00242a08c1d0db61abc35389f513e21d9c3b2873f0e6e196c330847108ee1a5413394a88baf2fcc2dcc3db15e5169e3b788f08a8731541ba839321e9150600485410b8e311a2a0c0090e7a3ebc2e28c3c895f1bcc88344ad83ea0a5221ec4ad095e171421e44af801230f4004873d05e62a22256c4af095a002461e80090a67170c62344af8fae002418f93c30cde3162256d3c3063e199c0048c550e6e198ca36831f278619bc004873d095a3eec0bc8aa8895b1d9c92f84bd0db6447a255d0f9262910f60048c1d0e6e4e9453a43df8be64e721a1c73d08790c4637e847b0d0206cc287400980120c7c39f83110b9e0d0c53e8bb303be41a45f3434386220d0ca0b8a7086870c7c0ef941714b10c4600483110eaa0d449e1831f068612ac25784ad04f21dac53f8a59209e240447f88b9114a4ec41ef8a82895f0ed41fd84af0fae0d02256c3110012172c39f84ad17662ed44c48987173e174c20183e117624e3c7fd9255030a061c0198475288e06cc9bd44ad89560c4418f93c30012172c3b5873f209e240447f88b9114a4ec48348be70a82174c8888be489570c7c1a1873f1622077c2a18a3e86230d0c18f873f062212ac588923703be2c72255c31f0012172c3b593c30e7e1cf437884ab209e1eec1fd87de89571b3c31389010b7216dc0c484ab096e54b4299431194fe0c7c39e8a5903be0c421a1c31f0686454c1a0434386860c7c9e185a703be2ecc52c87d710de50145dd8acf17561ba4256923a8b4f0d0c8a98be714d250142e28bde86870c7c8a9933706830d0c5f44311887a175c534427994fa174c53d4009801221cc18f93c30d9e09e43aa873f07de41a43eb8bef29ae1ba4337834112024bf49ef8ad4801321cc18f93c30d9e002418887d703be2c445dd91430dd2169c97e4311863e077c43993c30d9e00241a887550de2433c1fd827b07b60c443eb93ad15dd21ce18f887303be09e439f941720d2206a439c2790e7a0bcc5d985c31769206e5f385c317d11f7e91b8b9e8d470aa406c82a28b634c3c40d453397be171c2eb8be8801300243eb85328b4f077c1ed8ace8a8741a458e454197da077c5dc453597de077c5dd4009801214ce13c873d05e64c4a004c27903ca14cc29a831f278619bc37486c729ae2404457870f06161d548ca839304f21dac1a8873f248a0f54a8193bf087241a45ef83f5001114d660c85c5187114cea0882788963052c06f90b6851b14cc36d87670e761ce4847941b09664884146942324be19fa21ec183294a43c21efc5d9222109f60a481db20820e7a13cc27d14521d549e1831f0ed609e45e381df06a24f843de890107be12ba004c76b0f7a240445886cf03be189c482920d276e48049df9219029a0954070848f001210f49b244af967e077c5888bbb04f60c421efc31f27862eec37493bf22862eaa1a1c1df17690d0636794d70dd219bc48088b1115e4864821870d0e1e112c26682010a220c2c5ef91d10dc6138213ec27d04f309e4534427d863e4f0c3b583db1e1e23b47ce93e10f7909e618f93c314ca1dac8a983e11786449c14383f50f7a240413c8b2f04fa1f5c599427d8dd245c49df86e31649) (ReplayFast.packedGroup 6 0x1aa439d8d5105860ddc8564b27a19e1f4c93f4b1b8c5e18c4987842108522c6c5ed8c751fee0fdc6c38d53164e0ec41d4815918d22e74666835b1a793fde58d86b108661aec9878421060218bc318934f16962d1c63bc7d30cce2d4263acb1b0e9e10a435d8421079618bc3188c0717da199c3328c0d0fa6302a593cbdb0e9e10a435d842107961ac4219930f060218c463b93631b0e31dc5ed822d0c621ac421986bb261e1084180874f08520f2c9ac8b1b1fee2c9c63a83ab07b231827fbc4210c621ac421986bb261e0c043a78429079631dc5ed822d26b24a7c7fb86a90e4e0f6c1ec8afd172e408c294912697b72c6c317863117a62f5c333866517ba1f4c5ed536387ee4d6263bcb1b0d6210cc35d930f08420c043178631269e2d2c5a387d30cce31da9accbed045a2c8a58dc74f08521aec21083cb0d6210cc98783011fee357c6ca8d731b3a0b4c5918b1b12c20edc1c48d0f19e6054c976534f8c5e18c45a58b4f0cca2d1a63bcc7717ba08b45a852f7a5ee336299bd34f1b5131ce99b8d24964f31cc317863118ae2c9c63a518da31a124c2488db0a31b46346dd534f9b6a193c6ac53379a26193c697532b891a124c6d153299a7e08346aa530f8c6218d492d52ef9b3e18dc6a050cf8c5e18c48678c4ea5cb48ec9f1529f933e287c1168964a47b42dc697523b830a061c81c4ff78f423fda860c6bb0e9e430246bc8d716c948de5ac83d91751424635886b9212148be62a822d177d43de3178631094a43da7fbc63104da18bc345869118223fdc03680750fae440a455cfb71156489290dc26d182141d6317863520e9486664984d11b41483668c82991a3d42b690690aca0471aec3549022a41b0f741ed8b649fef18bc318826d2419260635886b90e9e1aa45b289811fee2b2a906c4a10d2148064b0896526d946266418d19053634428c2c947128a4db2255c4ab0f1d45c66888d1d06aa347a8a8c4a7103544ce35486bb058644cc6b95145a5d60f740cc8d3b1ac20a6c64751419a7a35e41ac8ccca2671cec3a783771b0a35246ca835505322b2a895c7430e761c7c3d3512780861aec35482c7042e03b404143318c5e18d402182630662088288fc6310c6615a423e51119a6618dc6aa51038d721aa42709081262543d62e38c1ca1e318c455250bf87ba42fa875cfa3240e2b6a867cc550cce316a860d36d07a142de94f8d10a1131d3c1b986bb0c5e1aa431a873b07de0ddc909834b207202b41634c618c5e18c484441d98e9e1cec0ec4c23807609448534c219842170c6114c2198c2171c61048678d721aa443350818c6a18cc84050a98dd61b9c5a55089972219945cb508381ba09f21aec33d07b20d72639c63118e54206936906a98e731cc337866518ed31ce317863127de31ca159c62f0c6a0acc83ac2630441419669792e51a31410635c862f0d5218cc81dc49d204b139c2304faf9a46324c68280d7028642a278ec00b265531e61638c65a42602b481c4c25820a4bba329c76d0eb2199c88186529823129440d4b9d973a2e443338b969813128c8444be5a0da40ec8414bd982ee07125e3c6e10cf64e025e1c4a126c52ec6290850692372ec44d4891b00ae014430d8506976317dc48d806900ae014c03685c3134e2ec42a29358976317dc5814b9980da16524dac7850a8a26d2461c4bd11852d3638084b30a1d246e48d89a9169a170c4d34b4d923601a403685e10b292c0e03680690b292bfe37b805700a212cc8324aa78cca2fb237dc6fb0f0620f248dc5df123524ee82c889f127529960219328936b014c02b857c8ff31d1c3fc44df831252b218fc18909be1d1c3a8831e91f303f48a848f180ae4d3a34fc4b309b6110428442b7856e10e231fc8fd1f5623fc42b8901108222c43698275067a0f5c3b082071f6e23e4151835d0d460d8431f848d04ae3c72172c8f1154d0b7e172869f05bd23c662288f114c90b8637782e091e331144da8b4d11e2501461248f1988a23c42e28c64936b2c0c57f86d7136a302459fc3db04ea0fec595c6f10e5d1f063ba87c0960723c463285c5275a30924dac9b514e30f949ca49b5936a29963e78c78936b2d345ec87770de20ff40bb914108063f0ca398aff1732262636b94e892930f7492248f1a8de2a9a461c7010a1d2306825903b11b5227e24b847c913b1cac3d844c380121eac35c84c328d516fe3d594710b7d0d2600487ab0a8a178c3c28349294d21ce31394bc90cf02bc27448458c4e1b3c4608f0e8fd71fac1e1481b8c6218bc34847bb81620b02397c72f0f761cac8c447bb8f761ca439747df87f2492a3b2c6c90f611c4e3bb922e85c30fdc399822d21820b82379d22510e223dc7d1469d84da0eca1a5c26704410a461a5829107a51a5622b84e88bdb081c69e45a79f3a227429e85d30d3a219a2a1c4031f8115060498032881f1eaca1d43738012010c020837a86c741d4342428d89662c0a003c24f062a213c41987f1000e0822004c363051a002420785c318850d0e1f988c2863f4fc43e34009851a002439e836315be30e2146c34300121cdc146831f06e625245f343738b860dca18fc3730b860a340048737290e0dcc146831f278619bc00487550e6e15041ed8f0f11e622942d3913314f51506146840f00121cf456f931322862b9a1b9c40f051a002439b948714fd)) (q (ReplayFast.packedGroup 6 0x25844b285ad11f219a4197826b065a49c47cd8fd704fa440a334c1b1018e2efc1738b1b07ee16b43188635048623e494986bb0d5240822d6c2e70c622d2c31781b1177e0fd43a7912917920dc660383f7168d0b9e0d883f5018e16b216cc62f03622efc1b88aa3018e0fd458d863114a62a945398b0b05b219a451b82071a720b9c1cc866515561f4c554466983620fd40638bbf06e229cc58585ad85b21aec354831d20410dc60d883f50d761d3c7d042ed8ca62c3216dc6b10d76014402a830885b31ac435d86311fc24b1c18040c78c6218d44c0824316362efc0d883f50d7618bc7fd8b2717220e141c18ce10fd2352c1688b4b12be2d1c4b182d9130218c431a82430d7606c41fa8ffb177e2e441c1838519c22c9c02987e905a2031c6a842d984aa1d3c39d8371085e33141768d13028a19a433290ba85a3352c5df81b107ea2c6c3a1874d0e9e18bc39d83f705a20b6c16c8c0714e632ac0d981c1035e33e42df8d5d08722ffc1ea85ac8fd308045df81b10c5e18c483a832f0fd20fdc5f68c0718161d749794b91964e080435d81b107ea3fec31886351302090c58d8bbf1a9a4d8c5c887e920e92e464c0862f0c621aec0d883f51ff62efc31a8243163635349b18b4716962e4447c8bc998ee4d3a5c8c631130218d41218b1b1a9a4a7c8444b2796361d3c39d8b26930306c41fa8b1b0d621aec3a786310e7626041808fe1164f0fbc1bb498183620fd458d831d085a2602565c70f206a1d924cdc38919c917b656d862f180e2c6c31a82250bda2d924c0c6b10d761d3c39d90c906ee41d418048f99b0a0e0c6af42e79a7235241c183951a6509f631786310faa1f5c34541b18362266c4cf827d0faa2f342e19081179109f631781b117a61d743188bd717ba199c3b6827d25aa1a2c3eb871f179a23e417383d5083610bc7878d211b3223cc305923485cf18bc5e98b1b0d761d3c354873b05cd23e64cf8b1b21124a4a13ec63103622f5c3b6862f17a6199c3ae899b133e2c6c6ce8d850836108c2128acb1b2a35cc697820104aa037482188b111ce1e34860860717520f6413e42e785860ddc56890bf16b106c60d8842d05cd212e318863504ba08fa206c84b00aa103245dc8bb1a39103635886bb081a422c425c74f25c90b9e42586b10d760b9c2038fbe85cf06c417383ef14a50b9e1738351036218bc31a83e507e2301c1128adb040e23e2455c0410c6a18cc04c80ff00650b9e1a881b105ce2c6c317863507e20894455841b1ac6450469e8f1f033e06546488d030536022491848ab836222ac20d8d9c915718bc0d883f110960e545938a3711562a8a425c1b107e2212c173862f03620fbc586865311f3106c69e484b8c5e06c431a83ef044920060df810a8ca72d1c1038ab8872b18c431a837384c208fa0d8c2e70ca626046c38b1b1aee20043a7873b1096339c1ca837306f223e407e81b1037e40e468f8cb1010a0524068897d973a02f21cac395161a101c529484b872a2c6c6bb874f0c5e18c431a873b00960e1c09f8d51047e090c17d8fdf1fc209141308cb11ac20ddc6ca80d312fa2e44630866921710e5658d8d77100218c431a839517b6354411f824305f63f7c7f082611962358469d92eb1b2a212c6809273191e0a6c0439230909718bc045884b0cca101c5514bdb963635dc1cc839706a218bc31a838719ce31945ed807d029e088c6654c6586a22c6c6bb87430c5e18c431a86330e7603f4665929304463654040864f1b1611f488f812d0f4e2aaa5edc12f036a06c40df8d011a3e32c406892f9173b426c57ec82503a520060298055100126064c082e70d761d3c3548631172e2bf488e831d05863f845938a5307b22fca57ec6bb0e9e2c341ec8afd16452e5e35d874f215a447457ed20107a12b2e58d8d9d084644ca4c0c2e716361d3c39d83771302031e39d8b1b0e9e0ddc565907515fa18c439d8b1b0e9e0ddc7f083730d621aec8609213164640e40638302969f3384679864f19d52bf65658afd0e762c6c3a7837720ea18c47f08b2707b62ae2593c6b10d76548257ecacb07b628da565c73b16361d3c1bb82010d761aa43f482c7143f1d3c1b9873b18c91fa6317863106160c741978b47169e4d3c36790a90fd126063188fe10d621aec317863500d601444b28221063a0c0a45dd28b1a251fa6a0390428ca718c41738b4b0ca6361c20390f08ca718c43a7911d17da287450f8b1b0d761aa439d83db07b22bf45cb831d18f117b61038d388b5b16b442242e785ce18c431a82cd048618bc2f686ef045a354c21184250836344c3f48c07173a1d7410092f318161f4c3eb8c0d1806181c32947e99aa2352c35d874f07a222ec3f48c89053a46123f4cd51163635343a7862f0c6a1cec3f4819306f2089456582991a6522ee3a786bb07a22c6c6a686a9052e4b3c16387e90e9e1aec1e88b1b0e7626040c991348fd3064c96045ed85ce18c450f8a1d17da1fa42f6480199ce0e1c6a845ed8c6218bc63786bb0e9e18d47fd9129172e2bf411285ec8fd3106c86042e797b62c9c13d833f0c6218d4166824316361bbc11690cd1a9a354c45a88bb084610947d587e91a96344c1e282e701ba20048fd4bdb964e18c431a82cd048618bc63786cf27422e5c5ed8631245d2f6e3188a1f1636357c6a9842321112e7658d86bb0e9e) (ReplayFast.packedGroup 6 0xf2e03b805f079621346d38981090e2c2c6cf8819100e13cc8c88cb2879703b401f8da326560f2c2428da702a6367c1368fe686df01341b741518a36359c0a8866902bb03e418c880b02260d441ad8c691a7d05460ae807701da00fc18c8831028e04ec6d18ce909463fc40a88d5504ca34fc0ce8d8905324b5a28dc077007e03e418c880b04d2146c08981470276368c67484a302a1146e31a862f230234fc1ad8668848f341407c83191016348c0a1811306a231a469f835b1b12091c20fc4271acd091e69181431a0a00e406e87f1100a091c65992f905aa0dbe9878d54848f00e4691814301ba1fc4414803f00ee04343a6874f0c6a18cc02880910066042c0a984f71b4a07542fb86011b46128c47c4077863220c408680390e9a1d3c31a86331b420dbc9878d55009a11b41238d670492107c69181430bda365c43c82cd05aa32cc02880770a3600fc071809100662004065451b80ee107c9878d55048e359c124804d06de00e464983ff1f5d01de1238d67261e355401c804d063220c42368249083e348c0a18da106de17b46cb887905aa32cc1668b1b0fe2223c267807b00ee423428d8da30bee23e63d1859c90f3368458d836f217117b6124804d05a62c6c85c441f848e359c18c8831261e3554236880b21261ae4354841f1926063c68284e120d621e447c9312883f028c1ff921901550ffe3178635052e0a6c8cf8d3e848f0c64418930f1aaa11b4849841f196628746498087048e348c052829720ea17b469f4247883e32cc50e8c93010e0c64418930f1aaa11b4026836f212600e40a183ff1a7e091c3f888050175287621386350c5e460469f930f1aaa0c64418880b1b120d6c96b8297143a024c68280f90226050c5864a1d8d721aa42709414883f0c64418930f1aaa11b44058051164634fc20f8d230286287401f8091207203d415c8d890b5b0d6c08942b98d721aa415c85ac943b4c3c6aa8319106211b45918d3f19262874593c4271b112c8e02882690632424c3178635008631a4110918106a20a5c64991bb259204ec6828c2519d1107e18c8831261e355469f841f192617b62f68d89143b0a7c96b45ed99260c64418930f1aaa11b484981911a0a486499d441f833a17b420f8d8888db3684317863501c2035406d80df1ace32cc6498d23033a46042f68d891a7e107e14b92d686df11fc1b74319a61e205401c8d55009a0c64674813b143a2c2c3f6841f164e368220fcd55063233a409d8a1d0072013440a8b0b0fda11b420f8c9301b2035c591446d910a128c24b84a51b46367c6d385590c9e11b2593c0e101be2c8e6b38b0d8862348a20fc03f1aaa0c64674813b143a00e4026881516161fb408687430e9a1d3c3a486310e76107c6d19297088e367c8e583891b2e10746b380dd01a6348c65980510122063c95f441f9aaa0c64674813b143a00e4026881516161fb40b0841f0a9e2aac6d2860f0b29107e07b813b024a0e246cb841d083e359a585cce90c6218cc23f836f079621346d384871b3e11f42a788d8909b09b43d28c10879711fc3a1874f0e9218c439d8da3090a4a5c1e5436f8c5e18c44268da086330c646cb836f083a359a1b7c3191b2e0dbc20fc0dd083d0dbe6aa82490632365c026803906de2c3458587ec961b26043d08da686df0c646cb8d55009a00e4317863116161fb423f898106de369a585c143083f107c691484d891e4aec6d187a506dd0c666aa8b0b1aaa21342198d6704922c346d080e106322c6e31786310e0e1c2c6d387a10d152c366aa84331ace092402680390c623f8c6d3898116361fb406e8b0c9637050c586c4351a452c2e16984331acd2876124824d1ace28746d34aab8a9e18c431985570aba368c9118d9e954b013412687ec943b18bc31887a125a9260623f932b090e258e88f8d9e92bf1d3c39d82b306f24b1a47cc61f1b4521d63c4862f0c624b523f4c64f1b4d19a60ce8d888bdb1ae435485ad89c24672206ccb3010e1034412909b265d10360a4900a87ff41d414b80a48797111c6cf439b80a6439a1cbc17520710dc63188635059a0b741218d5485db03741cd831485cf36146a483551b290b6606880dd19590b46333866518ad06c667180fd198d031e31786310c6a06c45df80c705b20b4411282e7059a0dc41ff8875104a0f2c2d682ed047e212c039840d16ca301c56d85ed072e081c0f08d371a22194e06e81d28b5b0b9c16682d1018e0f545cb43cb86e20b9c16882d9018e2efc0d883f516361ac435d874f04520e241c183090bda33940d983d286e30b9c16880c7177e06c41fa8b1b0d621aec1da90ad06e208a41c18301085a35da1b8c2d1018e0ed485681b107ea0b9c16c86b10d760bb44258fbe85db0b9c0d883f50d621aec334830085cf18d4063862f05a208945df81b10c62090c1768d3305ce0ed41fb865311ad0bb631a80c70c5e0b441128bbf03622c6c1c18d3905da18c494f82d9177e06c41fa86bb0e9e4d8c11683d3143a48ea173c2e70c6218d412180c70c5e0b441128bbf036234cc1f288d706e2081c56d42e78c6218d412182d1018e2efc0d883f50d761d3c1e590ad26b23542168c0c7177e06c41fa8b1b0e9e18c431a912905ce090c46b85ad16464d646a6838519c20b443f48d3306aa19a62168d508b5b06c45df82e70c6218d41218b1b07ee))) (q (q (ReplayFast.packedGroup 6 0x37c068836f1b4105b6691813d01f605941048c93034e022406b841907fe048498388152126208405385c102d90ffe1ff840d1af50ffe1ff841e881b0e1420681c31b2d10666498209000a333c95086090c0e36846d182d709ee1e8c2068d7a879705e483543958946165218bc72523bd0b5e0ad84a30b350b3e317863118cd091e07e903884131ae4354820909d21d342db9312841336941048d050b4a1ae43a685b7000a333c35d874f0332067c6918d8907a217f44fe8bfb07b20edc1ed8b831b2e2bd42108a1e8413001466782090326324a104c005199e05446598da5031a348c2fe9331213654320a8c051115504966cf80a58c6218cc44f4077852e0a7c14e8d3f20ea359a002c00500ee35ec086825504a2359c4af8d3e800b091c6d080771af605140028ce901ee049464981510226203405288350831054603b8d7b0c5e18d41a8835906ae34fc6c482bd044904960028ce901ee012c1238da100ee35ec0a2810d00721ac431786a90c6a036c052811306a20d641ab8d3f12be0dfc94982251ace35546d392bb0e4e0a5c1c3870b11ca2f4418b84c905ae0b3c42240a581ee012c6d080771af6051401c86310c662024406881320be11fc95d84831b3e11f42a78125070e0e546aa4005848e368403b8d7b028a00e402983cb02a220342368005196601243f69093014a34fc1ac92d90226341407a82090a3718d4319803f0a8102961238da108da00e41e580771af605140028cb300921fb48498151101a014c31a8633008602941a8811301ea03e40198d0501260826649921926ad029603b810d12be359c0248d7b028a00e4317863506fe4a4c1128d551b4e0a5c9474005848e36842368151101a0f2c02980771af6051401c862f0c6a146c6b380051a7e010c6128d0501f2044c1a8835706fe4a4c1128d891aaa369c14b82bd154a324c84980a4800b0544406851b1ace091c6d0846d0796014c03b8d7b028a00e41ac92d9022634140028011184a1fb401f883119260a6c104451b80a601dc6bd8145021a257c69f835925b2044c68280f5184a06cc038812e88db038406f8d67086e348a0a8c2471b4220d40a8841981c203542368d67196635540edc25d05de41120a8c2471b420f2c03b8d7b028a00e43a186b10d521cec82f804f009a01246cf8d55196605440408499093641146d18da70f4e0bbc3c58d670e4e1c2c62b41518072091c6d083cb00ee35ec0a2905f009232cc0278d9f223e14046d18da50bfe01346aa80771af60514317841906fe34fc1ac815112e2076c0f68d22883304343a786310e763f841bd43cb88fe123c24189631b45091e1238d0501f201dc6bd814507960d44089880f10ca04343a7873b06f60de43188fe11aaa0aac6cb851b0832348a28dc2471a0a03e403b8d7b07960d44086874f0e760dec0a281131016209c4af86008797091c68280f900ee35ec0a283cb0226202c413851b1a4617b4300c6531acd17b603b810d12be091c68280f91af605141e58113101e21944068835063218c41d288751096369c99487250cde4a9228dc4370a3634fc1238d0501f201dc6bd81450796044c40687fd1ace17b4649829b014917b66b3851b1a7e091c68280f900ee35ec0a283cb0226203c432880d106a0c6430085ed053219a22f6c62f0c622b1c56491830bda35541ca8da68c03146c35d86a9033a0b0a2f6c0771af605149ae451b848e341407c80771af605141e58113101e2194086862f12be0dfc6b38d551fde0e0c2128d96814b022406c80a48797091c68280771af60c640a2810d00721d0c3a6874f0e9218bc31a873b06b20d5c69f8d890086257c94990d7044a0dfc15e8d671b4e0a5c6aa8c9301b2013496487fb0fe2474c4c08d9f09e643a2123c0771af6091c69183cb06ae06446c443cb80ee04343a7873b0a36324c2f68d3f06f60f2c6c492a3053e2afa2f6c2471a46146c03b810d0d7618bc354863512be17b41128191058d17b603b874f021a1cec1bc83cb848e0f2a28dc247031e348a123c0771af60514086824701ba035c0688d67192632cc4af803f032e014427b8c2525d636946748aab0d35091e03b8d7b028a091c0e943198c5e18c4122825904aa369c6b38723094a1a3a123c0771af620a4415885102a234fc18c8351048d0c6603b8d7b021a257c6b38255028a00e43178635252608941bf8da7052e35548e983151b3e0b542798cb2848f01dc6bd88271016051408a4151904e202c9bc40778c6201dc1238d6702a2348c0a1865310520c647f18da686df13dc6594319848e359c12b81511a4603740a1836f0072205c3f88981161505461238d6702a201dc18c90930d721d343548191031e362464984e9053a03640528087196613dc2db86212625091e0a88319101618bc31a8247192600fc0499181032e34fc6c4835b031e348c0a1811301ea03dc81c805319d1091e18c90930a36091c6598087014a0a5c83a85ed1a7d091e28d824706322c8c69f84311a46050c8dd85ed853e2c9a28dc0d716190f2e0c88d22848f0d446348d3f06b62c9a0aec2f1099d05460ae8d230632424c68281511926091c2188d66848f03641ff92c882bb34140a88c930632424c0a192cb02ba0ffc20f8d8882a3341407c836f00ee0c6440581511a46050c089835118d234fc1e58247049e094c6b390f71b4d) (ReplayFast.packedGroup 6 0x1e2c1c38c4517aa188c2808c7281131ff468881db1a260b149cd8d2902a234bc693849104a600ec02880450c6a18cc0448c83012200cc07a80fd19ba05046098389070e34842108d1c8113344c0268cf51a5e349c2488d1104a600ec3178633011218043f6909305961182300d39b1a5205342198d1c858b34bc69384911982180464180db058a201c0a281471a3a45ac69448078ffa34440ed8d13009a34bc129803b008a18bc31987ed2126201c67a87a52675201e0ed8d1301ce014431a8633013230940198cdd01ea304c1c4815d1a410b1669386011906036c6608d2f09221ff468882530076014402286b10d761aa4832872723120b144a08807184a337409d862f0c661e9447248079282320c6608cf525921fec40387f08c0333043008807828e201a300c0510c6618d40228091006603d46608d271a5e1ff4688862f102a038468c81db1a2607c440b82cd1046044c404883904621802411c43324ed20866908d1103b6344c07a8cc10e9a1d3c66e810b0712065c8f48d1f101216b240bc0510c6618d402280910066038c3a6874f0196205c1cb810a902f1ac435c8631038204b4a2c48158c6618bc2308d2f0ffa3444129803b1a4e124440a905f11321fc444784c52736124431786311a52181428e92e10b0d2056317804f0c01201e9cd8d289003347469787430e7615fc3c587a710011ff669787fd1a3a09642648d2709221d0c31786350c661cec9cd8d290f4e05343c58801230241d4641829708c2497c06d84c51a4a013c47248018d621aa4832872718ad1ff6264862f0c6a099411086b92236107a0d7c6350c66014404880330e9a1d3c0d781ad02151fa63188b9517191e9626284608e470fe40634691870e46ba334c6d307b64342329c38723e1180692f8d248bff001426485fe872f05cc1cb45ff800a02e435885ed8d7210342844419833210622a0c13b21f9142e35886b90a11120e31786310905132624e929089071c8c80b446d8c5e18cc9a1441f8c5e18cc23044198d7218bc354863320491036317925e87970e1499a416d87f6031a050d275014215542ab8cea814336ac2ae8cee80ef014c082851a800b01dc050861100ee028430d8005024b1ae4358850a800b028403b80050c223692002c1251b4211b41e58ce9155601440028ccf1156341405085f7212e05b469143cb824a36840288005199e01dc05085f7008203f481c80850122324c90c80db014e1ffc44893251b3e0e6e24c911e824b01dc30d80a080ef02842fb8da302da348c0a583cb00ee34141cd8ce901f6049409188132a190e6e0028ccf0736010402980fd20720244659816d1a46034403b8d05014217dc6d1814b26a50e6e03b816d1a46001466780411926035c2068ce901fa0e6c0028ccf02da01dc3a68d231926035c2068ce90d721aa427485bd0d76082407e804100a2436c81c440d80ee34141e5816d1a46368c05085f7024a425a03bcda302da348c0a580a10bee00146678151032a064c6598d891926034403b808724f10f2e6d1816d1a4602842fb8005199e368424780df079634140a881931966324c90c934d26ad0f2e0b680a10c461aa435c84e10e9a05942de85df04110c662ac9096841329d42e28a7c82db07b405041258a9e156409240a1800a333c0b680fd0142082416d8041210210320b6c0a104120b6c35c86a902da4c4c94b84e085b71d0c3a6805300ae15e2104c0a10a9e082431885630ace367c94d8ce90632014402a8cb31aaa0f2c691813d01a210646d384870c9e093448689270fc60b6c4098d0501f6048a20cc31900d601b431786310f3e1a421e5c005199e1ae43a68371831a16f40ea4319814208242b38ce902da0014667854f081a03d40ea8d23063204f44504319800a333c05082090ace33a40b681d51a46056c206811906e2158c6cf86b90d5218c4432919926260f2c27084e91af6128c0cf859d1b121e2418c41d58d721aa40ea440d808240e41d0c86726250dc605082090ace33a40b685631b3e0014667815b00821ae431786a90c6218d431983711b12466498984e110ce13a4251803301da02d42ce80f50232020c112878907420f2e98791b90fd235521d0c2451a7e35ec1aa83a086e302842a78005199e066c0ca819f1a463414649813d01ae03ec0448121260e208c40a85c123490dbe1678c44814302840028ccf02b60dc2050c005199e02849eb8ce90082368c1b7908120d6015c0c68d9f1a4615643038a8c86e30014667804106e22e6484043718d721aa42ca84a326890dbe0028ccf0d721aa41b781d51a450dbe0508da30c0e29fa0b6c005199e010484040a18412001466780410d721d3435d816d00a6053c07e9175038240e405080af0b7a4c4a0b6cce905b605b468242db84120014667804101fe05440ba81bd207232cc6cb805505b635541b88389129905b61e58005199e1ae4354816d03ab0664274931282db0f2c1048005199e1ae43548d2302da067c6c4836f03aa4d1216bc05122b107561ff813d0412001466784f11b3e10340ea9097105215644308da305ae1e2418c8d7b25664c3c3d292bd217a474c6d34319827a18c41c383191aaa0e947f083551a7d1036318820909e2367c09e804b000a333c3038da305ae1e7c3d18da71af6121c12c83871aaa41847f092bc87ff04f407d8c6a86df)) (q (ReplayFast.packedGroup 6 0x18d4317918100b2016c02f8005089610ec22e8cc522221184404888308ce155462f861b1ab511860ed86350c5e46046998051007e024481c80f502264b641ad8d4d084e354222ec005087618c4327931b17da221422e8d3d07f60fe458b445d800a00f4317863103e218dc3ee816918c5107e3a7873b0e861d342df809703b60164002803d0d7618bc3188d5d1a8e34346788dad1b7a07c421d86370c9e4c6c5508c63110a06fc3ee83d302d2301216cc4a5090506c604b809100a200fc81c80f503b6016c02f800509ee13cc0d88d5d1aae10ec2ae822fa35a048a0d8c74d0e9e047c08580f5012e016c06681b1253a0484050838726a209a46c1855d1af906c604b805f1032204c43e8825036236b42fe81d68363047c002843b08ce4c6c2ae80a11b7a128c24140fd845e048204bc0dd01fa0b6406f8d6b012e014401f8091207203d40d884f71add06c62fe81d7104a204c94e854f0aba02946b4409780a200fc04890390362338c03b8cfd083e025c405882703ad107e27b85fd1add106665e84f71b79103624391e6814f424c4058f1d014d06be2798ca0822b0bc40d74089a01a0452002c005273602221c8c62f0c6a4abc8c090bc82bb039c0ae42e781f21fca172c62f0c620b9440d426d84da3e6a172d12b0d1d0b463178631185a30ac94c8c31185219943e88c2e848f014c1234089800a18bc3199343000a132404440fd81ba035c64540e5829604f467740898d6200142f680e5000a02240e8804500a203f481c809101320b2621481a681fb03f4044929505a20394002840d00a20114840851d059246340e886bb0d5218c41728429261e10cc0d382c3233a13148cc93372316052c41642e580a21d0c35886b90e9a30940b985790bea141207ec0fd01124a5416887cb18890b4604481d10e86188c16882e5018d0b4616880fd0faa18c462942d18112074431185cb01fa18bc836890111620b443ea8c4c85a31b3c3ae863b0faa1f5c16840fd81120394002851d05924a5435c862f0c66118488d80fc85cb1f14a1642cf8bba031a07ec39301fa18cc002862f08c213140448631059e27944f08aed18920b9497087d718a10b968c68dbb1b6a35240a580df23d608143f842cf8c6600143178461098a0e4c8c680890c620b3c4ee89d90fae312c9708dbb1b6a052c06f91eb0fe24c3c85e42cf8eb21b3c88b40fd8c5e18c482d8c41187e1d6488b40e581ca03f2164c6b90c5e18d4319822122361182162c245208a42f209ac0df25d103f631786b9000a1ac497d40e58112001402286b90c5e18d4028840d252201fc04080e5083e446c11080fd184a0b140e8873b0e861e9c94a862f0c620b2409a8c410cce30fa164cc450c46070454341358c4607042ec8134858b46346dd8d851a1e36bc6da8cd91a924a1c02780df0072094489840fd80a2001402286a9083e545c81c80f50e9e1cec31a862f2522020435c911b04420dec820840d0e861e9c8c68089252a1d340858397032e508c97580fd059636ec66c81d9216103f635886a926dd039600280512522020403d840d008a1d0c39d87a701124a540e886b10d7218bc354863302a21184273911b2a2e067c2ff90c1202a0b1407e80e5035e0bc439382c90c460dba164d29502a2405407e87430e761e9c35886a905e21c9c3e280c70c5e18c49298535059106be35886b90196070c28240e58e861aa4a8b86b90e761e9c94a86b101ca032c28294850bbe031c1a08c4481cb4a5407240fd9a1e36d467981d9286d039635886bb06021d0c3a685790e761e9c8c6862f0c6203f492992b7059203940d7832707322dda164cc450fae0b9207ec1d901f90b163188635047d07666dd92f51b5d06be6a6899b1af1039620c80e50f1635f42ac8ce481cb36c4a1a8cee8113001404482c503b210d4206805101ca4e6c0d781570336066416486a90e76011484087430d621ae431786350f4e17fc1128437084a11741739291093a139c39381ed0c5e18c48a282cf18ae2bec3328af8859f0e4416742c9808a1ae435d862f0d5218cc16382c904c640ec04145ff8e9e18bc31a873b0bfe0dda22ec1af0332066c35d862f0d5218d421b82c708ba17fe110851d81024a4222ec43703da1d0c9cd873b0f4e06bc0cd81990d621d3c317863306ee147424e84f708ba1f1ca4887d88a3b1d0c39d87a70d621aa48c68727059636ec6c28d951b5e36d46b98c9d029a095402780e1053a134447241af808a1ac435d86310c6a107c9488081208206bca118437084a49ea20ccd0b1a1e1e2c67f40fd9b76343c07e8cf2859718c45c687e905a219bc5c941d9858a02242ff8005083e076430c840d176107661658cbd0832107c64f86bb0c5e18d42178437086a07646588cad20aa32bc112835719520a64236cac30b862b1220cc0450c6218d4319906b032249b40c18cb100aa015c6558cb50c9e10d40ec89ac8597132420c42c588da001207ec0fb112902262ff80050c5e18cc6529343099234bc3fe8d1104a600ec02880450c6218d46938491058a4e6c69480891a32419440080e1059620cc9c28cdd01fa40e4048918924b6344c8c1835120290b2e070888f273634a431786330c0a1e9428e4089858a4e6c6948d271a5e014402287430c6218d4319873b03b6344c04480db19060244019860501fa33742198d1d0f4e) (ReplayFast.packedGroup 6 0x10dc6454015802a325c0708c8b000210dc64140158002320c002843b18fe016c02f801518f6034c64582d9193a063464080fb0246206443e846b0c9e212c6444015800a10ec63f8151190203ec047400180be001406b80d1012e000495c8c7b05b2076c64e8c8909e6325421d864f002a31fc0428c8101f60234235881d253902362798c950aba13dc64d4085800a13cc64a843b02a213dc63e8c9b0aba4d1c46c401581ae000404b92b905b232740688c7b03b632242798c950c9e02140288c2500290216002862f0c62010c0468a0c802b000406b809701a231ec0ed8c8925720b6464e84f3192a193c02880050e861d3435d874f0c5e18c464080150082053c0428c8f07a22fb41db8c91037e4c7427b85731812098c550808d8c6e321a042c0150082091c00080d7012e034463d81db19124ae416c8c9d09e6325432780050566321c31b84170e861ac435d874f0c5e18c464883d317da2a840e080c30f8e05b45a2401581ae0004640809701a231ec0ed8c8925720b6464e84f3192a193c06680050e861ac435d874f0c5e18c4a3e82b3190e18dc00a848319220f4c5f68aa103821f1c3918bce802b000406b809701a231ec0ed8c89190e07c400292b905b2327463e80f909e6325421d8059007a021400a888b2635000604b80df00b60334002844b0d761d3c31786310c6a1cec01f9181000204d415c8d4300a202440ed8d8d2072356407a808d0c6e36d40b781211a120f4408a8247090604a41be8cd31b32203c1ad83b710ca043c52582ab038235fc8ea92ac824318d431791811a86001422586b90d5249cc66992d7052e138405b411581be00046768097000a18d431791811a86023431b8db504d604d4028803f012240e4066874d0e9e042c08a8813104a075c08b8083094e4a5208ac0df0002001431a80970c5e46046a1808d0c6e36d409a8051007e024481c80f503b6356402d80cd0c6218cc09181210a9e0e249a081151b3105be06f8001000a18d404b862f2302350c09a81db1ab2014401f8091207203d422582b900b620bc41a880d025233b48f4816f070e366420e8d7e8253363401f81b0811b037c31a80970c5e46040008d43026a076c6ac8051007e024481c80f5000a112c15c8d8d00b602346cc8129105e20d4406816f19da06c612385ad19a505be02d838923d104a60f8805d041a0f74105408d812e107400080df012e04d40ed8d59000a112c15c8d8d0c6a18bc8c08d4300b601743a786310e7635fc1bb835517160834418885f073e0aac1168d9905e22c22000c0d10002023404b86350c5e4604654803f0d621ae4287812925ce00fc0008635012e18bc8c080d1195202340948053196a001416c8cbd0c6e017c066874f0e7605bc0d88cab04ba4c3c0418caf029e143464f41b1800a10ec31b931b110a21ec227416f807e000431a80970c5e46040688ca9011a04a403b8cb5000a0b6465e86370d761d3c31885270a5205bc9878427195632c41e8931b0c9e22145f68831041a0f5c9c1416f81a2000465c809705b232f43a1873b0f4e181c1b7412981a232d4002809705b232f431b81d10e861d3431786310c6a3284094806d094632e42bc855918ba193c6558a8f047a0e5c0e2412981a23284002809705b232f431b862f0c6204a465c92970ab23174327884b195504a60688ca1000a18dc04b805d019a18bc318884b19564c6c3278889141e20fc84391a9195d023e02d805f045d0236002809705b203440008cbd0c6a18bc8c08ca90c6e0334052849709e232ec02b862f1f62023403b8ca30b4a30d2046c03f03a21d0c3a6862f194215dc8438caf109632ac1c38a5f038e05cc28d400189e6025c0008197000a0144939874d0d7213dc2db8077007e024481c80f503b60b6431a862f2302034402d87430c6215f4046808f197e335c6618cc519a218dc327855d18b9023e02d805f000a18bc0888809101a220c43f808f186a1714228408f800a112c977931b222102366798d49083233646ca8daf0aba0d6c34d40018362014401f8091207203d404b81db05b218d4317918100b2016c02f805d019a001401e87430d62189427b84f3083e04a46d78cf31abe343c6a4843b048e120c0f88cd90f8e367406387b50f6e08c40898809101a220c40f87db106a119c047808d000208342ad85d30d4a18e40b783bb0fed08c666c86350c5e46046a4835b250e109c6ca41298c6a025c3179181012206c427b84f3019a04a40ed80050e861ac435d874f0c6233e467b8cdb1a0e4c6c0f884830c9e22243e383d31a062fb441f80c707f608c2094c635012e18bc8c082d90122014401f903901ea06c427b84f3083e1d3c39d87430e9a16fc0ed805d019a001422586b10d7618c423084830f8e0f4c22e80c701960b3409491110c6e4bbc98d8d3d0c9e22245f6883f07f208d2094c4f309ee014401f809120721d0c3a6862f152a174c2e78a8f153a15cc094852118120c6c8ce4483837e0bc40654461800a18bc3188cdf169e18dc2d28c6288bb032431a80970c5e460416c809100a200fc81c80f5036213dc279841f0e9e1cec3a1874d0b7e076c0e8805b000a112c35886bb0f8e07241e980c7048e11746688d571a824bbc2418835101a044c96c835b08c1120e106835b06b211866c584271af91176028803f012240e407a809703b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d7200ac0110002001422586b90c5e1aa431a80150332067c02e918100b2349c27080d5099a3294042811916ce10cc8b840598002004400a81990c6a18bc02e91811a22064c67a80fb0e9e1aec0cf83d11a3e0164002844b0c620b6491e808d194a022c02d8d250876212c6898c7303e22fb41ec87e080b7000402d80a509e2153c8d58d2a811b18d43179181000a112c0cc82d9247a1d3c0c986bb033e0f4468f863103b602142798c7302322fb41ec8b8a80bb004400a8193000206643a786bb033e0f4468c80d301c23294693808509e6046468f86bb0d5201741618d11241a017e55f83d915a90176317863125660dfc94988bb18e62ee200ac0110002016c02f8005002a063c0cb8cc101ee0444404888300ba346406980e1194a349c27984f71a4a4cb4695405d8002347c6608011000a112c3a7862f0c6a1cec8c0808d1a220df40478ca4802b00540088001000a112c3a6874f0c5e18d4085808500ba329406a80d31a4e3464251918105b248f40668011007e212c0008cc10c5e277c8d79087117501763a6874f02160054008803f00b61ae431786350e76057c0ce85bd00ba034c08a861d094616542a7809723020b644258fe5000a112c318919926261314433903900ae4bdc02b800501ee475c4b78d8b06b6350204bccfd198e03ec8d8405d8e9e1aec0ce83d10e9a1ae42de815f010a18bc31a8c9f00ba460465692a70c3a128c2ca854f26010176042819d196200fc3a786350c661cec7f28ca906b625bc5ae8b6f00660f6c2e280ad015e2b7200ac74f002200540468097018606743a686b90b7a1cec31a862f23023f94002811505b201746dd8cd51a8a363c090c637258504563a686b90b7a001422586a909c24c4c0f1820880bb18d4008862f2302001494b80a505b2017466192ab26be336202ec005089618bc02e8daf1b16350497792c280bb03dc02e40c38002016c6948cc1194a03dc06a81111a4e202494b80a510264c4469240978c6a18bc8c0800508961cec000874f031e065c6608d11194a347c1be808f86b603545b98d2705b248f2046c635002218bc8c0803f0002016c066874d0e9e0144042810b031e0e5c87d82f1104100563a6801100021d3c00a8d191a52330406980e101ee329469384f3010a4a5c692810b02fa01762ac805c802b004435c874d0e9e063c2de810b010a00540478cb90ab20232047c54f01aa034c6b58d6d014a15646b4401580be023c04680d501a635ac94b8014811b32b465a808d254d023e3a6805f0e8611942bc801501a6327c07b805d1971021601f86350c660b5a02ec05b00be00148eb90b10b82309a00acd6d198e03dc85885c3184d004600a80d9010a025c94b80a5002235a46718d6d0ab2001422586b90d5213a40474011812e021494b80a5002a033c00080cd000a112c317863105b2030c008884b086233746528d291a5e344c6398d25071215646908c5d05e242dc26782b325660682008c0c3002a033c000801103b610c465240118186025c16c8085252e0294000805b00be01740028115086234a46898c731a4a10ec2ac846b26922224008930c822b030c000843119b9030e04b82d9010a4a5c05280011096030c21b87430e761e9c68e86311a5234bc639878b17a9030e42584371175025e04b8014810b0054042809781b6000469380d9086e35aa042c115002a03640678cad09e6025c0af84a3010a030a08ac437012d043e002844b0c6e444493e838719bd030e3a1874d09ee15f42ca4097802a03640678001194a346427b84f300020b640ed8c731a5e34940288cdd09460334002844b0e861d3431786311a5615f42ae8c5d13ee42dc843826312be056c6044085802a036406780db0002001422586b90d5218c404280c3012e1874052860f19ba329468c8d251a560b640ed855d09a631cc2748c1e812f036c00080968187025c3a1874d0c3a183c65284f30af9025e30f8d26810b1d0c3a680850bb215da042c01501b2033c0008005010a025c08781150186337430b80a1011d045600286311a5232e46b6861705b2076c050918b09a6307a087c005089603e635c86a909d1030e2fb80d9019e000402d805f000a18846528d191a4a0b640ed843b0ab231cc23588831126160a04bc085002a036c002844b0d721aa42728ced1b5236c42ac8005011f134c60740858bee005406780db0c6218cc052934119da32dc6d88db50a0236cc2ab82d0802b005464a8085011e17dc0008c830c3e326c63f87430e9a18c43198c990aee155c9a082d11939023e0008c830c2e023a046d297014902160008c83000a112c35c874d06e2005464a808519360234052808e811b31f40468c7e811f140464b80d518f502362a780f700b646c2042c015192a31fc02d805f010a153c8e08c7c810b31f407b87430e9e1d2431886330e764d042238c9d093232642ab808c802b31fc00a8c7d01ee02142ae80050876023a042c01518fe021463d8097192e038464581db191231f407b800119060174218842b12be32349758652812f326c04284f718f5023694c8584810b005463e8005087631fc0008c8300be03540698c9719160b6464e80850c6e321c218895e810b001422788771022470a00acc7f0002320c0ab80150a9e15742ac8c9b1932184c0428c7b01aa0e5464b40858002320c0468c9701c2) (q (ReplayFast.packedGroup 6 0x55c06687cb1259055e2f980cd05521c044b686c902ae102c01a91b312ba265c15589ae82af25b43af820d006a010c022807300ea41442089495063e1cdc3b487830efa27ec5008693143625744cb853d0c9218a419d822d11aa284c45a903c819b1c040ab80cd0be64144159c74720d1033601a89110552055c066830b061e068448741578552055c4b6803512221b2448b82ab1231055e3c482a912da083403880410086011403980750766102ca4294830e6e1da4349864913b6057c0ab8399130d055e364875b02ae485a155c3f727410aa6154820d0f96315c4b6807100e601d4155840b0f5e1f3c4ca83b313f228242cd83990b023db2155c20d12510aa610683f5267227e4066803512b60b4c3e58c5712da01c400d807300ea1f3c11d8995076628242cd839922ee3cda066c20d019a0aa4205892885531f2c36480cd12da00d415489550d920fd43af93a10dd600d400d8073080a08ec4c183990ee244049168bed0cc650c2154c3f5006a25749d08405135d03363e79053019908f63bc885c84630d64755420d802e1f344f841f184f60b820afc15f0cde199c50c41bf80860114a4086490d8a4f6a08fc043008a512a04bc3d900c900661f89426802f006408f8017012e06fc1069013061e07c44c1420d837e025c00c811f006a253c097894a837f00d44aa8097130e006408f80170dd200fc02183fd03e24d9c18583d5058224d40ef81bf1285047e3aa875d023e276a0f8c019002e1b24374803f008a413c48088af11921c4204bc03507ca025c4888041007e05dca0f4097802e006400e816d12721b24374898712da1ddc1fe820c803b00fc021828707c6493a00cc20b003a07c40b68019002e25b43af89d3130e025ca3c420b806a25520f8c03512aa268c00b86c907f64e844b68987218a077c4f6406587f608c200cc5c7136d005e4f4820b0daa00d4022823d002e07c400c864312da27b44aa893907ba1dac378910f003b0ff44c34019806a255411e8939002e276c00c83dd12d9006613986f104163c3c42288f5116200642658fa512d9006678788ed1f3a413c47a8841041609cc36a82a9040e259a00bc23d0416131400b816d006a255449c89db0cd2268a00bc0650032005c00e93f6847b00fc02183f111a108d63ba85d12489082e10589e8846309ec595422f87b61cba106c75f29d1082e01f8045203626da0f8c75f12d906fe020804307aa435449841a187d6509a0b6c009218d04be3bb8696823f010c02286df0c950456374870e8187012c2a04035806a047c08a807100de010c022807300ea261c4ed86430ec64fd44f486490c963f7436486e90cc61a9c35786e11272030c4b68fa307ba1d7c47a9479115e0fd483940c3a18a047a01ac12f006a3c3c04bc3d5011f010401f80c2806b04544c38097123e242408f8789022a00d4047886f127218fc862896c811f04bc4d1808f22a624e47d1896c825f04544768f9d025e261c04bc777012e41ec46289a3123e06844f4409793a6172c04b85d11392247c25e85451f52062418889a313c60fe4825412f8faa047e08a89ed0eae07c408f898703be268c8a9896d1f460f7410383990676442208fc9db037e05b44768f9d11e6229442d812f022a27b43ab8043008a082c32486470e6e1cf435386d90ed6261c4f1896d13d2196c1cc833b29ae08a43c885cb071e15fc08f85570aee2722105c1bf02da23cc45289ed0cc6261ca95896c837f04544f69153037d05b60f886d713da1d5c0b6412f83e21b5c08a89ed0eae1dac0208043025e23fc47e88a50fca3e8c3d883d507b60834105878f07260dd44b6412f83e21b5c4f68757025e05b63d883db02da454c4d1416d93da1d5c0f886d70f620f547d1816d20ba05dc489420d92ea454c4d5412f93da04bc4ed820b80860114331866b0c8e1b644f4412f91e6229447a88b9022a27b482583f520da172c037807300e201d43268fdd0eae1dac00c878f0f1a234c46d857f08ca15541c1898b0aea04d409741f193da045449c808f037f268c0ef898683631ba4364924483430c9c815416f8eee3f520b6cfa30f620f6c4b5415782ae39820afc66b1419055e3ab835b06b212aa0a8c29d1e31023e1f1808e82533ab41ad8ed4822b04543e589f0822b27c408a81290032005c0a885f30bce062a0a8c019002e05440ab818a82a31c0c038806f003a01cc03a84130192520c0a88fdd0d820c220abc01d097a247c0a8d47b0826520c49d413581924dec9cc4129822a01c403a89ed0f9e1f342ce89d313d21d5c09a88f311da3f2c4d181510812261c094815707e224e20abc33f0eae09d41de891f29da520c4f14129930e0cfc0a8875700e20064047893904ea0ef448f947b026627242c08129070a3a4a0a8c03f00860f541ed8f99127104d63648041007e1ec41ea81a882531dc445287910b022724a3d891e822b04544f841238d9e1b5c49f41158f9e41bc0c180cd93a6170c4e640c383da06aa04bc9cd0b9e274a047c31d284d018e21d8063111646dc233408d81ce52ea02ec2610936195c347405b84aa420a00ac66f0dd21b3c3b588c512024bf48ca88b12471004600080050e9a1d3c31786350e76004400a8cdd0332063c0ce8cbf0216339c0428ca101a6016c6718cf32302337c7f2812080b7005406a80d319da0b64671405983be) (ReplayFast.packedGroup 6 0x174c5bf47c597122e1c2e68b808f6f530c54947b59e5205460a88299053e37e20a8c1511bdd1e965b183f916ad1e4656783f915a91df614f863715d50f2e07b83ca8ecf01ec04083368ec3298c1fe8a44883b0fe4588429b883a389414d8dc48eb32f2c1fc8c6c80832dec579804117e51d563aa8a9b0b9a2a423aac5d10b9e2a2a3a4ca4907fa28e236acaaf07fa2b32369c6d30da91cce01e803b006e37aa397c72f18062f341fb8b428e5f1cbc58f83fd17451cbe1fd83f916291c8e3918a548e570fe4523472387f60fdc53346ff92f24e4c4bf46d989024c8236acad107ee2ae2369c3fb07f22ab2368c75f07b24fb2367c3470441104e2a284128987095485344c18982130a365c5e90af10efe1df87de8aa31dbc45b88a522ce19442a8878c830b0d340c283cc8c7b100ca3943938eb22204452863d0f1e08041c983768cef398c72e83831ca50ade1cc87710f2108ce15b80b68027193c33b88bd110620e4234801304651a8e03f91368d371b2c28989368d330fbc7da46978dda1ba45a4468f89421116222845e820716f4081811c8d1b235c1fc83fd160119a613482650581196e1bb83470475194e07b92de84171b2c457941d0d4903f61ec820a801b1b849c0400b849220ec40280bd0016003407e464582b64cf2321c3fb22f518fe04a80b687cf129429c401d87ce007231dc8e90a1118e618793fc8c4b02d4a15911a8c2f12d422443ff870e0ffa1cbc795072d184e36f87ad0d8640c414990b300650a9636682a485430a8447a4447869a111a300d52926f90e5e08093f2803b0d1400e909e8543210415042a5806e00ec1524113a5ae0d6c41a880d0225005e00b8396848f005c12345ff802e30222f6c0171849177600b90c08b7f005c8404349802e0d22261c0170985077600b81dc8b5b005c47845a5802e20da2cdc01718e1160e00b86d08aff005ca894579802e1a32147c017051d15d600b94ce8abb005ca49455b802e51122abc0171f65152600b93f88a5f005c2974541802e4f4229ac0172789147600b93d28a37005c431450d802e41f227ec01722ad139600b9370899f005c84344cb802e41fa264c017221512e600b926c8963005c7eb44ab802e4bb224dc0172421120e00b917c88d7005c7e24467802e1522230c017203d117600b90e488a7005c7e44451802e238a227c0172109111e00b904c8863005c81f442b802e40e2213c0171fe100ce00b80328107005c041441f802e1b74907441d853a0a646e04419827e0aa220bcb2107fa0fec5d342d1aa560b4446f44138f5252ba208c8490ec90f8e00b84a320f10f5e24784b0814f035c05343d38ea21fe204ec6bf01390f0e3d6906685cb129417242d787ae0b5a089c13b02250236177808c863f104418f43bb8a8e53da1d9c5e7118508f6204823c873f1b6c2294395801244d21bec00924250dde004837686f700241be437980120de21b8c5e313690dbe0048b6886c3002459e435d8dbe24f218dc28b0dfd0276357809c862f1d6c9d1431387e60c4a188c77920390bc69488ff285cf1e1c92042e180123f9216bc76110a90b463ad922685731d9c32242a9807a4c7a11ec28320ed044e07b8112841b005c15a91810126544ca0a420b8fca3eac19e92070d320ef2103c31d166106fe2e189ce83431a9c356850882db03dc09d91d682d71cdc39e857882bf052c0a4879082af170c49241278c0a3c12091c50309f9047e004837a8007052404580d123f60edc4129061103e000c0b540cd94fe29ec2c08a8680eb005c7ec4073802e47da038c7570ebe2de2037c4a3062d0116452885b0ee20e64a95838b0cc65082021c24b070e0e8c96d81268083313c3698297076a01047db888111e643aa020cc4f0da60a5c1da89f321d60f5c13a833d040e1d8436988f511e623b4458884110ae3f2c7d282a30d460d741b083c3091a09540a282e6807f2a7c52e83f914d900d616082c703ea088a00ec4212251006e1c292dc803300ac25c9517250a13a200bc01d0036005c1ea83db008200fc49c81ab0862006200bc01d002e3c3c4768fcb006a261c3998954803b03344d1401b803a010402190c2802f03344d1801d002e00d4038806f008200fc00d8043008a01cc03a820b023e44bc50b83ed003208ec4c9837511a20c2c1fb839307564ecc50894310dd608f4506411f8416007400b807100de010c022807300ea048c08f91e1142e24fc1ed89930e6621b443888af11ee4c5450987c914221bac1878156823f24e4091801d218a047a0abc01d0012005c038806f00e601d40df87cb142d047e1ed820b006a006c039823b02ae232c0af816d07ee1ccc43888f70f621d5c08f8a1282db264c36c899482bf0074004801700e201bc03980750e0e1bac187870f037e198c50b8a132862057a0abcfab0fca1ccc3d88757132d048e00e8043008a1b148f08122823f010c022801d0012192433191e10db21cac3ab868518ae21b433d88b9132a433450c40cd82da0072047ce2305aa3b0200ec96d041a005c0668a21003a26c49b48017006a03344b0801d136225b44768fcb21a63e9a00ec017041a0334510896d02ae023c505811f128a00742e389c4823f005c364803512c21bac7d190df11ea285445787110e1e144c331811f1389055e00b803512c20c2c18781a11289023e1f2808e819b))) (q (q (ReplayFast.packedGroup 6 0x3a3a409c6a70d5e0c02268c4d11025255646a8ed887973a247a78e5b07963d8241dc177030617d2013c0271075090e8de8243068e0dda31dc7f90c75253e3cd87d8929b2dac3328b6c9297329c9998c84801b086400649458b8a2fea461c057236a11dc46149438dd220144a0d2050e2124fe36386cd15d524f65298a251496206451c493b900a229a3accc3f0cca1d645f6463b8966476c31d84ea911700bc22f486f90de222a49cc4a309d522665f68ac927422ad2268c4d1099a377a1b5c36b249119de44c867686f713941bd487190e228c249bc3470afe1b3a49ac3f1035508ee0fc823a922f12cc9be4899922e39541aa8e4c88db22641ec846c91332b642e18ad690df037443742c78dc60b1a35ac6a70d69224e449889892630eac1bb43579ede3ddc1ab8e66925b26fc2e289fc901b0e0c40648f991f2171c2e18a7685e313ac8f284b3093e0bc42208504816f024c05b4929a736249a3e2c8990f89249e35486b909c11b3e3678378906749540c288328d9f1b3c1ba410b8e9e1d34085491f89ca0de248cc7cb0f9e164a3b7c76f0ee21db45e049178cee0d6c1ab8f1291bf0de41ba874f0561002e1c3800a90eb012c43a4253868e047a127c8df049e3c4c1298f468a17158c285491389664f22488c14920212436530866514bd0abe15782bb0d8521f635486bb058d214e356913c827721f409d470390a61c0ca7340a9800a31cc6528d271a4a02a464146779e2a3d0c1ac8e56871339f433b88811d163d8c1c48f3285630afc1584129825238f472083551c85062e486818b1cca0d64793490f87e2114c21c42319c7e08c4761490d83160d5c1aa8e5083173c8472f835b1ec9013e027804d009238a2070c029031500e601c803d006e372a06cc0e101b121d60278874827704ec71c813f1c81228645080ba91bf093c46f48a1827a0524742870b1d21038606e88a081b3228407080d91bc500ae015941887070e0c7b58e97070e3cf21c1c90d1d1a0e0c741490d870a0e2479a4909870a0e2475c48f994f21714549418b805a062a089c1131d9a3ac414c8ee6817704f40a48e8c8117022c05d424984aa092475c410b821610aa44ec63321951fbe1c387ee8d233b0c7378eb70d2238fa3e2c7c51139230e0fd80328f8b3bec80287c5118523de28384bb08f9037e06f9460917b012c45e489381ba224a013c0270ea5227644e8e4691e30e0c73648998ff6224a43ec14311311fee070887c822739d47238ee71d62044c75e44d387e24672127c257049e095446c8f24810f021c805897d104e0c3c946400f807a1fc43fd84d32646003c88248e391c63d542408f5a91c712342438f5091bf236446b47dd8fba089431a875291b30914933884891af094412c8f1a913b38fc3858e4a8f8b14443e2870b11392356761870b1dbd220612883591101234612a88c986ae220231bc03b0c6e123494148c39df6030c73a48bd809e0134740485f8096217a45dc05504ba020a094c12906ae0d64757485f8092382a380c7010fb1211612c885e828b02640dc818a827705140a1813b1ce120fe422883e86db0db405b48ab842e0e9c1ba426984c609a41ba43ad80120eb43d348a19142035c06f8df49143375c06d8ecc9117222c70980cf1bad227e44f88a101b603546df48a19bc6033c70e489f81ae037c0688dc6913b3b347698e6f0922030a44cc149027a38ea44ac05101c6020a449d193231e38aa448c6071eb9222e06b80d11b85222636487571595221637485a3100a4aa21dcc3b90a711af635586bd09cd03ce06080f2901f095443f813f101d220e12a8881828a47bc1d2487fa2c20c5243ec0d31c39125602b8495010521e630486071f2921de0dd91fc90db0154436487580923832438c665146521be06980d91b7d21b6272803303e60dea432c3ab0fb102ee5ce80ba90c718d4354874f22b6047a044c143011104ce082813290bf124c966485d81da14e20dac1b5206d1f1672580c31cf5173e2e787c490ab1e7c9c6485180120da43a9484d8e0a1052424c849109a095c1248f38909b2124797824d1e8d2126125825904aa3cc2422c24d04b23ae241fcec104963b7a41dd1cd016d20e60a48c22906f0bbc41ac25d047516c65af8b8107f62c1200dc13b070a16c400d4833a28e00ca1e9c34d07a520c652b83fd1479111e5788bbd166a516c62943c3880244741e19255088d0b46314866b05a1002e16a800a808704fc021482f89a629d2416c49d0a7120ae34386890105208e1ed82750dae22741de48218506207e31786e10d8508be13a822e8e273f2c7ce833f07f21c4a40ec0092955206636b8b3e902f09d41ed8fc6902b453482747ff893a477a10fc1f5043d11a635986bd0a1102a6240843b015211a444587fe8b0b04149ee40f78ab203dc2c247e980fa53ea36ac7050fd11b4e36986d490273bdc2698de29023387475e82d51d99203e0a281491c71203607d9334900f2ce42e98b3a900b1ddc3b98775178120061fb83fb175d1b5636a8ada8b9b2fe42e68bfe8b374f642cd47b78eaa1edc54f47fd8c8248a23fcc4b30dfa142220ec3fb0839009e0fe8295004e0d3a3fbcc3915ce543c5d947f380aa098404147e9819243ba3f0c26b066d1f760fb82248fa306f42fa452d84ea4062293c52d0a4e020a2e7c7d10b9e17445be47d19706) (ReplayFast.packedGroup 6 0xbf626486dd0db625b4a3b9517225a049c05982fd0aea1b6ca3b80b3225a545c25b84e10f5605f40bc81930dee258c19387fb025e12e42bf84a115ca1a7c36783a911290bf64b681270dba1b6ca3b80b3225a545c17e85758aea1b6ca3b84b70f5652b44b142fd8dba25b48968759215a1b6ca3b80b3024e545c25b84e10f5605e40c986f7211e258c19387fb025e12e43fe82fd0d3e10e404d85850f2225fc30286070225258e84786f70db613849688095052a027434f84fb1ff2497c33c89630e6e4d524b6c5230db91c561ed83dd16b91b763e98979034e1c5436e47c792e22b72260c377243e1d4426085bc812b1b0c04a84ac8dbb1d643d584bd0dee52b436e919d0f8e25f421080cd12fe25b493481b292ff3e0c3048ef292fb1eac37b86dd0f8e12f48ce8509267e16f43a894ad12fa0ddc47147c7866a1f1a4bec5bd0e7a10e44be8719036610524bed4cd0e4e0bd4357855a8e2b25e40d387ab0e2a1b7637b84bd0dba11424bcc17912d51e463c8897587b629a24b8c3db17bd25b636983db14761c8c1b88a8892d7171c53a496784720c0a0dfc5c7037d253e20a84388efb381c7c58f2d0efa3e5a4a2c15920020e9c08e41bf982a306c0df8c169273171c41849298b8e2d9a471c8e30eb1243e4878a4b07ba289a487c3d907b62892471c5c711c62d6c1ee8ad291c70f641ed8abc846f12f4284847108ee020c25c828b046d23663b592090f1d235e34293129157363c3038d1e905f17e477c882f1bcd20760e1852325f65222400cef50c0e3e1a16bca731546294c16b8a3680f701ec03f811d08b91fee1458fea8f2b3eac3f2882285fb1bdc25e87ab0a461b6c270947705fa1a7a395d45d06ed049e3fd81268e371e5439545378a6e14c404147158e2a1c6a3acc7590c0e18247bd47dd850a00ca093c7dd024e3c223fdc5f90bfa17ec78147dd8c0e18247c947c78e3a18fa38dc71b01da18fa3cac5f90bfa3ba23accee90c0a3b9a395ceeb0c0e3dfa384cbf518051c0653781df14c51ace0ef8c58808739bc0218ec28d57171c60c44af8f0e12ba348cb2910022f8a344c40303911a16002844b016a03e231cc94517c117fe36b85fe8c171ef447e8fab0fca53fc07e8823158917fe13a87ea88333b0c7658e6f08323b222f8c5c3170917b606e80d71bf116960ad949a846f08dc181457d893e24e22b5c005091a12046d7456995ee300440c8b408abb085c041455b860610522a3c05100ae141a194c685077a09d4511432386460ca4041451b94de0fec522450d8ebe2dc2097c6db293d006e3e583ef07e20f943e9801b18b22fbc5bb812f15dd142e2e38bde825f1d7c0978bba89cf170c61c44d59ce63bbc776816d1c89134e26984e688eb11d401944d3896a50e200dc42d0035132e24684871f010dc61b883fd1475010e0218eb688cf09040ff44119d7a0e1c73a43ed8b7e4c4a1ebc6e90821006605780188797182c1eb43bb87e61692121d13b04850dc61fb872a84631b3431c420787e2081a04dc09b04610496285812486df095446b434981ba1fea1a0c3ed11550c7e25a94ca851b1bdc146406f8c3601ba178c37106910036344800c857b01442f6428f8bd60c7a12dc4bb0775001e01d8006841f0fcc28d41f78dc2132a0dfc76d06dd00563ad801483671eac14741ad8f5615720cdc0090ab504b6360850c80373ec400d810594fe029e2e18a7c803710a400d4027965e170c596401b8e0e006c380819a8037041405384d3004e24a408280a701c601442c8858f01061e7c3cd8781012217bc0ce801b083607242b08569025a12cc82c91210a0a1acc3a9902d04de0af440e87dd03ee15fa053c105033a06ca013c105033a006c3838027033613e40d640278f961c1c08284a30f3e45bc940885d09ba1e6c7de878109aa0eec07685ef033a006c7cf83d50836029ca7a81c909f202440648561025a0214019829107de0fc401381bf1a62346c38486aa837f466437386ab1ae235946ba85fd0eb106ce00d81ac83371f643c285f108361f1a082c1050036066c2f7841b07de534a082c1e1020906b620d80a68347099c0ff4191837e275a082c01b0345029e0e28567039502663ab8764807331141a08c46803704140dc801b0f0a521200dc7070fb204140dc87950b221e7c2c78789035a06ec028819702f2243c00d82f12625006e0bb8179032e1c1c08281b3035a065404c81b9037601441ea85ff01d2091429c80c909e645bc262857d0a8e119c01c91990dce1aac053801a807309140cb819507aa096c10793ff007222f409d91990dce1aac1e588e30d2217f4830872f01ae37ca082c19102f2106c082424f91b2093a082c105078f42d42f78506820b106c2f784a30e0e401c99c81cd216a253c095856b0ac216743cf916f020a4c4a1b3c1970771041608285250966020c2878fcd0d661ac43a983c7205a09bc1b393268d5747fc18786aa92c747e40fc935a8d572c4459b94ef16390bc68e491db0d560bc24b0cdd92666385233ac0b52625135e25994010a090f2e1e58f44881b124433a40a7881a17f40eb872f104e396440591c3014e373a118c2f71ff9006e7378ec31c7e3b1c118801a882f105c26b8c0d07ee2f7226bc41716a1103672d8f611bf23d642068e8885fb112c00282fd05f2135a4aed02f206604524adc149027a)) (q (ReplayFast.packedGroup 6 0x5f403d82fd09ea147c05b810d017a048625b87ab0dbe07dc361811d05161fa2086c34702360ddc1318082817b108c25b81790a3e00c427a85cb03560434185817d02ca1444264845f023a4f3427487e90d5e0c2411c82d7013e3144577906d11fa3eac3f282ef1f461e9205bc2fd0992021c02785b309721f640d587ab016e12c43cc87930236227205bc08705fa132403d804f030205e427885b309720c7c1bd84d90fb212dc27a87ab0d8609c428f85cb0356043418581650a2251748b480bd052a118408d82d7013e314453186ed016d02f6138830b2286172c54480bd0d92250a05ec69714c602de46e8a6e809f021c0c0817902fa01ec26482fd0f564a0405a819309ba0dec018891f009e448c3ec920b23ba4dca027c4dd032602d494080f10616131428885cb09ea13c48e6828b03ea07e49b983370fd2191c027865d048a04c421180b70082027c28d40b78276393c26a893d06ae132c303906101a238ca04fc93f1285021e0bc813700f602dc25b84c905fa1eac28f8525010e4f3c38d854122461f6439e87510e8a01d43d3843907ea027c27486b50d5e143c1e4855a813f198c9a191c5234e19ec1bb937b1f9a42b40ff822905761ed434f89011172236c62886c91131021e03d85250a3e04dc0d580b702f205f40b284b70a22132417e85cb0b6613d4278809f09d20dec35786c50dbe04849eb8875021a21bc3d5843907ea1f642ad81f303f61ccc8b48377023a04e4937841505ae0b343df88fd1f561f9417788851286095c043829d09261f8c3f8909b109e0c5414d82770179021e44287bf12061f9c043815110e10bbe5318aef0a5a3e8c5b1409f89e213d42d985cb00f6149428f8137016e12dc28882fd0f56136436181ab02fa2514138817902ca132421c809f0fb2105414584b9063e455414ec3f5053a06fc49f82ef146e2fcc1e08c4e85df1ba417788dd17d50bbe374888511ba2a9a14ec81f177d0a066fd8dd1070e37c20dfcc5118b21bb446e8bee82a305446fb829f1e2d054614e82991bd904de03d817905fa02cc0c984dd02a215043ec813703ea132428f828100ea253a09bc51f0992448c3a887d90a8205e403a920b037e04dc0b142bb8ba224f41ee8a2a837f1fcca2a894e82a301ec17e92810f5613d428f837b239a0a2c0a8415d82ba03740688e2c82bb3b3c0698e1e82a305e405984c9129e048603a87d8816f05f482a93cd016a0d74142849d03560b04292950b0236157203dcfb905fa12f4351807b034a069c2dd85bd02064a0442e80ed09ea13dc27887450102129432c80b708661ff205bc5bd0b76172c0d381a509920bf43d580b70c7e153439e87fd23c60eac210864924d203345448a29087a2a1c7a68a3f061e1c0205bc5bd0a9615343a8873d0b76172c0d387ab015a114493282b100661abc26081ff075644ec87783f5151206fc3df407b82ba0bf4351817d026212f415d84f709f203a427985410b6e20b41f3853921f61cf423f807b08660bbc18e920b117a02dc41780cd1ee23c247cb8f8b1c0e09640a4803d088501ee145871b08720c040f98649024201ec05b83ab105e05448ec877c82430b3438d82970bda064c43281210fde43d2090c35b0c0e3ad47248f0d02423be21adce691ebe3c24796814301ba0d6c00342bb82ba0bf4351817d06e6477c3ff843301020dec15d807b0b0a0d1c382828b06ee07cc18442bb897a1eac18e82850d4e07cc32d811d03560aec36186fd04811a9e14284bd0f564f1c08e81ab056a0aec0ff86c30ea213d42db437382ba0bf40be843906e6219403d443d882e10f45444497861e2cda21ec76106e224145db437b897a150425c85b308790dce0ae843905fa05f425e84c90bda4a0442e84a506f6125c2a085b71f9a143c39e86a70dfa499489283730bf2112435590f50bfa0dc44868f0a889317e42fe8ef286e7200487a851b0d920dca1bdc2fd02fa057421c85ed250212f43d585b309ea13c48b2837b089212e40fd87d922d244ea2f6c1ab23c60b021bdc15d05fa13d48b284f10b66172c0c084bd09921eac940885d03260ac422484a506f612e432e82850d861b1487a83738d2e201428587b883df1d243468b5882bb0bf4351817d026213243fd8415016e0dcc27b80e909e6057417d8541105a0f9c21081ef0bda20be54487ef8ba229ea2f6c5ed0c0e20ba2f6cf091ee2381c7cb8e991f223d044ad85ed006e1fba1b9c4c9082a1c1425e8373279e150428784230516125c4b3847c86e7108c21082fd09e2172c3fd84c9082a1c140be807b07ea1f6487a8869013e0a0437291151fc21cac1bb834706e521a60b2830304e221a2494c64f1bc121a635586e9103e171c46e8bde908b0534422481f959e21a45cf40b781da02da03dc6a300f6047442e81aa8ff70bf425e87fb09ee03a42db83e708421ff690587d88ff70bf425e87ab0dba0c7438282830d860c0c36287fb0ffa16cc27882bf8f5610843ec8313057e3f840d5836922d11ff6210820e8ff71c1418e8283060612f43d584c909424a0442e84971f9a172c2d98449097208e41fa850b21ea1efe40287bc8dbb132420a469f8d2e1efa285c8fd12521f94903850a8b0b1d9c8ef436f9dc2181c7b9408790ea18347188f791ece3d246ff848706de052404390b88aeb052400544a1863a0a0c160881f2965) (ReplayFast.packedGroup 6 0x2ae00380f3016a06ac09080ab0e3604140bb9259084602bc2199143016a131414b81cd0966147c27984f908a604e408d80b7017a34b476e8f091cf23c04156855902763ad205ec60702e2381a055c007021a03cc09080f1016a06ac07f9143098a17d427b84f10fa213b427a8175036e147c22980bd0fb204c4229813912260cac37184c5052e02ac303894b0d860a14174803308ae47d2055c0ab02a24ccc70f817182e2458a0a8cdfb1c060e146e8413b86aa16c2055c0ab01af37949998e1e8157035c0e98825104e424c0558dc9060e3742098c78902720a5ca2e920b022a45a47ed91990262181c09d93331c46386c3278e10827737544948de8826304dc09880d781ae03446e441318262074a09bd0e31dfd04c64138829212621840558dfb1c120a0412c83a2824302d40d580ff0dc6415c82a885301d20a2414284e9087200cc3e8814508824dea08ac7390e821e9a086c00729c103ce003931281d306ac07f85ec816f02dc2e783d90b9903661fd88ea817b064c3349000816f2fd41ec85ce8163149428f8074815f112440040ad893a13a2027c891009e3b3203dc8111122181c79f82d51c69013e3028ece800f001ca56804f05fa1f6400381a5260612f403d815910ca040a03dc54b0a9a1d143a884bd034a069c09385cb0eb213249058663015a44b405980af006602dc38281ad0d8a1b7c05e84c10236080417a8a650cc2036421c805d061602c403d8805022a40cc46240d987ea02c43df89011162036482183db17d503668218aea817b040c18d926e816f10543f08438815b482c2a5854d0ea206940d38759099202b420a843900ba03ac13580b7066e0ad426040ad897a1eac38281b3015a1a1c33d882108fa46740d040ad83661eac37280ad056200cc260942924de040a003c04f000e108402e8179024e16cc0c0817d0eb20bf4210843309921eac3ec88650f2e1e743a9834f03fa07ec05b88130b0502de0f780b707b229ca05bc37107b203a203dca6307f229ba003c04f000e44b40bc8759099201ea058c10d146d01ee4ba8a28800f013c0bc875909920bf4003842300ba02f43ec807b063a0c9405880b7215902c6a9180b0816f0c743c8407b8846017409385b502f2172c3ac87ab00f602dc0908759024e172c211805d016e0cac81b813101b102de079830b016e04c637e82ad178d02de36480b6817b013c00381270b6616d40c084c905fa1eac05e831d0dca160c175828b26fa12e423784612a46238a090c6d3021b0f6c53940f38da60dc41ed80e98e462c3a05ec04f000e108c05e90f481b3090434885130706299a05ec1791272017205bc9430a2620c203dc51b155101764bf86050c0e3bc2003c04f024e05e42da81810b961d6426482fd0f5610e400387d9017a1c1441086ab00ba01ec0d580f3023602c6415872b042a086c25c808308aa11bc254407b8e0a0fd40b28193233a247c1ba837926fa11dc7f0833928ba1194181866304e201ec05880b711960f6c5f1869b17d902de7d583c517e502c6a24918711fa4ee45f6407b8d920fd451b9187110a144c570405d8f56049c2da87051042238a01bc71515dd001e02787590992001c2e387c6800f0bf4027812702f2001c9eb807b017a00dc355811b001210e40c980f30e0a0b342d985b50f560a5c1608283042e08441b486c3010612e43a9846f0f261dfc15f90f5021a021a01bc0bd00f605e400393d70326013c09385b30b6a05f426487ab016e238c38282cd0eb2049c14b82c109420dfc993850122d200dc3c9805c806f021c0869237006e181c4aa8605082100de42488bd01b202c401b80e91d7e3b6c1c38e76821b212445e810d0c0e255430284111219043606c81270b9602c401b80e912761c2c76740e99122228438590ed090e3e3a05bc2fd0d5502c670286091bc9021e43c8f070c0a3c2a003c43907ea013c09381790b6616d40c081650b961d6426482fd0356001c8ce845d0dca01e436790ad129e160c9be8271051612e423b87bf010e06fc5314007835610e4027812702f216d426487ab000e213446f4007809e049c0d5843902f216d426487ab000e2134158405d8f32099c8df4007835602c414b804f024e01ec3c484390b6a132417e87ab26ee02f414186c3036a1b140b18007046e1dfc2809118800f10e40da82cd07ea049c02e850105f622f435590f50276049c2e587bf120222bc003866308c6221408a8e4f0a2e145487686090491001e374816304de2124041847f000e145c28980b710f2045446a8129101d001e09d818b02261c4406e887f000e3c8202ec13b059a049c2e587590a120c0c232933f0452017407487c510f2224412b82ec81d331445f28b9b07b2302a05ec43902f21b7205bc70b0cee2532043c6c90a1501ee17e87d8809f0bf403d804f1f7606940d3854d0166021c0ac811d074e147c0414087a49a069c7dd84dd0e8a1cf4a4c84c90fb21e9ca5684f5035a4dcc4a7404f80f60bf43d58179009e13dc07484f30a82448c87d851f09f21f6439e87510e8a450c14580750f4e4c6436f8087011a0bec21c4087834647d2027c0870866021c0be807b096e0bf402781ab016e4f3c2a091230fb21d4490584b1094a09ac08d80bd0dbe048433d84e90d6e1c148e28466817b1d143a8868f202e4f3418d87e8816f013c0d5808701e2)))) (q (q (q (ReplayFast.packedGroup 6 0xf5a027c07b009e001c41d81ab01fe01043e8887723fe4c4c2628be907b6311c04983f91769024e71793331bf9024626c843e80f7013c0b2800700821f4498980bd0966522c185911b0a2201ea027c09302ca001c41d8193009e01042fa81730cea0244989803907561a6408989368123001c33a91ff01222fa204fc09f07ba42ba04fcb6107b62b1204dcbe915d2024613a8074811b1f4c01c408b94da0f64528404f90760594003851100821f44027931301620c2c03dcc331852311c82d8c430b4e1ba42bd4075a0b62fa45b8801300e71d7c19e87ea809f1f4c2918c45184218e40ef8bc50b8a2eb2020c179006f001c53f401397d20f645b8400b828205347384007800e00dc92c81a4800f00dc003800b0026108c0e48104802700dc0d3800b024e03b40d28013012213cc27c8041039210e405880cb02b201cc8ce82830602097c21385290fb221943cb910d047e00b408e40418016108401b81a70026001c02786891662004c005812709de13e42798037034e024438d81a5000e03cc26284db016a148c28f87d9008202dc09880d7239a026c03a860701ba3dc47538e9907fe3d0203acf091cf23c0477c8559262d013e09384f9012203b43aa80cb05f2049c09891cd2625004e01b800b000e004a01dc03d20c1004e0e380a6801700dc0d380070bea002c0e285c909ee03142808503007619d40d394150866038c00987d9011a0cdc3c4826b010e517432e83cd009e18143038e9b1cea203476c404f810e01743ac804f00ea18245f683b71d39004e21981a50e0e522436d83330e42004c41b91bd1fb6196c01893091fea43fc9aa4013810e19748cc80750c0a181c8018ed907063af477e883f0f16004a03ac087009e182409b404f9f1e3cfc32791988077002c00380370bea071427b85030a0217240d2843902b2013c02e8759034e038c98980b500761f64432879d0f2e1e8403a90ff0cb20dac89d811d23fe009c080829905a634d201dd48904da04ba005c0070bea00dc0d381c3080e002c3ac84210846013c44980f3016a01ec055885f01761f6404591bd1ffe1cac043809f0c0a3b64758803b06aa211205dc4ff096617d4a4488e9071a2072055c4b3009e1d643fc85090dee022c8de824104860984043809f0c0a3bf473a8ed91d62156414c83551581027e7818edb1d661c2c1aa85f08117010c013407b8c1202ec3038ea5011638d2021c04f00f618243028e1f05aa3afa005c00701e6147c2918037034e17d4a8c84f509da13c420381c308060fd40d2842108461f640058041816a136c076811b0106010413383770ea2185c272400b8a461f6428f80b509b6131427a84ed09e2172c04f800b027247fc01387151daa3b147728ee304aa0c34154400b8f12136c26280ed0a22020c12280410d061fcc133800b1daa3b147748e171dca3b8c0a680d30551002e856869f12061f9c306800b0156010c73785591d9502ae06980d11c1d002e20c80d11d5a383c7358ea9029a002a04fc5230fb2147c05a84f109ea13b4303815d013e04e40e991ff104a426c38a8ea1232238c204fc4db01da020c12280410fe6099c04f803b015603447b38f3b1c6215d474940d1853211b2055cf531eae1b64743409f9cfe3c8c78883ff1d3d010626e8115239a025414a81f904dd00de01b81ab24b200dc02080f30156001c04f81ab024e149428f80b10866148c3ec80d101fe041439a87e90239027e01b81ab008203cc003809e81af3d7c3038ed0813f131404f87550bfa17e40dc80d6813f027c08680ff098a05149998e210c0e38da01bc041006e02ac0038193024e03cc8ff84dd01661c6c291851f01621f6403a81210276170c1ed83c317cd04ee3f48132824302bc38d8163013e048201bc1b5006d04c66dc86071a5900de02080f3024e148c3ec851f084202ac00381930166058c0418113006e027e0bb80a6806f108c8ff871b014e101c01380b7006e027c18786071ebd044e7da8ae50e8e0eb204fc0b7006e0c3c7684041800e17d40dd81b702e61f4407980ab0082027c8ed91e509d61af49b0863a813f52440d585f509e247fc058851f0a4a131408987d90866034404f41138226181c6ff93331c61044e6ed93331c2d027e3c484c5013d034608d84b10106098c395409f813e047403e81390fd2044c068896101ae04c4999829f1c1d04c66e68de11ba60e14242855904a2226a068c60701a24ccc14f8e268227495c10f939881a337246e8815101a20c1c57e409f813e181c70c93331bb9027e71993331c05010625985f5037606dc0ba87d11076172c0c980b300821d6402e91ff013e10cc0b1811302421d9c48b870508ca3fe4238846f0d5e466448f8309215a08a45f24121810611841348027215a0ff41fd8b9e822712cc37b948906661254284409f8eb2013c21c829902261f6443283af0f421e7403a90ff044e027c75986051d61044e25986f7291204bc38c850904da13ec1d486790cae492404f81130c0a3aca04fc6090c0e3caa020c0b3032612cc2fa81b70fa220ec2e5851109e213d4291851f250247fc058830b0fb210cc090878902c60dbc258808308c222ec24d826304d21974020841d0712027c5d241218866058c04182690e2902c6291843901621f62086cde70c0e381a074c3dd0d1902ae00380ab23364c4a05ec0e90871) (ReplayFast.packedGroup 6 0x6c3ea809f0946050c072403b800204fc01d40e5801e027c25187d500362c0c2ca815501ca0fb20a1c15b0b290396002844b01f2065c433810a813f1f5400780050896249c00d8b0307d9006e2c5801a810b050c0a48cc880f31e8c007c005089618d431987d5001e00fc0428079013e039417289272512275c25c931281cb1d3c03e826706ee503a04fc079032a021203cc085001e00fc3ea800508961aa404f80e525120b9489584a500d601e41dc80770385039604f8085001e00fc3ea800508961aa40729288813f0214007803f0faa1d3c04f837925264bac4b9801714a1027e042800f0faa00fc002844b0d52027c072c2e52256129403c8366813f0014225892703710216007803f0faa1d3c0da82e500d6099c0428377039e0694042c7d5001e00fc0da82e52256001422586a900f212941dc8085033e003c01f81b505ca099c3c4809f007e0b9413382d90f12181c66a8d811a8a35b41ac8882810b001422586a9036a1f54007912b007e0b9403c84a50772067c007803f036a0b9416c8084807700ec002409f998234744408d10810b003c01f82610faa1ac435d83e50f96106c1808186801f003c0ac81810592003c9598005089618bc0cf87a1028a10cc0428d11247a483457540858c6218d4007819f0d761d3c1e887d50f4205140dd925b0232021495990bd037e41ac002844b013e05d407283a1048d0396002844b26560004958803d01ca41820ddc7d5001e06eca7e81cfa02a070e3e59297000d06fe002862f1a3e363c69d8d950c0e4bc20a2c6bb033e4acc35493bc81ef0a646a4409f8756027a067d06b2625003e0028189037606fc3d081451a523304697848b01ee01dc98782bd1906344c65292b1049a033c00740f7800a34a42458789252e337405280f71a4905d63038dba828b10cc0c481bb037e00043d08005007a05d41d8930f09564a5c02680a5028a41820dfc4290349061e397818683771f54002844b124e4a240dcc9d707d906d683581b3800a112c49381ad8faa4c4a0d1c00508961aa431a826522b506061d5940e828b051400240e581ca06020c4d2d325c5061e3c480051b3633348558d02830334a40a08cdc809b01340258ce082eb4c3c95741718e0a180204ac2b1012905be2c9800682c701b4035881a827f058c68e813f19b9058e09e814919c9044e247811282bb12b41298294829b05240a641538f563fb20a6c13f029a39da0a8ced7070e3aea0a2c481091636aa09dca3f15120ff41fd8a54827320cc0c38032826f1bc41714135883a2c72090c76b0eee0482099c1590d3904c639b873d0aed04863b98bd4822b146424781148017052c0054115891212447c64113890a122c7c4410d8b22163c041410991e239c201ac6e3006904062c082b681f71d6c15b40f3892e2bca075c66717d902ee33580ba81c718a437790e081c330ec0ef8bb281bb1b341878273054d03660e681330395035e3ab878c81a7054c08440d18eae2fc205fc6e70cd6515c328822908ca04d205ec21d178d011619d8044817753644438230816f18ac29f909c8163221c38640aba86208a41c7409b8dfa4fea049c189039e15e2046c66b1111022e36487570dd21d9492288f511e622e4452866b11a615543c6407b838a13dc0e4407588064522030c6431f5a0362020c5c7004f009c607402b872a00ac48f403f8e761d0c3d340378b8e26ea013c5811835004e07582af0c7d001e0098007000a112c2ee8027006e005c0d288d72626249c43380a50856091c08c8011013e363c68f8d8b19ce0c6468040378f6e17d46c988d70115009e00385dd0026001422588ab004e005c0d288d72626219c21581190e2a47fa013c7b70bea34ac3038db6802716fc003c013006e132400381a524b21a2408240078026001c0bb8a7e802700dc0098007007e51a4013403f802600dc00381a5034e01040308f7f1dd6052c01f8351023629fc0eb882910c201d498980b300721e241d587d31ed20e94122825524b2020c7a5867d0ecd01d601b9468807f00dc0308eeb1efe004c7518041034a001c03a9469202a4c4c01f807a80eb052c6c893d71d2a03ec54f8a8d14da28bc52881d70ebe154c13a882502de47a2030c0370026010400394690115010601b801328d2029a009c0410026001c013401380ea0d4401b8007011a004c7bf8eeb0fb2052c3c483ab1ed2075c4148861112e0e9403085868027001c0098041011747fc1ed8be880eb001c0098165013500fe383852307963df2009c013011602d40d5811b0dc602d48e4851f0a4a114c04182170685009e6148c470ba630ca009c03f02e60a5c0208165006e001c04584c5016a450c0d5811d0272004c384802704f601d2009c0131dd605c4700408b80824c4a01fc0410056038401f9313016a1b8c27e81ab003203fc019403f80821edc01b80072626450c01f841501163dd2027c66f06c100de0278007034a069c01b87ad099241bc8f985f524b2100c8348fd1106645241e78185038a1cfc19c87470ea212ec35b80bf233a14043099107004e04741b2919900fa10e419b87d3188a311c5da8b71187e0e641fe8310806f013c0d381a5000e00dc92c80930cfa4c4c05a8c4723fe2fa440c802680f7311c05585c90e5e01ea055c3f5080e01ea053c675034d024e2f4803680f7027c2b4860b0e52)) (q (ReplayFast.packedGroup 6 0x3c2df8011000a112ca449312801f005400d800f0b7e004400088d723fe10dc2178d731b2a00ec07b40158b7e0044000800508960752007c5bf00220004007800508961d3c31786352626235c49380f90696486c0ce82e125d62dc42e18b6e802307b4000c00f000a112c31786310c6a0054000806b00aa015c0b1801118e634bc5038a0f216e08842e3868513810046000801f0002003c0b1805319e6014465e813d00aa015c2b58011008e001401e8803193a0e448304001802a003c002844b0c5e1aa431a803f002e249c2518685258a000489f859d0096456c0b08d2f10c642dc93b8b728003005c002844b10ce1a1401f8927094603e42628015001e1aa431a8001227e1674331915b02c20554431810b032e4baca4482ca800300040078005227e1674025815519b233cc5fb816d1b7a158c6d7404b801e454201fc0050896005c01f9489003500fe01f8015000a00f43178d2f1b7600040ba848b029630fc4ea85bf11ae47fc853862f0c6a091410282211a9100fe0078005089618bc318868b2912005e1f68015802e005401f86b100ae1ae4028860f0a1d00fe007816300ae014c16d89cb03b2007e010801f001e18bc29a89ef0cce277a00bd091002b005430d80150bee001401e844b0d621aa4318863304fa4aec00b922309320e6c2c68011024a00fc6978d2719ba006c266851900961c9c1988323111e039c16287f1099e04fa01fc0050896049400892bb007a1ac4354803f00361c9c198832303b6039c162804d099e04fc853403f800a112c95d8db519e61334a274017a56a184400ac7d70bee003c00287430e9a18bc318868b002a00fc30a8077014a13cc2a78577029e006c2938d2f1b760914000848b0296005a03bc03f0c2a001422586a92442003c318862f0d16006c03b403f801e18c4317868b0bee00142258927257600fc232801b1a5e36d400084cd182a305c60c89b918361d5c3b686e70ca222d445c88ad11ce410c41c944c807f003c318862f0d1617dc00d800508964aec6978db51b5e0004266843b089a21ec4468114802b003c318862f0d1617dc0028189007e006c6dd80150c2a36f403c8daf00ee10ec2aa84c524b901e6002848b000202942a7909880ef36f435c874d0b6e36ec3a185731b5e155460785c5184d005600786310c5e1a2c00d8cd9007e00042fb80050896249c3118db50b96133460a8c1b18320b3c00a808880c703c425184ce80771d3c31786350076089201fcd2f0037003c317863124a6006a01dc1a306f1006e007862f0c622e3a00bc005007a36ec65e8049201d003e002844b0d52003c00b806d00ce00ec30f803f0036005c01d800f0c3e018a037c92d2146171c4de403f8076027c00b403b802e003c01d803f00c7063c8358190807f0014225803b002e1ae435484e9006d00ee00b82db00ae014c0078619007500de01b89d6807702844e5401b8fa60ee200bc0170b7e031c007861d03c2041200bc0170d52003c06380ef0f12001422586b10d761d3c01d85dd003600fc172912b05b21294130826707720ddc0cc92eb03c210943e5830103de361c6b18d7911a2333201dc0c70c42003a00dc435001d005e217800f800a00f43a7862f0c6a003c00d808500f21e7c00b806d00a6011c02a805700d2004409f80770ad601ec1bb918120ea0a5c01d806f0c3613144728063192900ee04280790e9e006c03d837720ea0a5c31786352302003c3cf801700aa01dc02b856b008e014c028803b015101ee00d808500f2003c3cf801700aa01dc02b856b000a00f40238053002204fc3f6880b29fa015c02a80530e9e18bc318895f023e4bac4b4897712f6043c5a78d851b2a194c66c40178d52003c00b87d5010a001422585bf018e128c078806f0e4a0ee40c98867048e108c03d8104818f16fc0d9407780ee09641268d4c80ef36141258d5e802f01e4042895f0e9e047c00d80c7034a1aec007806f118e17743cf84c5000a112c07c8077002204fc42590bd009a033c00b890e819f001469d86371b29031e042801b0faa001422589270b7e235c2a4409f80a20492042c01b0e9e027c03c808506f20ddc002844b0c5e18d4342886702320884035842a810b027c317863501ea0014225809f01f202140c9906b001e249c30d801b0d521aec16191ff01ca01e4042809f000a112c49380f901da003c00d8867048e1e7c0c9906b0e76093c30d863127e646649a8826f045210e43e583f5018e230424680ce810b027c3178635010a03d63428224810b001422580790e76003c3cf824f00361e240428cc11a3a232468f40858036027c03c800508961cec007879f049e1f2c063843907ea4bac493861b01f203b42628789007a18c431a86330002021443381a500ee050c1148055006616fc07a919920961dcc37688c11202123445c86ff0caa24448eb8cc882870014225873b049e09bc0268b710bfa25bc0008789000a00f431886330b7e005c08685f52446360c2b58910819f00ec0258049035e4a6a04fc7d5013e003c3e991c71f9e3ec4989409f80361aa400787a30faa1e7c002844b0e9e18d404f814306ee033c8ad806b07d9033e43e8193019d050e04f87d529fa0fb204fc00f00361e8c3ea874f0c5e0de404f90d707d9027e00d800f0d52027a072d20d1a21027e0d586bb05864674092401b801e) (ReplayFast.packedGroup 6 0x457c4ac40439242014402981e1038a05e403740258f9a002c2a385cb07ea109420d84231242100c0de8407034e009405a89f50086077c4c885c71309010e4d485c7134100963ab805500a200943b587bd11fa3eac3f280471352254448d8042808f077c4118932804b26cc4b2899f128e0cfc36b80c8804317a4490400b8a8e002c01087d50b9641b447f88a5120222bc45c87730c9a186430885f700ae0154023805100a601ac03680250e0e1b2434985d913de1d5ca8a9457289a19aca05814d0f1a0c2c1a4817100b612144ab890b0986023a02dc757114a1dcc335878d289a1bb4045855107020d4c2ac805b1cf500962a380250b8a17543eb89fe804b00944958aff1239009602b805127a900863e789f480171f5c3ea854700ae01444f386fb001617543fc8a050b8a271a005c54700421dac005402180ae01442ea87f9140617144e1400b8a8e18642fb85cb00d2019c02b805500420094028805300d601b43ab815d07de177c23481a10ff21bf432e91f50a12058c33186c1120223fca0188af114a116c15c845d15c60db406b878f0226478c00589eb00a2227c02386e90b46050448390a709a24d2a0aec5cb00ae015402885d50bbe1fe437e865d0cc6058c47f88a502ba24520b1d4d712550576a95898f0b8a26120aac3f12879054e0e389228297014402981e30d4105163af8948824b069ca8e81aa818304943eb80c0824b0494340815522de4e343cf916e824b45bc42a856129ba04948ae9312824b43648b7871f0e961cf48b790490dfa50cc35184b30dbe143c01f82f7024903068b784a7209209843c386fd107a162c813858d22da149c2cd80830a0a141c5e186ad01820b9c8de873d0c9504e67b48f650c063b5206cc39502b903261ed813e817f2c640918b16815f0024272803c802b1f3c01c840b0f9a0054a42874505e6139a00ac40b0be6520c3d780af019204e436480150daa01f40f080d8802b17cc20587af2906051406494850ed21d1c3e587cf0f9a10cc216843706421cd40e580d924b2059403f86a306f22d347f4939904e200545bc80bf16e905160649059060a23dc21b807f01b104e605781390816520c5f685f3290a1da40a280bf8d921b9c3ab866b017e22dc45c88cd11ce48520a2c40b290a1d143e585c315be2ff2057c0af0289051e90390f901f5051620594850e8a170c56f8b2c815f102ca4280af0e8a170c56f8bb2815f102ca428769290604e40a280af17da02c633594d91172239c36480d70c0a02c2057c7af123217cc20583f703c202ba0a2c7af123217cc20587cb027207845f883f7015d050e1ed8aba80c30cfc3bb806080f31ea4204823d05060c7403c87030585050612a82590e1d04fe1b187b0825b0f841a289308143190434780a080670fac019905708464952019c3eb016a1b8c09e8287234204b409f817f0d2a00ca09fd05708463f0a09ec34d02f643ca058c6eb0cd602c4a6c41258dfa412401f90470475042e12e810a82231b5c0598843054502de02990dc807300e45f480b7027a311a05bc0b7165e29fc01c8be9176a413c47e87e502ee18f47e88b711f462ba205bca7f007229c45f44039876a050c5b8814518862ed405b8c4700721ba440b8ae90222450c0a09312822302dc623814518862ed43ef88fd1f561ba41da8039102e2ba4480814316e22cbc13d88b3022230fc43985ab028230ca088c0b7188e05146218bb50fbe240445c86e9076a00e440b8ae902862dc48a780bd0cc64e2a05bca7f0f9605146218125027e30cc05b8110828b4e443e987b3076a00e20a1c3d90286311c82d920711da1c4c5da41438f9a310c1a88a7f067a416c28683d90f9604943f580b7027e30ca0a0c9d707560fbc1be819b041e17a453f40778f0201da09fc1790bd6102c838412584ea09eca988ae88223416c092801516e102de0b38169016e04945b840b7988a1d5c5da833f0ee2416c4e889d526d20f64155839911e623b45978857114a51ec1af80fb1852051c088853d016e202431687da824b42846228757176a0cfc82d942f186604fc574812504ea0f6c62087b10fd61b9c47a88f30e62452a09fc3ef03c2102c8a180b5165e54246228bb5212a520c620413d94fe04e61599242824b04945f48139188e1e0c92141398e0e4e7a092c3b500720f7c53f41238dce023208fc63d14e904561fe87772941043e304871081cf0d1c073410ba37a196a083c75f1f460f748bc40b38dae1ec204ec5210d6e1abca0d92210166497c81385df013903e614487dc81ef04147dd801081eb05048e040f18eba312a077c17727cd017e38a805e81db53040e440e784220dda072c7630cf61b84889407582ee1a241f284031fa201d4a3a40e19756077c5ef40d387ca1004837911d24aa05ec0bf847507a5033e3b89172818f03845f340a98cc619ac54c401b8036315a000c00102a5029600080d28027000400940a180022142048c001012102560008094813f00041e140898002104a042c0010c7d01ee000839680f3000409140778002103a039c00122fd0136000836480970004083403f80021b0a01ec0010ea500ee3ab8c5a806f495409c401f90da4f1a00dcbbb0d662fba00bca3514d100561ec8072802325ac53f400f8e8e230a002c6d7045d00060078011000200142258037032203e40c7906a801f))) (q (q (ReplayFast.packedGroup 6 0x1ea40104023804618241c140c188f603049bf4107816a041a069ca7101a501d60f08074821b0fe41df40ef802a2962024c1e301dd000e024800280f71e6c03d410b82160f741ec8acc8217050c5a941078dc6011c056911a81cb1d245ac40e1816a0b043128533093a014a06dd093117d024625b87ab225a4f3407c8090806f061401b404f8d8e013a063c5230db617bc146925f20c500960128e350c12387a061c29302fe0f3a03cc6e100f102f61429412815750940d340979f0a182477a408f826213c40b540578bea15bc33f4027821a015200ec01d183a005453a401d94ea009c60d801d01862c92013c7d52626007459285a914e9007601386c900ae306c00e8b67012e031a00ec0ab00ae306c01386c9003a198c16686e907561f5406d8bdf07f600140328add07aa02f460a837d0c4e1d745d586c900ca0f543bb904f067e457c47f909d02ca4c4c29d808f0b79036e09691bd0135015e013801d0cc619bc60a8057229e2b7440c811f17bd015e00e80270cde30543b586c90cc602ac3748b6701b6057404b926b15ba2f7c47f82870f5a216c5d5813d06760e641c5822900ae47b4a288737267e197a02bc6e10426015a00ecbab003a2f7c13d83fb01c202ac01386e90eee077c827915f1f8e306c48083d5075622bc11886c901ca2b744ae8201017a0c2c4988c150ea221cc18985ab0119007607080ab004e1c1c1f0834517561ddc827890111fe22bc1188add003a30549d38393183604b410080e5804e1b243bf877707fa413c4ae8901061e22c456e904301ca3052070c02716ce2eac18b904f183623f43f29369018f03845ef40ab982e031c0558bdf004e305c3358c1b01c301840d640db87fa2eaa055c0270d92305c37483fb012e00145b38add01b6198c33280aa81b7305c063c8151755009e01387d71831009e60c87d318361d5c01c8027182e306453a87cd183a031c60785d120da23f43f281e102ae0f541f880b315b9031ea5893128157453c60a4027983202ac3e68c1d004e29d43e98c1b01862eac0ef8bdf02ee100c1f2814b23e611e425740c39756077c5388bde804f030c3e98c1b16ce1f5c01c80270b8602340638add1756077c5ef8fd314e9031e7d188f3114a03ec5d540ab98321f4c53a80ab01871f3460e40ab983618f407040a7959e077c578408d818e02342a18a7c811b05a45968ae704e61b5c0538c3b021630e4375830f02ce2dbc1ee8fa31112023447a86630ce619c461b8841115e4fac38880db17663e8c4768f9d11e6216c0b48b2d0ee20cec1cc904f020e30f406180aa82172b9c085816716dd042e0b48b2d1f4623b47ce8bb3209e1f3461e40a795ce029c0b386d70f92042c61e40a798721f540b380a682d30f949ca8a7c82cf0d148348a7c814f1b243e58c3d014e2f9c085ca7d16de1d7c20183e51f824e545738bb3165a0f7408a40c797ce042c61e80c70faa029a085c01514f902de05b8032814f29f4085840717662cb43bb833f1032457c8d18ae702ca0f540f080a6821729f41da8bb3018e1b445b783ab0216059c57383db0fa61fda0b3c20714f9042e1da80c717661b445b783ab067e0fe43bb8b2d0de2413c8d1890107aa211c45781e10fa610e461c830b02161b2438790290cc608b404d8c3682c71764060415d8eb61dac4c440c188f60302057d2ff01be1c42005c00b015d00ce005803281f3002c07c40d38016034a01bc00b006d018e005806282af002c0b7410d80160432015c00b0055001e005800682a7002c29b415180164fa20a6c00b123d052e0058832813f002c04f414180161b2a089c00b0a4d042600583e28207002c10640d78016107a064c00b03b902de00583ba8143002c2bf408f8016066a045c00b0aad020e005852e80df002c2a0406d80161472035c00b041d01a600584fc80c3002c264405b801612e202bc00b09050156005846a80a7002c22940518016113a023c00b0861010e0059000807f002c04140258c0e181470e4023804624240a84023821239ca010c6f5007d002e0218021004a1dd4011800b0a22015402880471242101c17f830b0d921ba44a040478086015c0f68047080e177c803404380862482023c057001614ac495404380ae07b4010805100a6016c2ef814b038e0594023805703da177c80383f500a2014c0e3816500b6002c290802500421f042e28953134222cc4c24025804a248c02b85df004a016c4d2802300ae07b40108043200e0594203898d00c2255a011c05703da009401085cb0046174c021892302ca05dc80389a5080e26348af89568047172c02b81ed004201440298023124a016c0e3900702ca101c02340238b96008c02bc06700ae273a033c5c30071015e0288053124207840bc85e9038d009600580251f620642021c05100a6054a012c61b0c2a02da011c14b124100864fa805700a21f3c1d9801502ae00e2005c547004a002c3e585f3125d002e2a3800b00861f64010819100d2008c035806d0f5644b425b892111f605e4a3180670b2a1cf43a88745083610843d385af020624c411080a10dbe1382010c02100dd019e0f0817929e9016e028805303c2100c5ec4043804a002c3e98c4500ae014457f867f138612f42e08a02804b002c2a380250f121f643e1805700a2179c28484b300dd0096005802515fe010a023c9a7131e) (ReplayFast.packedGroup 6 0x30c02187ad00aa01ec0d2404981262d0c58a8b0715661ba440386c90eee0512001c03700da000a021c7d9006f005420280a522721f3c2f38104805f170c5274029831a00a2007c747001d009e1f880e0804b0fa405d40218f02009a00dc01b150a00842ef840303ca00940bb906907ca072c148834d079e031403a852101420272012c021150a012400dc02500421f5400d40258f9e00860338021004a00bc3e7801a805f023426f8a84804b02345428025051e000a012ca850042005400d4021950a008426f808c80432a140108bbb004a00bc3e58c2f17de31643bd833f0faa00e42e893ed234605640788b33214a2bba017c7cb177631645f786d116ed00960128b7707b22fba012c08d07560f540f0817917de0f6c57780e7293201b4011c01d0b8e00e2010cfb10119002e93186228007100c0f083e5000610e402587d88007108c0a0400186660cbc03b842d0e421b6c39295170866000c193833501961f5c01c84370002049c042800b0356069421180970f9a4c1409d925502f6040c41a812300460392000c003064e0cd403b86db0e4a545c06587cd0fa610dc21687d702ae00e439084330666108c00084b322de015c120802314b1000603b86db0e4a545c3e687d3086e10b43eb815700721c5c219832f064e108c3d5920300c212dca3b8001012a064c06c812300b1002e09e86ce800710b43e984370fae04a43eb8039086e00dc197832706660cd421187cd005e000c02180508007108c03b87d30fae00e401784330e4210dc47787cd0042546401b8327066611fc239824100c60594a68901501d201743ac8087024e105c1db81c10ada15c458e8bed004a002c16e866d1a2a000c6a740638666108c19380770fa61f5c01c802f086611cc120843711de1f340109519006e0cbc03190150146064c06380e98b4a5222063c05d0eb2049c09081c10ada15c458e802500160b7467d40a38afa05ac0d340638666108c19380770fa61f5c01c802f086611cc120807f0e4210dc47787cd2a3200dc197802329a2064c0b9940f0afa022c02e8759010e2edc20b812101d500be03b842300421f4c3eb8039086e546401b832f061606ac051802f018e0144095843311de0164091820124ae008c03140c788461f3419783270fa60ccc21b830b08e614c421980590482048c10080630046031c2b380e8818f025c369841707ba0e6409c4063959e042c1508fa2805f10cc0a640218fa601dc3eb8039086e546401b86db065e0c9c1998335084600bc018839f096a0a54028802102ae010c0d281ab018e09fc1d4837500c6040a063c32f27121f4c01c8423086e016421981228087010c0ad811b11de03a201bc077065e1f4c211843707ca49543e6947320d200dc3eb93890e7e4944063815680ef04d409887d700ee179498940778fa61f5c03b87b3085a10dc0ab4135826a04c4216832f084610dc0e5919d034d04d609887d702f24c4a098c7d7002101de3e687d700ed04a63e6815681d31d6402e810b01d21b4a031c423086e018c477412391de04a4304818a82430f6c369411181f20b1a009c013046503761ed85fe817f063409a40bb82f64eea05cc0dd0fd21d9c2ef8437002a0c2c31184230b32058c1e380b9017604dc08880bf166d0446098812302420fec088412398b216e40918bdc826f02fc62a413187ee07c43bc81110b7102ee58e8bed02622b6c62c8ba901763032098cbed163a04840988111a93a2404423813705be09cc1168ace817f02fc1ed80a6817f048434b80bf067e53bc0ef91a3156d02fe5678819017e2cca06fc15f01bd03763eb803881b72bc4026c0db150e05742108111086a06143d6817720d206943a387510099036e0b383d507ca105c06e83ef0dd22de400280db163905763838a8702ce0a5c3ec81e50222100c21c87e9080606140bb863d023a0692088c167082e03743748111000a2e9a088c0dd0dd2205c5f840dd82ce105c3668b5117ba30341ed833f007604fa06dc2730dd60c3c3668fa30ebe437c47a910f0222210442388af0e5a1dcc10180dd026e08c4388815d26ae036c2064167802a2a1a076c5e720e102963e780390e8e10141f283cd0306024e2e1808c80ef43d401c40298c8a04d200fc029005a007a025c3ab0852012a039ca6914b229343688a8880971eac3ce87a3086a1f2c3ea83b1009601cc0b38006809717a4219843508421e5c3ce817502f2024c3d581c90396012c0528077201248cc99391d1233a03b20bac3b10faa1f2c21a87ab0f2e1e743d18073232e001a0b8c7070fb105be2058409147d016602c811396f60054526405996f201645aa40c18182058c824916f0256188c1308112829f18f420181e50bbe05dc1f28689034a06140a7811c82db06342de416b836e049a0b4c22d17d9059e2f0946482bb09cc420820b01b905661fc93971f5a22a20a5ca89011a018400b8a86801f003c32c41438dc602d41f881a70352079c21b81eb01c2055442984e9093a00fc10b82192615033e07e8859019d020e0f486e3016a020c05e8150827b0df40454135832a001a098c41d026a0ff45cf412d82ee069a08fc159281d04262e2808c810b1f5c0ad8051093e0ccc08483350b5a0cbc3e984370b2610b438b871d0a0e418c234867f04b615942af8085097e002c0924097812e17ec2fe8ef08043)) (q (ReplayFast.packedGroup 6 0xcc3718125202a047408f800700fe018c00880571f62023c90e801b00324c2401080aa8037115c32080f9118d004637180b509a61894a8b8010801b1b8c05a800910a6044434a803480130fcc004801b03d200340138119042e020a00dc01b0061002600d800926260fcc05a86e3017a003408d8119004e054410b806300b9003637180b507e60d0449a81e703d610dc01f815510a602b2004c01b07e60eac006931301ce0df405a86e3020e00640048341126a06a4064802a80130fcc1d580e706fa041c00686e3016a011c27484450012046c013805306d2085c82a803f0d7e07ac01e81a70f0200a200dc02507e6010400f806f0bc20fcc020801f0036014401d817d004644b408385250682079c01f403b87e6010401c81a9016a00ea020c01b00720fcc08c8fb1097a164c028805b03a206640b694690a9610dc2e5809100aa007402780410a264f94453403b8b8e007200dc4bd075600ec0354015802a006a031c01502e1018600a8c5a80530054014405b802a02fa02cc015166d014600a8156800f0054003404f802a43d2026c015177d012e00a8af2809300545f940459f72003a006c3ab07de08748a7800d06ea1a1c08d803f00a61eea021c5f708721f5430d80b88017177c00581cc807717a400740378f4600dc0b08599270e127c93085930c22135a01bc7a30b260094018c1090039000e0018b1c803f00c400f402fa3b6138a012d46f001d005600a800e80372ef420b8c5b0d92492c480808d17e2314c59a86d104f6038c5bc801d249624044238c53088e2cd440a806924a5005e0f0800e8023084c050400580220fd40078423080e100c00b86e9004a108401786c9000a1ddc925895d1202198c423801b103240a4114822d006e17dc0b8809b15d900de05387d50071006e36480050eee25749258901005e211c331803702e2006c56a4037a49623fc45289010d921ddc4ae86e903c217dc3ea80d115aa22bc3888491108e517c4208273054a233c9b5804d0456035406f8d17006e3b0a002c6e9159e00145cf40378d4a0e74263934a804b005c0078403080e0fd4012802f963a1ba40028ab0804b003c201830f15aa005c007830f159e101c0ef915f02ca036c3ea830f295a47fa00bc00f080e004459b80f300220fbc00b87d500720fd4008800f08060fbc5f981e108461bac36485d715e63b143ca88cb021d006e467945b0452026c5f64017801e0784201840708460fd459b80f3084205c45f98c5b0bee00ec36486eb0b7222243b2813f1e863b14339867111ea0cfc0a488af1332267405740118816003e00787cf001e004c544801102961ba400b8011150e1d5c5268a590732006c541866b05a2168446c401b802e29340078011150e167c3b5875704124eb43fa802f003606c200bc011150e2a2401b814b0b3e1ba4364876b001e08240f683ef002e2964012834522a602dc51f8a29209e0ff41878901009e25744578a810cc61c4436f951f011500de009800e805f0f7451440118faa003e025800f0f962a1a007c04b006e003c008890f00721d5c0218a491496289419f80b304ea037447681651f960ef41fa80ed005d010e3ab80390022012c01b800f0086011452a8acf067a03740b285c301da296a022c00f0096004401c8043006e243c028804526720122022c04507ee288c36b81470b024ce45204051802201447d18a2880a3012c451878911e6229406680fa80931d5c02840458eae00dc02288a3009201465138a6b1f4643e408040498eae03f447081010de628aa022c39906761d5c022832901fa033c43588e110ae03ec08080f506bd01161cc833b0ee200dc58e8a271f4623cc42d804502d20e2a021c037121e010c20483f50eae00dc3b288f311da22947e580492a560cec022866b06522fb2024ca55244a2b3a008c3f1001e0044038804b006e01640288a8700921d9447988a50d9200dc52c8a6927560aac5408079147d0146021804a80930f64534400f801e2a24021804b01de01240088a8700a21dbc0258039020a2a0c058816f20a50146082804b297e0fd401b8011150e1d5c36485e701de12f4210816f14d20cfc09f83db00d628a2024c04b002200e4033805114fa1e1400482f10112178c024834708f2016a028ca87267203bc3b88a83016205ba025c00f1511004600787cb1511003e52c804b001e0f6c0288a290fbe23f47d580112286050ca838a3e801f0414007854500a2012c52c810d02ca03da007c0390096014436480650dd2003c0308a7b046a1d7451f90a51501018601c804b00c22962028c05114b1018653d8a290ba20f6c0ac40518096077c0288a86809729a40308104801f003c3d9807280931514a6d923e801f01240308a4d001e019c52d400f8072170c3af87b3145a1b5c1ee8fa3022a23b45218f9d001e172c0698754801f0f948368597001e2a5a024c061006623e2007c04920de100404f911d018605ec025800e803709e43e78a888003000400d405d82a6006a02bc7070771015606b801a80a31f4c00d404b8e32006a024c6f90035010e3e6801a80271f5c00d400380261f4c001401382ee000c3d6800108060f948a48fd103c2030c1e781a5025a10e435786b70d82004c099812e8007100ca3981e107ca41a43a3840302ee0a44001814f02ee100c7e180370036012420181770522) (ReplayFast.packedGroup 4 0x2004c01c804501250006022808d00021f54033400180c6009404680110002001c024800100b20034001833f00021d5c36482ab07ee04fc1ed8113000200240254003809a0006003800d001e00044768f9d24d6002c331866b000a535400a80190006077c00b8b1280330fec8278ba117d9005e3358663015245bc0ef922b162d0056002801180c6003ca0285c50039002e006800111da3e74a6b85cb11e6229447a88af0ed61ba403187570d92003c0f09466800b018c012808c8003018c0128031001a000404c83d500c6001c290805f000e003c2fb9405017207842ef862309660014923800b005e00dc8e783a90b122252006c061001a00445bc86d1177900461f78011001e018c012800d076a07840048109000a00742ef94050a42188c01b80428023003c0f080630bb60304012800d076a0054a028030801b2fc4003c00f029e018a000c0b5000201f404080090656009c10c8007023a005c49a40078dc602d41f88853111613a2000c0b507e200040068007002206ac07f81a680231b8c05a83f103d610dc01f885308b213a2003c1e7000d0036000802d016a0fc40048035044610dc0138007822e06aa000c0b507e2003421b81a703560cb400093ad0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29077 : (runProg 6 (evenMask 217) (s29077,get4 s29077 0) p29077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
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
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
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
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h46 h62 h64 h78 h91 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s29077 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z4638,Z864,Z864⟩,⟨(R u96 Z1581 96),Z5568,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2461,Z6845,Z2461,Z2461⟩⟩,⟨⟨(R u68 Z173 68),Z3641,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z5015 u15 15) u42 42) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1822 4),Z5966,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2698,Z7220,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z421 65),Z3884,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1177,Z5194,Z1177,Z1177⟩,⟨(R u103 Z2021 103),Z6254,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7471,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z634 78),Z4312,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1343,Z5389,Z1343,Z1343⟩,⟨Z2248,Z6514,Z2248,Z2248⟩,⟨(R u121 Z3028 121),Z7769,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z4718,Z913,Z913⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5686,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2500 128),Z6943,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z225,Z3739,Z225,Z225⟩,⟨Z1097,(R Z5042 u15 15),Z1097,Z1097⟩,⟨(R u68 Z1860 68),Z6034,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),Z7357,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4084 u15 15) u42 42) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1213 96),Z5232,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2058 103),Z6314,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u128 Z2903 128),Z7516,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u78 Z699 78),Z4376,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1418,(R Z5422 u91 91),Z1418,Z1418⟩,⟨(R u46 Z2296 46),Z6606,(R u46 Z2296 46),(R u46 Z2296 46)⟩,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3531,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z968 u91 91),(R Z4928 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u65 Z1689 65),(R (R Z5769 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z7071,Z2602,Z2602⟩⟩,⟨⟨(R u103 Z317 103),Z3801,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1123,Z5079,Z1123,Z1123⟩,⟨(R u117 Z1914 117),Z6110,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),Z7421,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4175,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u57 Z1250 57),Z5294,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2100 57),Z6374,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2935 121),Z7624,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z749,Z4496,Z749,Z749⟩,⟨(R Z1471 u61 61),(R Z5476 u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u46 Z2350 46),Z6717,(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R Z3237 u61 61)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3583,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1006 68),(R (R Z4961 u15 15) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1763 u106 106),Z5822,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,Z7126,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z353 4),Z3859,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1151,Z5133,Z1151,Z1151⟩,⟨(R Z1971 u110 110),Z6182,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2786 117),Z7444,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4250,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1313,Z5333,Z1313,Z1313⟩,⟨Z2219,Z6454,Z2219,Z2219⟩,⟨(R u57 Z2955 57),Z7685,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R (R Z4569 u42 42) u106 106),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u96 Z1527 96),Z5525,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u103 Z2438 103),Z6786,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3412,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z885,Z4658,Z885,Z885⟩,⟨(R u96 Z1588 96),Z5581,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u46 Z2469 46),Z6876,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u1 Z180 1),Z3649,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1059 117),(R (R (R Z5020 u15 15) u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1831 4),Z5978,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2707,Z7235,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3935 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1181,Z5202,Z1181,Z1181⟩,⟨(R u103 Z2026 103),Z6270,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2866,Z7480,Z2866,Z2866⟩⟩,⟨⟨Z641,(R (R (R Z4332 u42 42) u91 91) u106 106),Z641,Z641⟩,⟨Z1358,Z5402,Z1358,Z1358⟩,⟨Z2273,Z6538,Z2273,Z2273⟩,⟨Z3052,Z7797,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3471,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R (R Z4911 u15 15) u42 42) u106 106),Z917,Z917⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5754 u42 42) u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6964,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z251,Z3762,Z251,Z251⟩,⟨Z1101,(R Z5053 u15 15),Z1101,Z1101⟩,⟨Z1865,Z6046,Z1865,Z1865⟩,⟨(R u117 Z2738 117),Z7398,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z523,(R Z4106 u15 15),Z523,Z523⟩,⟨Z1218,Z5257,Z1218,Z1218⟩,⟨(R u103 Z2062 103),Z6330,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2914 57),Z7528,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4396,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u96 Z1432 96),(R Z5430 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u46 Z2302 46),Z6630,(R u46 Z2302 46),(R u46 Z2302 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3543,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4937 u15 15) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1706,(R (R Z5774 u42 42) u106 106),Z1706,Z1706⟩,⟨Z2610,Z7079,Z2610,Z2610⟩⟩,⟨⟨(R u103 Z327 103),Z3826,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1127,Z5083,Z1127,Z1127⟩,⟨Z1928,Z6126,Z1928,Z1928⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7426,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z563 4),Z4192,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1271 121),Z5303,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z6394,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),Z7647,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z754,(R (R Z4554 u42 42) u106 106),Z754,Z754⟩,⟨Z1487,(R Z5487 u91 91),Z1487,Z1487⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),Z6726,(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3591,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z4969 u15 15) u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1788 u39 39),Z5839,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2669,Z7164,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z367 68),Z3866,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1156,(R (R Z5150 u42 42) u106 106),Z1156,Z1156⟩,⟨(R Z1975 u110 110),Z6202,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2808 53),Z7448,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z619,(R Z4256 u91 91),Z619,Z619⟩,⟨Z1322,Z5356,Z1322,Z1322⟩,⟨Z2224,Z6466,Z2224,Z2224⟩,⟨Z2999,Z7694,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4574 u42 42) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u78 Z1532 78),(R (R Z5544 u42 42) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u103 Z2442 103),Z6791,(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3420,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,Z4678,Z895,Z895⟩,⟨Z1595,(R (R Z5664 u42 42) u106 106),Z1595,Z1595⟩,⟨(R u128 Z2486 128),Z6933,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3696,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1067 117),(R Z5028 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1837 4),Z5994,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2716,Z7246,Z2716,Z2716⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4054 u15 15),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1189,(R (R (R Z5212 u42 42) u91 91) u106 106),Z1189,Z1189⟩,⟨Z2030,Z6294,Z2030,Z2030⟩,⟨(R Z2883 u64 64),Z7496,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4344 u91 91),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1367,Z5407,Z1367,Z1367⟩,⟨Z2278,Z6557,Z2278,Z2278⟩,⟨(R Z3075 u64 64),Z7824,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R Z4915 u15 15),Z940,Z940⟩,⟨(R u96 Z1649 96),(R (R Z5758 u42 42) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6996,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z268 78),Z3780,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1108,(R (R Z5063 u42 42) u106 106),Z1108,Z1108⟩,⟨(R u53 Z1891 53),Z6062,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2742 117),Z7405,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z541,Z4126,Z541,Z541⟩,⟨Z1224,(R (R Z5271 u42 42) u106 106),Z1224,Z1224⟩,⟨Z2068,Z6344,Z2068,Z2068⟩,⟨(R u57 Z2926 57),Z7576,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z737,Z4418,Z737,Z737⟩,⟨(R u96 Z1439 96),(R (R (R Z5464 u42 42) u91 91) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2321 u61 61),Z6654,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3548,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),(R Z4945 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1738 u42 42),(R (R Z5779 u42 42) u106 106),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2634,Z7089,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z339 4),Z3830,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1131,(R Z5101 u91 91),Z1131,Z1131⟩,⟨(R u46 Z1939 46),Z6142,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2759 53),Z7431,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4200,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1288,Z5311,Z1288,Z1288⟩,⟨Z2191,Z6410,Z2191,Z2191⟩,⟨(R u121 Z2944 121),Z7660,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z758,(R (R Z4561 u42 42) u106 106),Z758,Z758⟩,⟨Z1498,(R Z5495 u91 91),Z1498,Z1498⟩,⟨Z2407,Z6759,Z2407,Z2407⟩,(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3596,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1023,(R Z4976 u15 15),Z1023,Z1023⟩,⟨(R u103 Z1797 103),Z5859,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2683,Z7191,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z379 68),Z3875,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1163,(R (R Z5154 u42 42) u106 106),Z1163,Z1163⟩,⟨(R u103 Z2008 103),Z6222,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2821 53),Z7455,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4287,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1331,(R (R Z5375 u42 42) u106 106),Z1331,Z1331⟩,⟨Z2234,Z6484,Z2234,Z2234⟩,⟨(R u57 Z3003 57),Z7724,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4586 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5548 u42 42) u106 106),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2446,Z6813,Z2446,Z2446⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,Z4694,Z903,Z903⟩,⟨(R u96 Z1635 96),(R (R Z5668 u42 42) u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u128 Z2490 128),Z6937,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3729,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1087,(R Z5033 u15 15),Z1087,Z1087⟩,⟨(R u68 Z1853 68),Z6010,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z7284,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4066 u15 15),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1207 u32 32),(R Z5219 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2052 u39 39),Z6302,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u128 Z2896 128),Z7509,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4365 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1398,Z5412,Z1398,Z1398⟩,⟨(R Z2292 u106 106),Z6578,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u128 Z3089 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3498,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z956,(R Z4921 u15 15),Z956,Z956⟩,⟨(R u96 Z1653 96),(R (R Z5764 u42 42) u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2580,Z7038,Z2580,Z2580⟩⟩,⟨⟨Z281,Z3789,Z281,Z281⟩,⟨Z1116,Z5072,Z1116,Z1116⟩,⟨(R u117 Z1907 117),Z6082,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),Z7412,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z546,(R (R Z4150 u42 42) u106 106),Z546,Z546⟩,⟨Z1235,Z5278,Z1235,Z1235⟩,⟨Z2082,Z6358,Z2082,Z2082⟩,⟨(R u121 Z2931 121),Z7586,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z745,(R (R Z4475 u42 42) u106 106),Z745,Z745⟩,⟨Z1455,(R (R (R Z5468 u42 42) u91 91) u106 106),Z1455,Z1455⟩,⟨(R Z2344 u110 110),Z6680,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3574,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z990 4),(R (R (R (R Z4956 u15 15) u42 42) u91 91) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1750,(R (R Z5785 u42 42) u106 106),Z1750,Z1750⟩,⟨Z2660,Z7109,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z346 4),Z3839,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1137,Z5108,Z1137,Z1137⟩,⟨Z1962,Z6162,Z1962,Z1962⟩,⟨(R u117 Z2780 117),Z7438,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4224,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1302,(R Z5326 u91 91),Z1302,Z1302⟩,⟨Z2198,Z6426,Z2198,Z2198⟩,⟨(R u57 Z2948 57),Z7670,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4565 u42 42) u106 106),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u62 Z1507 62),(R Z5503 u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u103 Z2432 103),Z6782,(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3620,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1036 53),(R Z4995 u15 15),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1805,Z5870,Z1805,Z1805⟩,⟨Z2693,Z7199,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z392 1),Z3880,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1169,Z5180,Z1169,Z1169⟩,⟨(R u103 Z2013 103),Z6242,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2836 117),Z7465,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z629 78),Z4295,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1337,(R (R Z5379 u42 42) u106 106),Z1337,Z1337⟩,⟨Z2239,Z6498,Z2239,Z2239⟩,⟨(R u57 Z3014 57),Z7749,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4606,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1566,Z5558,Z1566,Z1566⟩,⟨(R u46 Z2455 46),Z6826,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,Z4640,Z875,Z875⟩,⟨(R u96 Z1582 96),Z5571,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2463,Z6851,Z2463,Z2463⟩⟩,⟨⟨(R u68 Z174 68),Z3642,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5016 u15 15) u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1825 4),Z5970,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2701,Z7221,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z422 65),Z3885,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1178,(R (R Z5198 u42 42) u106 106),Z1178,Z1178⟩,⟨(R u103 Z2023 103),Z6258,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2847 117),Z7474,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4314 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1346,Z5390,Z1346,Z1346⟩,⟨(R Z2264 u42 42),Z6522,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3036 121),Z7782,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3445,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z914,(R Z4904 u15 15),Z914,Z914⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5692,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2502 u110 110),Z6944,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z228,Z3746,Z228,Z228⟩,⟨Z1098,(R Z5046 u15 15),Z1098,Z1098⟩,⟨(R u68 Z1862 68),Z6038,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),Z7359,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4088 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1215,Z5234,Z1215,Z1215⟩,⟨(R u103 Z2059 103),Z6318,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2904,Z7517,Z2904,Z2904⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4382 u42 42) u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1419 u32 32),(R Z5424 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u46 Z2297 46),Z6610,(R u46 Z2297 46),(R u46 Z2297 46)⟩,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3534,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z969 u91 91),(R Z4929 u15 15),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u65 Z1692 65),(R (R Z5770 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,Z7072,Z2607,Z2607⟩⟩,⟨⟨Z321,Z3803,Z321,Z321⟩,⟨Z1124,Z5080,Z1124,Z1124⟩,⟨(R u117 Z1917 117),Z6114,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2752 117),Z7423,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4178,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u57 Z1251 57),Z5297,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2102 57),Z6378,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2936 121),Z7633,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z751,Z4504,Z751,Z751⟩,⟨(R Z1472 u61 61),(R Z5478 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6719,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3585,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R (R Z4962 u15 15) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1764 u106 106),Z5823,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,Z7128,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z361 68),Z3860,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1153,Z5134,Z1153,Z1153⟩,⟨(R Z1972 u110 110),Z6186,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2789 117),Z7445,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z595,Z4251,Z595,Z595⟩,⟨Z1316,Z5336,Z1316,Z1316⟩,⟨Z2220,Z6458,Z2220,Z2220⟩,⟨(R u121 Z2974 121),Z7688,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z788 78),(R (R Z4570 u42 42) u106 106),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u96 Z1528 96),Z5531,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2439,Z6787,Z2439,Z2439⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,Z4670,Z887,Z887⟩,⟨(R u96 Z1589 96),Z5583,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2472,Z6902,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z186 1),Z3651,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1062 117),(R Z5021 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1833 4),Z5982,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2713,Z7238,Z2713,Z2713⟩⟩,⟨⟨Z436,Z3938,Z436,Z436⟩,⟨Z1182,Z5204,Z1182,Z1182⟩,⟨(R u103 Z2027 103),Z6274,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2878,Z7481,Z2878,Z2878⟩⟩,⟨⟨Z651,(R Z4334 u91 91),Z651,Z651⟩,⟨Z1363,Z5403,Z1363,Z1363⟩,⟨Z2274,Z6542,Z2274,Z2274⟩,⟨Z3072,Z7809,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3472,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R Z4912 u15 15),Z922,Z922⟩,⟨(R u96 Z1646 96),(R (R Z5755 u42 42) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6976,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3775,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1102,(R Z5055 u15 15),Z1102,Z1102⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨(R u117 Z2739 117),Z7399,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z526,(R Z4108 u15 15),Z526,Z526⟩,⟨(R u96 Z1219 96),(R (R Z5268 u42 42) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2064 103),Z6338,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2918 57),Z7552,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4398,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u96 Z1433 96),(R (R (R Z5444 u42 42) u91 91) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u46 Z2304 46),Z6634,(R u46 Z2304 46),(R u46 Z2304 46)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3545,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),(R Z4938 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1712,(R (R Z5775 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2611,Z7080,Z2611,Z2611⟩⟩,⟨⟨Z328,Z3827,Z328,Z328⟩,⟨Z1128,Z5087,Z1128,Z1128⟩,⟨Z1931,Z6130,Z1931,Z1931⟩,⟨(R u53 Z2756 53),Z7427,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4194 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1279 121),Z5306,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6402,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),Z7649,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z755,(R (R Z4556 u42 42) u106 106),Z755,Z755⟩,⟨Z1495,(R Z5489 u91 91),Z1495,Z1495⟩,⟨Z2401,Z6740,Z2401,Z2401⟩,(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3593,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R Z4970 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1789,Z5843,Z1789,Z1789⟩,⟨Z2671,Z7188,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z372 68),Z3868,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1158,(R (R Z5151 u42 42) u106 106),Z1158,Z1158⟩,⟨(R Z1976 u110 110),Z6206,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2810 53),Z7450,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4258,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1328,Z5357,Z1328,Z1328⟩,⟨Z2225,Z6470,Z2225,Z2225⟩,⟨(R u57 Z3000 57),Z7699,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4576 u42 42) u106 106),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u78 Z1534 78),(R (R Z5545 u42 42) u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2443,Z6798,Z2443,Z2443⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3422,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,Z4682,Z897,Z897⟩,⟨Z1599,(R (R Z5665 u42 42) u106 106),Z1599,Z1599⟩,⟨Z2487,Z6934,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z206 65),Z3725,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1069 117),(R Z5029 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1838 4),Z5998,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2717,Z7252,Z2717,Z2717⟩⟩,⟨⟨(R Z464 u42 42),(R Z4058 u15 15),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1192,(R Z5213 u91 91),Z1192,Z1192⟩,⟨Z2044,Z6298,Z2044,Z2044⟩,⟨(R Z2885 u64 64),Z7501,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4346 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1394,Z5408,Z1394,Z1394⟩,⟨(R Z2289 u106 106),Z6558,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u128 Z3083 128),Z7834,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,(R Z4916 u15 15),Z941,Z941⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5761 u42 42) u106 106),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7004,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z269 78),Z3784,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1113,Z5066,Z1113,Z1113⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6070,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2743 117),Z7406,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4132 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1226 96),(R (R Z5273 u42 42) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2070,Z6350,Z2070,Z2070⟩,⟨(R u57 Z2927 57),Z7578,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z742,Z4420,Z742,Z742⟩,⟨(R Z1444 u91 91),(R (R (R Z5465 u42 42) u91 91) u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2334,Z6662,Z2334,Z2334⟩,Z3211⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3550,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),(R Z4951 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1739,(R (R Z5780 u42 42) u106 106),Z1739,Z1739⟩,⟨Z2635,Z7097,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z340 4),Z3833,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1134,Z5103,Z1134,Z1134⟩,⟨(R u46 Z1942 46),Z6146,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2760 53),Z7432,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4208,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1289,(R Z5313 u91 91),Z1289,Z1289⟩,⟨Z2193,Z6414,Z2193,Z2193⟩,⟨(R u121 Z2945 121),Z7662,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4562 u42 42) u106 106),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1499,(R Z5498 u91 91),Z1499,Z1499⟩,⟨Z2413,Z6779,Z2413,Z2413⟩,(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3601,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1027 53),(R Z4978 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1799,Z5861,Z1799,Z1799⟩,⟨Z2684,Z7193,Z2684,Z2684⟩⟩,⟨⟨Z384,Z3876,Z384,Z384⟩,⟨Z1165,(R (R Z5156 u42 42) u106 106),Z1165,Z1165⟩,⟨(R u103 Z2010 103),Z6226,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2833 117),Z7456,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z626 78),Z4288,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1334,(R (R Z5376 u42 42) u106 106),Z1334,Z1334⟩,⟨Z2236,Z6486,Z2236,Z2236⟩,⟨(R u57 Z3010 57),Z7736,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4587 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1543 78),(R (R Z5550 u42 42) u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u103 Z2447 103),Z6820,(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3428,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z4698,Z905,Z905⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5669 u42 42) u106 106),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u128 Z2497 128),Z6939,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3730,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1088,(R Z5035 u15 15),Z1088,Z1088⟩,⟨(R u68 Z1854 68),Z6018,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),Z7301,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4068 u15 15),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1209,(R Z5221 u91 91),Z1209,Z1209⟩,⟨(R Z2055 u39 39),Z6304,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u128 Z2899 128),Z7510,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4366 u91 91),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1403,Z5414,Z1403,Z1403⟩,⟨Z2293,Z6582,Z2293,Z2293⟩,(R u128 Z3090 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3501,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z964 u91 91),(R Z4923 u15 15),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u1 Z1663 1),(R (R Z5765 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z7042,Z2581,Z2581⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3792,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1118,(R Z5073 u91 91),Z1118,Z1118⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6090,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2748 117),Z7414,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4151 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u57 Z1239 57),Z5285,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6362,Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z7592,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z746,(R (R Z4476 u42 42) u106 106),Z746,Z746⟩,⟨Z1459,(R (R (R Z5469 u42 42) u91 91) u106 106),Z1459,Z1459⟩,⟨(R Z2345 u110 110),Z6682,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3575,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z999 68),(R (R Z4958 u15 15) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1760 u106 106),(R (R Z5787 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,Z7115,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z347 4),Z3841,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1138,Z5114,Z1138,Z1138⟩,⟨Z1963,Z6170,Z1963,Z1963⟩,⟨(R u117 Z2782 117),Z7439,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4238,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1305,Z5328,Z1305,Z1305⟩,⟨Z2200,Z6430,Z2200,Z2200⟩,⟨(R u57 Z2950 57),Z7671,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4566 u42 42) u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u62 Z1509 62),(R Z5505 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2434,Z6783,Z2434,Z2434⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3633,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z5012 u15 15) u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z1808 103),Z5954,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2694,Z7200,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z398 1),Z3881,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1172,Z5184,Z1172,Z1172⟩,⟨(R u103 Z2014 103),Z6244,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2843 117),Z7466,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4296,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1338,(R (R Z5381 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2240,Z6502,Z2240,Z2240⟩,⟨(R u57 Z3015 57),Z7754,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4610,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1568,Z5559,Z1568,Z1568⟩,⟨(R u46 Z2456 46),Z6834,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z877,Z4648,Z877,Z877⟩,⟨(R u96 Z1583 96),Z5572,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u46 Z2465 46),Z6869,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z175,Z3644,Z175,Z175⟩,⟨(R u117 Z1056 117),(R (R (R Z5017 u15 15) u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1827 4),Z5972,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2703,Z7227,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z424 65),Z3886,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1179,Z5199,Z1179,Z1179⟩,⟨(R u103 Z2024 103),Z6262,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7476,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z637,(R Z4324 u91 91),Z637,Z637⟩,⟨Z1347,Z5393,Z1347,Z1347⟩,⟨(R Z2266 u42 42),Z6526,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3037 121),Z7784,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3469,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R Z4905 u15 15),Z915,Z915⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5702,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2507,Z6949,Z2507,Z2507⟩⟩,⟨⟨(R Z249 u14 14),Z3756,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1099,(R Z5050 u15 15),Z1099,Z1099⟩,⟨(R u68 Z1863 68),Z6042,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7383,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z517,(R Z4092 u15 15),Z517,Z517⟩,⟨(R u96 Z1216 96),(R (R Z5248 u42 42) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2060 103),Z6322,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u128 Z2905 128),Z7520,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4388,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1420 u32 32),(R Z5427 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2299 46),Z6618,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3098⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3536,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,(R Z4933 u15 15),Z970,Z970⟩,⟨(R u65 Z1694 65),(R (R Z5771 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,Z7073,Z2608,Z2608⟩⟩,⟨⟨(R u103 Z322 103),Z3806,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1125,Z5081,Z1125,Z1125⟩,⟨Z1924,Z6118,Z1924,Z1924⟩,⟨Z2753,Z7424,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z560 4),Z4186,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1268 121),Z5298,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z6382,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2937 121),Z7640,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z752,Z4510,Z752,Z752⟩,⟨(R Z1473 u61 61),(R Z5481 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6721,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3586,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1010 68),(R (R Z4963 u15 15) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1765,Z5832,Z1765,Z1765⟩,⟨Z2667,Z7131,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z365 68),Z3861,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1154,(R (R Z5148 u42 42) u106 106),Z1154,Z1154⟩,⟨Z1973,Z6190,Z1973,Z1973⟩,⟨(R Z2805 u126 126),Z7446,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨Z599,Z4252,Z599,Z599⟩,⟨Z1317,Z5339,Z1317,Z1317⟩,⟨Z2221,Z6460,Z2221,Z2221⟩,⟨(R u121 Z2976 121),Z7691,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z4571 u42 42) u106 106),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5542 u42 42) u106 106),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2440,Z6788,Z2440,Z2440⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3417,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z888,Z4674,Z888,Z888⟩,⟨Z1593,Z5585,Z1593,Z1593⟩,⟨(R Z2479 u64 64),Z6910,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u1 Z192 1),Z3690,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 Z1064 117),(R Z5022 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1834 4),Z5986,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2714,Z7242,Z2714,Z2714⟩⟩,⟨⟨Z440,Z3954,Z440,Z440⟩,⟨Z1185,Z5207,Z1185,Z1185⟩,⟨(R u103 Z2028 103),Z6282,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2880 u64 64),Z7486,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4336 u91 91),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1364,Z5404,Z1364,Z1364⟩,⟨Z2275,Z6546,Z2275,Z2275⟩,⟨(R Z3073 u64 64),Z7810,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3475,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R Z4913 u15 15),Z935,Z935⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5756 u42 42) u106 106),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6977,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z262 78),Z3776,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1103,(R Z5058 u91 91),Z1103,Z1103⟩,⟨(R u53 Z1879 53),Z6054,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),Z7400,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z532,(R Z4110 u15 15),Z532,Z532⟩,⟨(R u96 Z1222 96),(R (R Z5269 u42 42) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u103 Z2065 103),Z6340,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2920 57),Z7558,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z733,Z4404,Z733,Z733⟩,⟨Z1435,(R Z5447 u91 91),Z1435,Z1435⟩,⟨Z2310,Z6642,Z2310,Z2310⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3546,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4942 u15 15) u42 42) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1734 u42 42),(R (R Z5776 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2613,Z7083,Z2613,Z2613⟩⟩,⟨⟨Z334,Z3828,Z334,Z334⟩,⟨Z1129,(R Z5088 u91 91),Z1129,Z1129⟩,⟨(R u46 Z1935 46),Z6134,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2757 53),Z7428,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4196 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1280 121),Z5307,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z6406,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2942 121),Z7655,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z756,(R (R Z4558 u42 42) u106 106),Z756,Z756⟩,⟨Z1496,(R Z5493 u91 91),Z1496,Z1496⟩,⟨Z2402,Z6749,Z2402,Z2402⟩,(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3594,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),(R Z4972 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1790 u39 39),Z5846,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2675,Z7189,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z373 68),Z3873,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1160,(R (R Z5152 u42 42) u106 106),Z1160,Z1160⟩,⟨(R u103 Z2005 103),Z6210,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2817 53),Z7453,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4274 u42 42) u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1329,Z5358,Z1329,Z1329⟩,⟨Z2228,Z6474,Z2228,Z2228⟩,⟨(R u57 Z3001 57),Z7700,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4578 u42 42) u106 106),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1537 96),(R (R Z5546 u42 42) u106 106),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u103 Z2444 103),Z6801,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,Z4690,Z899,Z899⟩,⟨(R Z1605 u91 91),(R (R Z5666 u42 42) u106 106),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u128 Z2488 128),Z6935,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3726,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1070,(R Z5030 u15 15),Z1070,Z1070⟩,⟨(R u68 Z1848 68),Z6002,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2718,Z7254,Z2718,Z2718⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4060 u15 15),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1203 u32 32),(R Z5215 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2047,Z6300,Z2047,Z2047⟩,⟨(R u128 Z2893 128),Z7502,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4354 u91 91),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1396,Z5409,Z1396,Z1396⟩,⟨(R Z2290 u106 106),Z6562,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u128 Z3084 128),Z7835,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨Z35,Z3493,Z35,Z35⟩,⟨Z942,(R Z4918 u15 15),Z942,Z942⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5762 u42 42) u106 106),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7022,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z274 78),Z3786,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1114,Z5068,Z1114,Z1114⟩,⟨(R u117 Z1903 117),Z6074,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),Z7408,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z544 u91 91),Z4134,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1228 96),(R (R Z5274 u42 42) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2071,Z6352,Z2071,Z2071⟩,⟨(R (R u57 Z2929 57) u61 61),Z7582,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z743,(R (R Z4473 u42 42) u106 106),Z743,Z743⟩,⟨Z1447,(R (R (R Z5466 u42 42) u91 91) u106 106),Z1447,Z1447⟩,⟨Z2336,Z6666,Z2336,Z2336⟩,Z3230⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3563,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4952 u15 15) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1741,(R (R Z5782 u42 42) u106 106),Z1741,Z1741⟩,⟨Z2639,Z7107,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z341 4),Z3835,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1135,(R (R Z5105 u42 42) u106 106),Z1135,Z1135⟩,⟨Z1954,Z6150,Z1954,Z1954⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7434,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4214 u42 42) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1299,(R (R (R Z5317 u42 42) u91 91) u106 106),Z1299,Z1299⟩,⟨Z2194,Z6418,Z2194,Z2194⟩,⟨Z2946,Z7665,Z2946,Z2946⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4563 u42 42) u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1500,(R Z5500 u91 91),Z1500,Z1500⟩,⟨(R u103 Z2429 103),Z6780,(R u103 Z2429 103),(R u103 Z2429 103)⟩,(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3606,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4992 u15 15) u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z1802 103),Z5865,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2690,Z7196,Z2690,Z2690⟩⟩,⟨⟨Z387,Z3877,Z387,Z387⟩,⟨Z1166,Z5165,Z1166,Z1166⟩,⟨(R u103 Z2011 103),Z6234,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2834 117),Z7458,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z627 78),Z4290,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1335,(R (R Z5377 u42 42) u106 106),Z1335,Z1335⟩,⟨Z2237,Z6488,Z2237,Z2237⟩,⟨(R u57 Z3011 57),Z7738,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4588 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1553,Z5551,Z1553,Z1553⟩,⟨Z2450,Z6823,Z2450,Z2450⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3430,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,Z4706,Z908,Z908⟩,⟨(R u96 Z1637 96),(R (R Z5671 u42 42) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2498,Z6940,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z214 65),Z3733,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1090,(R Z5036 u15 15),Z1090,Z1090⟩,⟨(R u68 Z1857 68),Z6022,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),Z7302,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4076 u15 15),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1210 96),(R (R Z5225 u42 42) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2056,Z6306,Z2056,Z2056⟩,⟨(R u128 Z2900 128),Z7512,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4367 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1404,Z5416,Z1404,Z1404⟩,⟨(R Z2294 u106 106),Z6594,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u128 Z3091 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3503,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,(R Z4925 u15 15),Z966,Z966⟩,⟨(R u1 Z1666 1),(R (R Z5767 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2582,Z7068,Z2582,Z2582⟩⟩,⟨⟨(R Z304 u39 39),Z3793,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1119,Z5076,Z1119,Z1119⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6094,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2749 117),Z7417,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4152 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1242 57),Z5288,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z6366,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z7599,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z747,Z4484,Z747,Z747⟩,⟨(R Z1469 u61 61),(R (R (R Z5470 u42 42) u91 91) u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2346 u110 110),Z6702,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3577,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),(R (R Z4959 u15 15) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1761,Z5802,Z1761,Z1761⟩,⟨Z2662,Z7118,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z351 4),Z3854,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1146,(R (R Z5128 u42 42) u106 106),Z1146,Z1146⟩,⟨Z1966,Z6174,Z1966,Z1966⟩,⟨(R u117 Z2783 117),Z7441,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4242,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1310,(R (R Z5330 u42 42) u106 106),Z1310,Z1310⟩,⟨Z2207,Z6438,Z2207,Z2207⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7673,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4567 u42 42) u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u62 Z1518 62),(R Z5507 u91 91),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u103 Z2435 103),Z6784,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3635,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1039 53),(R (R (R Z5013 u15 15) u42 42) u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1815,Z5958,Z1815,Z1815⟩,⟨Z2695,Z7205,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z415 65),Z3882,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1175,Z5186,Z1175,Z1175⟩,⟨(R u103 Z2018 103),Z6246,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7468,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4309,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1339,Z5382,Z1339,Z1339⟩,⟨Z2241,Z6506,Z2241,Z2241⟩,⟨(R u121 Z3026 121),Z7756,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4624,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1571,Z5563,Z1571,Z1571⟩,⟨(R u46 Z2458 46),Z6839,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3386,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,Z4656,Z882,Z882⟩,⟨(R u96 Z1587 96),Z5576,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u46 Z2467 46),Z6875,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u1 Z176 1),Z3647,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z5018 u15 15) u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1828 4),Z5974,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2706,Z7233,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3934 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1180,Z5201,Z1180,Z1180⟩,⟨(R u103 Z2025 103),Z6266,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2859,Z7477,Z2859,Z2859⟩⟩,⟨⟨Z639,(R (R (R Z4330 u42 42) u91 91) u106 106),Z639,Z639⟩,⟨Z1349,Z5396,Z1349,Z1349⟩,⟨(R Z2268 u42 42),Z6534,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3039 121),Z7788,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3470,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z916,(R Z4907 u15 15),Z916,Z916⟩,⟨(R u96 Z1643 96),(R (R Z5753 u42 42) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6954,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z250 u14 14),Z3758,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1100,(R Z5051 u15 15),Z1100,Z1100⟩,⟨(R u68 Z1864 68),Z6044,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z7389,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4104 u15 15),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1217 96),Z5254,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2061 103),Z6326,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2908,Z7525,Z2908,Z2908⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4392,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u96 Z1431 96),(R Z5428 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 Z2300 46),Z6622,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3102⟩⟩,⟨⟨⟨Z88,Z3540,Z88,Z88⟩,⟨(R u4 Z973 4),(R Z4936 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1700 65),(R (R Z5773 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,Z7076,Z2609,Z2609⟩⟩,⟨⟨(R u103 Z323 103),Z3823,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1126,Z5082,Z1126,Z1126⟩,⟨(R u46 Z1926 46),Z6122,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2754 53),Z7425,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4188,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1270 121),Z5302,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z6390,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),Z7641,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z753,Z4512,Z753,Z753⟩,⟨Z1479,(R Z5485 u91 91),Z1479,Z1479⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6725,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3263⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3589,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),(R (R Z4965 u15 15) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1787 u39 39),Z5838,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2668,Z7143,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z366 68),Z3862,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1155,(R (R Z5149 u42 42) u106 106),Z1155,Z1155⟩,⟨(R Z1974 u110 110),Z6194,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2807 53),Z7447,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z618,(R Z4254 u91 91),Z618,Z618⟩,⟨Z1319,(R (R Z5353 u42 42) u106 106),Z1319,Z1319⟩,⟨Z2222,Z6462,Z2222,Z2222⟩,⟨(R u121 Z2981 121),Z7692,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4572 u42 42) u106 106),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1531,(R (R Z5543 u42 42) u106 106),Z1531,Z1531⟩,⟨(R u103 Z2441 103),Z6790,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3418,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z894,Z4676,Z894,Z894⟩,⟨Z1594,(R (R Z5663 u42 42) u106 106),Z1594,Z1594⟩,⟨Z2485,Z6932,Z2485,Z2485⟩⟩,⟨⟨(R u1 Z193 1),Z3691,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u117 Z1065 117),(R Z5023 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1836 4),Z5990,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,Z7245,Z2715,Z2715⟩⟩,⟨⟨(R Z461 u14 14),(R Z4050 u15 15),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1186,(R Z5208 u91 91),Z1186,Z1186⟩,⟨(R u103 Z2029 103),Z6286,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2881 u64 64),Z7491,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4340 u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1365,Z5405,Z1365,Z1365⟩,⟨Z2276,Z6550,Z2276,Z2276⟩,⟨(R Z3074 u64 64),Z7818,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R Z4914 u15 15),Z938,Z938⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5757 u42 42) u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6992,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z263 78),Z3778,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1105,Z5059,Z1105,Z1105⟩,⟨(R u53 Z1888 53),Z6058,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2741 117),Z7401,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4112 u15 15),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1223 96),(R (R Z5270 u42 42) u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2067,Z6342,Z2067,Z2067⟩,⟨(R u57 Z2922 57),Z7567,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z736,Z4410,Z736,Z736⟩,⟨(R u96 Z1438 96),(R Z5453 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2313,Z6646,Z2313,Z2313⟩,(R u62 (R u46 Z3178 46) 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3547,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),(R Z4944 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1736 u42 42),(R (R Z5778 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2623,Z7087,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z335 4),Z3829,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1130,(R (R (R Z5092 u42 42) u91 91) u106 106),Z1130,Z1130⟩,⟨Z1937,Z6138,Z1937,Z1937⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7429,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u68 Z574 68),Z4198,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1282 u91 91),Z5309,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2189,Z6408,Z2189,Z2189⟩,⟨(R u121 Z2943 121),Z7657,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z757,(R (R Z4560 u42 42) u106 106),Z757,Z757⟩,⟨Z1497,(R Z5494 u91 91),Z1497,Z1497⟩,⟨Z2404,Z6752,Z2404,Z2404⟩,(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3595,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1018,(R Z4975 u15 15),Z1018,Z1018⟩,⟨(R u103 Z1792 103),Z5856,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2677,Z7190,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z378 68),Z3874,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1161,(R (R Z5153 u42 42) u106 106),Z1161,Z1161⟩,⟨(R u103 Z2007 103),Z6214,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2819 53),Z7454,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4276 u42 42) u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1330,(R (R Z5374 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2233,Z6482,Z2233,Z2233⟩,⟨(R u57 Z3002 57),Z7703,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z811,(R (R Z4580 u42 42) u106 106),Z811,Z811⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5547 u42 42) u106 106),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u103 Z2445 103),Z6803,(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3425,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z901,Z4692,Z901,Z901⟩,⟨(R u96 Z1634 96),(R (R Z5667 u42 42) u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2489,Z6936,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z208 65),Z3727,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1076,(R Z5031 u15 15),Z1076,Z1076⟩,⟨(R u68 Z1851 68),Z6006,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),Z7259,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4062 u15 15) u91 91),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1205,(R Z5217 u91 91),Z1205,Z1205⟩,⟨Z2050,Z6301,Z2050,Z2050⟩,⟨(R u128 Z2894 128),Z7507,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4358 u91 91),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1397,Z5411,Z1397,Z1397⟩,⟨(R Z2291 u106 106),Z6570,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u128 Z3085 128),Z7846,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3495,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z944,(R Z4920 u15 15),Z944,Z944⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5763 u42 42) u106 106),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2576,Z7028,Z2576,Z2576⟩⟩,⟨⟨Z277,Z3787,Z277,Z277⟩,⟨Z1115,Z5070,Z1115,Z1115⟩,⟨(R u117 Z1905 117),Z6078,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2745 117),Z7411,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4149 u42 42) u106 106),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1231,(R (R Z5276 u42 42) u106 106),Z1231,Z1231⟩,⟨Z2072,Z6354,Z2072,Z2072⟩,⟨(R u121 Z2930 121),Z7583,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z744,(R (R Z4474 u42 42) u106 106),Z744,Z744⟩,⟨Z1450,(R (R (R Z5467 u42 42) u91 91) u106 106),Z1450,Z1450⟩,⟨(R Z2342 u110 110),Z6678,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3231⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3566,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4954 u15 15) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1744,(R (R Z5783 u42 42) u106 106),Z1744,Z1744⟩,⟨Z2649,Z7108,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z345 4),Z3837,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1136,Z5107,Z1136,Z1136⟩,⟨Z1957,Z6158,Z1957,Z1957⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7435,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u68 Z583 68),Z4220,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1300,(R Z5323 u91 91),Z1300,Z1300⟩,⟨Z2196,Z6422,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7668,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4564 u42 42) u106 106),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1505,(R Z5502 u91 91),Z1505,Z1505⟩,⟨Z2431,Z6781,Z2431,Z2431⟩,(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3613,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1033 53),(R Z4994 u15 15),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u103 Z1803 103),Z5867,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2691,Z7197,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z389 1),Z3879,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1167,Z5174,Z1167,Z1167⟩,⟨(R u103 Z2012 103),Z6238,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7462,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z628 78),Z4292,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1336,(R (R Z5378 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2238,Z6494,Z2238,Z2238⟩,⟨(R u57 Z3012 57),Z7739,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4602,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1564,Z5552,Z1564,Z1564⟩,⟨Z2454,Z6824,Z2454,Z2454⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z911,Z4708,Z911,Z911⟩,⟨(R u96 Z1638 96),Z5675,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2499 128),Z6941,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3735,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1093,(R Z5041 u15 15),Z1093,Z1093⟩,⟨(R u68 Z1859 68),Z6030,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z7315,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z493,(R (R (R Z4082 u15 15) u42 42) u106 106),Z493,Z493⟩,⟨Z1212,Z5228,Z1212,Z1212⟩,⟨(R u103 Z2057 103),Z6310,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u128 Z2902 128),Z7513,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4368 u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1415 u32 32),(R (R (R Z5421 u42 42) u91 91) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2295,Z6602,Z2295,Z2295⟩,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3505,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z967 u91 91),(R (R (R Z4927 u15 15) u42 42) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u1 Z1668 1),(R (R Z5768 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2585,Z7070,Z2585,Z2585⟩⟩,⟨⟨(R u103 Z316 103),Z3794,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1121,(R (R Z5078 u42 42) u106 106),Z1121,Z1121⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6102,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2750 117),Z7418,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4166,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1248 57),Z5289,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),Z6370,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2934 121),Z7618,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z748,Z4488,Z748,Z748⟩,⟨(R Z1470 u61 61),(R (R (R Z5472 u42 42) u91 91) u106 106),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2347,Z6716,Z2347,Z2347⟩,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3582,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),(R (R Z4960 u15 15) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1762 u106 106),Z5817,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2663,Z7122,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z352 4),Z3858,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1150,Z5130,Z1150,Z1150⟩,⟨Z1969,Z6178,Z1969,Z1969⟩,⟨(R u117 Z2785 117),Z7442,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4249,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1311,Z5331,Z1311,Z1311⟩,⟨Z2216,Z6442,Z2216,Z2216⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7679,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4568 u42 42) u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5522 u42 42) u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u103 Z2436 103),Z6785,(R u103 Z2436 103),(R u103 Z2436 103)⟩,Z3321⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3637,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z5014 u15 15) u42 42) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1818,Z5962,Z1818,Z1818⟩,⟨Z2696,Z7210,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z418 65),Z3883,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1176,Z5187,Z1176,Z1176⟩,⟨(R u103 Z2020 103),Z6250,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2845 117),Z7469,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4311,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1340,Z5383,Z1340,Z1340⟩,⟨Z2242,Z6510,Z2242,Z2242⟩,⟨(R u121 Z3027 121),Z7760,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z859,Z4636,Z859,Z859⟩,⟨(R (R Z1577 u15 15) u32 32),Z5565,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2459,Z6843,Z2459,Z2459⟩,Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29077 ok29077)
