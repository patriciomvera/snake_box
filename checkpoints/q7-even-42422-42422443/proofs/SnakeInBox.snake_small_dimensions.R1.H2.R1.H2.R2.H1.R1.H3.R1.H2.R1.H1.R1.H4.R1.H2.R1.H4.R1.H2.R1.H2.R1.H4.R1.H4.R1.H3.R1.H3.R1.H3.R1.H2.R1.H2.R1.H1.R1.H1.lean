import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s18573 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 837764092583575580) (lf 155653) (lf 155653)) (node (lf 103915460010125) (lf 1022435872199081998) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443482329) (lf 8560118009296671146032) (lf 16443482329) (lf 16443482329)) (lf 1139548161054703804)) (node (node (lf 11476885643) (lf 131953610063926) (lf 11476885643) (lf 11476885643)) (node (lf 9002857885867424645268) (lf 1022425978070679588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16980353243) (lf 3391789)) (node (node (lf 963870386017198214) (lf 1144009971320422446) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1564735) (lf 5903624713299868942348) (lf 1564735) (lf 1564735)) (lf 66527500755045) (lf 125353386082309)) (node (node (lf 2617548835) (lf 9298167937122211463254) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 7305739397988488773654) (lf 15638012101) (lf 15638012101)) (lf 7584161841) (lf 1144014369836744758))) (node (node (node (lf 172037) (lf 1008918473160097820) (lf 172037) (lf 172037)) (node (lf 8781505959783715651750) (lf 124804502634516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 891816086621175868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8523817057)) (node (node (lf 783705509597364358) (lf 117661569302606) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825655861) (lf 1022418282294476848) (lf 3825655861) (lf 3825655861)) (lf 12913153249393756520526) (lf 3293509)) (node (node (lf 12416393365) (lf 7896044233139708969014) (lf 12416393365) (lf 12416393365)) (node (lf 139650796011694) (lf 720652912501719052) (lf 139650796011694) (lf 139650796011694)) (lf 811083) (lf 12080685108)) (node (node (lf 56628003266595) (lf 1035951067651424352) (lf 56628003266595) (lf 56628003266595)) (node (lf 51132727140421) (lf 8560009910810986151962) (lf 51132727140421) (lf 51132727140421)) (lf 2023651) (lf 1080981567373705302))) (node (node (node (lf 204817) (lf 1135026961187029020) (lf 204817) (lf 204817)) (node (lf 1080961229026328744) (lf 1022405086678351898) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 15101272279) (lf 3227913)) (node (node (lf 11879456911) (lf 139652607492186) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550600218) (lf 1044959920468590648) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6510321697) (lf 3440987)) (node (node (lf 18143888236565) (lf 9372080998813587701818) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 8560262104693537964044) (lf 4765294659) (lf 4765294659)) (lf 7315693645) (lf 16912539772)) (node (node (lf 3825606697) (lf 1144040757646000230) (lf 3825606697) (lf 3825606697)) (node (lf 1695823) (lf 6936768493214165762080) (lf 1695823) (lf 1695823)) (lf 16980549813) (lf 125352379449349))) (node (node (node (lf 1646737) (lf 131952938975276) (lf 1646737) (lf 1646737)) (node (lf 1482805) (lf 1022413883174158368) (lf 1482805) (lf 1482805)) (lf 53332555817037) (lf 3211543)) (node (node (lf 1220629) (lf 139654889193596) (lf 1220629) (lf 1220629)) (node (lf 68723570860061) (lf 124807857963078) (lf 68723570860061) (lf 68723570860061)) (lf 1859747) (lf 3285391)) (node (node (lf 33537050976269) (lf 8043744299713359953998) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 6493974571253223391252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584210991) (lf 1144009971790233646)) (node (node (lf 11745468587) (lf 1022435872064864268) (lf 11745468587) (lf 11745468587)) (node (lf 101553310987325458780586000) (lf 990879885126402080) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8121032793) (lf 138547525812344)))) (node (node (node (node (lf 1204357) (lf 927837185984806940) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 1022401787740766228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832672917) (lf 990888681219424304) (lf 14832672917) (lf 14832672917)) (lf 2089087)) (node (node (lf 42334217805837) (lf 119859250413626) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855654) (lf 124805576376356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16980353229) (lf 3424565)) (node (node (lf 5972893719) (lf 9297978767246163886132) (lf 5972893719) (lf 5972893719)) (node (lf 4228309039) (lf 666609716973174796) (lf 4228309039) (lf 4228309039)) (lf 66528037642341) (lf 1105948)) (node (node (lf 1351717) (lf 1080981566367072342) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 7969840199041750106134) (lf 6107553867) (lf 6107553867)) (lf 132507124990184) (lf 1144016568860000314))) (node (node (node (lf 1220741) (lf 1135019264605519900) (lf 1220741) (lf 1220741)) (node (lf 1450033) (lf 1022407285433204758) (lf 1450033) (lf 1450033)) (node (lf 972895731106496662) (lf 107758448410692) (lf 972895731106496662) (lf 972895731106496662)) (lf 8389599345)) (node (node (lf 1187857) (lf 138552290541646) (lf 1187857) (lf 1187857)) (node (lf 101717107974313) (lf 1022435874480783408) (lf 101717107974313) (lf 101717107974313)) (lf 53332690051153) (lf 3178833)) (node (node (lf 14564139161) (lf 9371954895824997842998) (lf 14564139161) (lf 14564139161)) (node (lf 516153) (lf 6789194529629104635916) (lf 516153) (lf 516153)) (lf 1941731) (lf 13825531982)) (node (node (lf 6715398561535624495238) (lf 1135030259722158176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 121509793849541) (lf 6936804518712649908250) (lf 121509793849541) (lf 121509793849541)) (lf 2056371) (lf 119855693889626))) (node (node (node (lf 598041) (lf 1135030259721961500) (lf 598041) (lf 598041)) (node (lf 1466419) (lf 1022418280818081818) (lf 1466419) (lf 1466419)) (lf 1794139) (lf 3195149)) (node (node (lf 1204243) (lf 138553498501216) (lf 1204243) (lf 1204243)) (node (lf 105016045559963) (lf 1022438074309378108) (lf 105016045559963) (lf 105016045559963)) (lf 6510223393) (lf 3195229)) (node (node (lf 15944730714125) (lf 8265123241897275113548) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 7305739393590442262542) (lf 14161633475) (lf 14161633475)) (lf 7315497005) (lf 1008900883457245228)) (node (node (lf 11879653543) (lf 1022395190134030348) (lf 11879653543) (lf 11879653543)) (node (lf 52232104501263) (lf 792721501656055840) (lf 52232104501263) (lf 52232104501263)) (lf 8121147479) (lf 1144039658604183652))) (node (node (node (lf 7379454317793767374980) (lf 102266258800686) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538661720085) (lf 1022424878290599968) (lf 33538661720085) (lf 33538661720085)) (lf 51133398229021) (lf 3490077)) (node (node (lf 10182836931263069331460) (lf 9297996777246626889772) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4094009373) (lf 1044959921408114758) (lf 4094009373) (lf 4094009373)) (lf 107598678076773038304280612) (lf 3539315)) (node (node (lf 85837127663781805736280076) (lf 8855401038958056620110) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5436416071) (lf 720657309608706068) (lf 5436416071) (lf 5436416071)) (lf 7449731119) (lf 927840488345157684)) (node (node (lf 12550791339) (lf 1022398488803180558) (lf 12550791339) (lf 12550791339)) (node (lf 6107619411) (lf 990879885260718112) (lf 6107619411) (lf 6107619411)) (lf 113643491687329514818043960) (lf 1144052852877934716)))) (node (node (node (node (lf 1204359) (lf 1080962874132037660) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 1022413882368851988) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098997070428668052) (lf 8117459206319666413624) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1148555360443678910)) (node (node (lf 918813498284261508) (lf 138550948364346) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802505339063) (lf 1022420480646676518) (lf 135802505339063) (lf 135802505339063)) (lf 69825498701915) (lf 3522871)) (node (node (lf 3825475609) (lf 8412724202890844700724) (lf 3825475609) (lf 3825475609)) (node (lf 105015911309487) (lf 7010456379322219577356) (lf 105015911309487) (lf 105015911309487)) (lf 132506789404841) (lf 123151744991239)) (node (node (lf 99517413499043) (lf 9372026973210245202010) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758980235) (lf 6493974574551758274586) (lf 13758980235) (lf 13758980235)) (lf 132507124957360) (lf 963883579015348302))) (node (node (node (lf 122887) (lf 1035941170838618140) (lf 122887) (lf 122887)) (node (lf 7583703085) (lf 1022420479572934678) (lf 7583703085) (lf 7583703085)) (node (lf 1108003719927611542) (lf 972886377472131142) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1024097)) (node (node (lf 2214731789) (lf 14362280022) (lf 2214731789) (lf 2214731789)) (node (lf 101717040857240) (lf 1022420481854636088) (lf 101717040857240) (lf 101717040857240)) (lf 6510338137) (lf 3342673)) (node (node (lf 120409073868947) (lf 9371873833230728282170) (lf 120409073868947) (lf 120409073868947)) (node (lf 499769) (lf 8560081960708442816524) (lf 499769) (lf 499769)) (lf 1958091) (lf 14630838362)) (node (node (lf 8486322024707295297670) (lf 9371981942711529554020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886822541) (lf 8560117997202043240474) (lf 130305886822541) (lf 130305886822541)) (lf 9224480056518695862450) (lf 1026943867054456839))) (node (node (node (lf 1384583) (lf 1080990361923141660) (lf 1384583) (lf 1384583)) (node (lf 12282405043) (lf 1022425977399590938) (lf 12282405043) (lf 12282405043)) (lf 104576584816600607743361050) (lf 3260687)) (node (node (lf 10134659219) (lf 139653278580836) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 124807321092158) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15101296800) (lf 3342687)) (node (node (lf 51129237069837) (lf 9371954907919625748556) (lf 51129237069837) (lf 51129237069837)) (node (lf 15369609413) (lf 972855591146553358) (lf 15369609413) (lf 15369609413)) (lf 16175177901) (lf 1135001673023848492)) (node (node (lf 12416524453) (lf 1022405085738827788) (lf 12416524453) (lf 12416524453)) (node (lf 1071970524325265550) (lf 7231952427191074488352) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7986798647) (lf 126452763656294))) (node (node (node (lf 1812062219) (lf 139649654702126) (lf 1812062219) (lf 1812062219)) (node (lf 103916265447573) (lf 1022438072430329888) (lf 103916265447573) (lf 103916265447573)) (lf 68725987057693) (lf 3277089)) (node (node (lf 810731505810817156) (lf 9372026947921477763116) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399665325) (lf 127558583386192) (lf 103916399665325) (lf 103916399665325)) (lf 9003074083391570215076) (lf 3187075)) (node (node (lf 6509830173) (lf 981897976518230094) (lf 6509830173) (lf 6509830173)) (node (lf 7047028805) (lf 8117360107336654782484) (lf 7047028805) (lf 7047028805)) (lf 16175194287) (lf 98964972961844)) (node (node (lf 26941055082509) (lf 1022407284896333838) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 6936768495413189017636) (lf 1728659) (lf 1728659)) (lf 2072827) (lf 14362001436)))) (node (node (node (node (lf 1335443) (lf 1135009369000722460) (lf 1335443) (lf 1335443)) (node (lf 105015240155303) (lf 1022425976996937748) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232775721031) (lf 101161378644024) (lf 52232775721031) (lf 52232775721031)) (lf 8523849849)) (node (node (lf 9961448974183116652550) (lf 123158993305676) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651925142) (lf 124805710479398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 52232909938767) (lf 3506491)) (node (node (lf 10805780631) (lf 9372026952319524274228) (lf 10805780631) (lf 10805780631)) (node (lf 105015844192430) (lf 6789122472035066576908) (lf 105015844192430) (lf 105015844192430)) (lf 8855486620552901755048) (lf 131950321729564)) (node (node (lf 8412526037914533249156) (lf 8855464099248444571744) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698504387) (lf 720660608143589402) (lf 14698504387) (lf 14698504387)) (lf 2023669) (lf 1144027564110495822))) (node (node (node (lf 1171591) (lf 1080981565829988380) (lf 1171591) (lf 1171591)) (node (lf 132503030849681) (lf 1022435872735952918) (lf 132503030849681) (lf 132503030849681)) (lf 12691792317210438467608) (lf 925793)) (node (node (lf 5436088337) (lf 126458467762266) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 124806918438968) (lf 1531963) (lf 1531963)) (lf 53332555800657) (lf 3227993)) (node (node (lf 119859250946194) (lf 1035930176930496570) (lf 119859250946194) (lf 119859250946194)) (node (lf 3825606689) (lf 846753702068322316) (lf 3825606689) (lf 3825606689)) (lf 1663147) (lf 16107233392)) (node (node (lf 7046766631) (lf 1144039658134372452) (lf 7046766631) (lf 7046766631)) (node (lf 1062962225558880396) (lf 990876586725834778) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8389566517) (lf 1144037459580928096))) (node (node (node (lf 1384581) (lf 138546787581980) (lf 1384581) (lf 1384581)) (node (lf 12550856883) (lf 124804905287706) (lf 12550856883) (lf 12550856883)) (lf 1126020867820241050) (lf 3227925)) (node (node (lf 10403111059) (lf 16107110512) (lf 10403111059) (lf 10403111059)) (node (lf 4094124061) (lf 1022435875822960708) (lf 4094124061) (lf 4094124061)) (lf 843875) (lf 3457383)) (node (node (lf 51129505521685) (lf 9298239989218691383372) (lf 51129505521685) (lf 51129505521685)) (node (lf 98530627489893313900199942) (lf 6936669407425293664276) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980484301) (lf 1008901982968873006)) (node (node (lf 15637881001) (lf 1022420478901846028) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412365) (lf 846764696245076000) (lf 53331750412365) (lf 53331750412365)) (lf 17114783927) (lf 1135039056419192944))) (node (node (node (lf 13624254603) (lf 139650057355316) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759972) (lf 1022413883442593828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101305051) (lf 3309861)) (node (node (lf 84023517546404981246148614) (lf 8412724199592309817390) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916332548268) (lf 124809334472796) (lf 103916332548268) (lf 103916332548268)) (lf 9076870068535266394278) (lf 3441021)) (node (node (lf 15033704600) (lf 1144027563506466894) (lf 15033704600) (lf 15033704600)) (node (lf 13490512069) (lf 846758100114833428) (lf 13490512069) (lf 13490512069)) (lf 17114718383) (lf 1008906381015384118)) (node (node (lf 103915728511141) (lf 1022420479036063758) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569923) (lf 6936804530807277813808) (lf 14698569923) (lf 14698569923)) (lf 2072701) (lf 16107044892))))) (node (node (node (node (node (lf 548869) (lf 1080958476085461020) (lf 548869) (lf 548869)) (node (lf 6936768500368374268044) (lf 124804099981326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832836757) (lf 882802289357127728) (lf 14832836757) (lf 14832836757)) (lf 1139548161054572732)) (node (node (lf 13624369291) (lf 12214796342) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 124805576261668) (lf 1499191) (lf 1499191)) (lf 15101305037) (lf 3457325)) (node (node (lf 1253401) (lf 6863008549512073887796) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 6789068428839538032652) (lf 4228341815) (lf 4228341815)) (lf 66528037642343) (lf 126452897726469)) (node (node (lf 11208532131) (lf 9371954913417183887446) (lf 11208532131) (lf 11208532131)) (node (lf 15638143177) (lf 7969822184643240591382) (lf 15638143177) (lf 15638143177)) (lf 62129454063665) (lf 1026922978548154426))) (node (node (node (lf 303109) (lf 1026932871938015260) (lf 303109) (lf 303109)) (node (lf 8781442908838841073806) (lf 1044959918052671508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415303) (lf 103360401899580) (lf 135804250415303) (lf 135804250415303)) (lf 1040505)) (node (node (lf 927820697673220230) (lf 119860592590926) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 66524279136309) (lf 1022424879364341808) (lf 66524279136309) (lf 66524279136309)) (lf 12913288357932669026382) (lf 3162439)) (node (node (lf 14563877013) (lf 9297996782744185028662) (lf 14563877013) (lf 14563877013)) (node (lf 4228358193) (lf 8560009903114404757516) (lf 4228358193) (lf 4228358193)) (lf 811051) (lf 12214902838)) (node (node (lf 56628540203047) (lf 9371981940512506298464) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 792718202181648410) (lf 44535388872717) (lf 44535388872717)) (lf 2023635) (lf 117656804851798))) (node (node (node (lf 335889) (lf 1026943867054456860) (lf 335889) (lf 335889)) (node (lf 1080961229026328720) (lf 1022407285701640218) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15101272265) (lf 3260681)) (node (node (lf 10805715085) (lf 126458870415456) (lf 10805715085) (lf 10805715085)) (node (lf 94905178115550791936065562) (lf 1022424880169648188) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6510288977) (lf 3473755)) (node (node (lf 18143888236557) (lf 8043708269816829296716) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 990868890144440332) (lf 13356277955) (lf 13356277955)) (lf 7315693613) (lf 17046741118)) (node (node (lf 7046832169) (lf 1135039055815180400) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784583) (lf 7010555469509138186272) (lf 52232238784583) (lf 52232238784583)) (lf 2007269) (lf 125353252028516))) (node (node (node (lf 1384601) (lf 11543707692) (lf 1384601) (lf 1384601)) (node (lf 33538930286629) (lf 1022418281220735008) (lf 33538930286629) (lf 33538930286629)) (lf 68725987057755) (lf 3227927)) (node (node (lf 83417800140907063963435012) (lf 8043564137036567134252) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094074925) (lf 1022435875957178438) (lf 4094074925) (lf 4094074925)) (lf 1876069) (lf 3457393)) (node (node (lf 51129237020685) (lf 8265105228598277226574) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489772093574) (lf 6789122476433113088020) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8523735143) (lf 1144009971924451374)) (node (node (lf 11611234467) (lf 1022438071088152588) (lf 11611234467) (lf 11611234467)) (node (lf 101553901283135817486237712) (lf 87967239110688) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8121032761) (lf 139646903238776)))) (node (node (node (node (lf 1335429) (lf 1144009971319816220) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 1022405086275698708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269854691524) (lf 8560280138883256778800) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 8523604031)) (node (node (lf 80999653353768227677749252) (lf 123157785346106) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091763) (lf 1044959919126413348) (lf 105015777091763) (lf 105015777091763)) (lf 1135030266232520908) (lf 3522869)) (node (node (lf 2214797333) (lf 9371765743541136310324) (lf 2214797333) (lf 2214797333)) (node (lf 8523341879) (lf 5903651734897633214476) (lf 8523341879) (lf 8523341879)) (lf 66527500738601) (lf 95666437472284)) (node (node (lf 55528894341157) (lf 8855446081551400173658) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893214411) (lf 846759199626461206) (lf 13893214411) (lf 13893214411)) (lf 1085498367919587504) (lf 112159112495180))) (node (node (node (lf 1351813) (lf 981897974504865820) (lf 1351813) (lf 1351813)) (node (lf 3288719405) (lf 1022408384944848918) (lf 3288719405) (lf 3288719405)) (node (lf 1108004270019068054) (lf 1044942872669454404) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 8389599329)) (node (node (lf 1140973581) (lf 139651802185806) (lf 1140973581) (lf 1140973581)) (node (lf 101717107974297) (lf 1022438073504071728) (lf 101717107974297) (lf 101717107974297)) (lf 6510338141) (lf 3211601)) (node (node (lf 7969822190145161576596) (lf 1135007169977974838) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 516145) (lf 7231916387398939181068) (lf 516145) (lf 516145)) (lf 1941707) (lf 14362386518)) (node (node (lf 8486285992611741450374) (lf 1144037459111116896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 7010591495007622332442) (lf 112713566560397) (lf 112713566560397)) (lf 1859795) (lf 1135026961791287386))) (node (node (node (lf 79791760605869320014184452) (lf 1144037459110920220) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3691421747) (lf 1022420479841370138) (lf 3691421747) (lf 3691421747)) (lf 52233044189211) (lf 3162383)) (node (node (lf 1543675923) (lf 139653010145376) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 124807186989116) (lf 105015911211163) (lf 105015911211163)) (lf 123709890961569) (lf 3342685)) (node (node (lf 33537051025429) (lf 981896877006602316) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 828740402130911246) (lf 1613893) (lf 1613893)) (lf 16175177957) (lf 1026915281966759980)) (node (node (lf 12416524455) (lf 1022398488668962828) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465414) (lf 8560081971703559094304) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8121147447) (lf 1080990363332509798))) (node (node (node (lf 1138699) (lf 119858445107246) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337380) (lf 1022425977802244128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 68725718605853) (lf 3178785)) (node (node (lf 99516071190675) (lf 9371783753541599313964) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107757) (lf 124809065988176) (lf 8389107757) (lf 8389107757)) (lf 128108474179749) (lf 3252619)) (node (node (lf 1318945) (lf 963883578008715342) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 720657310548230164) (lf 5973286983) (lf 5973286983)) (lf 16175194343) (lf 1008905281503756340)) (node (node (lf 12550758563) (lf 1022399588314824718) (lf 12550758563) (lf 12550758563)) (node (lf 1761491) (lf 8560280130087163756576) (lf 1761491) (lf 1761491)) (lf 1024123) (lf 12482723868)))) (node (node (node (node (lf 1204363) (lf 1144013269854748700) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169894) (lf 1022418280415428628) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098999269451923604) (lf 891813887597920312) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 140204511772862)) (node (node (lf 918828891447050372) (lf 139650460008506) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107859607) (lf 1022421580158320678) (lf 101717107859607) (lf 101717107859607)) (lf 53332690001999) (lf 3359035)) (node (node (lf 5972959257) (lf 8486511179185817124916) (lf 5972959257) (lf 5972959257)) (node (lf 140200551866551) (lf 8117261023746805940236) (lf 140200551866551) (lf 140200551866551)) (lf 132506789388489) (lf 125353251864604)) (node (node (lf 125906229436579) (lf 1135026961187274842) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893198019) (lf 6789122479731647971354) (lf 13893198019) (lf 13893198019)) (lf 132506990739632) (lf 1008919575289135182))) (node (node (node (lf 188423) (lf 1080977167783411740) (lf 188423) (lf 188423)) (node (lf 97318524526761) (lf 1022424877619511318) (lf 97318524526761) (lf 97318524526761)) (node (lf 1777753) (lf 118753564754000) (lf 1777753) (lf 1777753)) (lf 8121098337)) (node (node (lf 3288473613) (lf 138552827412566) (lf 3288473613) (lf 3288473613)) (node (lf 833265998702641304) (lf 1022421581366280248) (lf 833265998702641304) (lf 833265998702641304)) (lf 6510338129) (lf 3424599)) (node (node (lf 120409073868939) (lf 8486511182484352008250) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094042145) (lf 6936804511016068513804) (lf 4094042145) (lf 4094042145)) (lf 1958059) (lf 15033475168)) (node (node (lf 1384489) (lf 9298240002412830916708) (lf 1384489) (lf 1384489)) (node (lf 130306960629901) (lf 990876586591518746) (lf 130306960629901) (lf 130306960629901)) (lf 8121131109) (lf 1035951068523839584))) (node (node (node (lf 1646727) (lf 126451891093532) (lf 1646727) (lf 1646727)) (node (lf 12550840499) (lf 124804905173018) (lf 12550840499) (lf 12550840499)) (lf 104576584825607806998102042) (lf 3326223)) (node (node (lf 10403094675) (lf 15436021862) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 1044959920871243838) (lf 1548349) (lf 1548349)) (lf 15101264032) (lf 3514795)) (node (node (lf 51131384569883) (lf 8486529206778466173004) (lf 51131384569883) (lf 51131384569883)) (node (lf 8412634141899923931268) (lf 5903651739295679725588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16980484325) (lf 1144008872278605868)) (node (node (lf 15637749925) (lf 1022407284762116108) (lf 15637749925) (lf 15637749925)) (node (lf 130855776895118) (lf 8117396142730743578656) (lf 130855776895118) (lf 130855776895118)) (lf 7986667575) (lf 126451891093511))) (node (node (node (lf 9597722763) (lf 100067638165556) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 124805307940896) (lf 101716973625493) (lf 101716973625493)) (lf 68725718491165) (lf 3326241)) (node (node (lf 1237015) (lf 1144008871808794668) (lf 1237015) (lf 1237015)) (node (lf 139100906021045) (lf 1022438076188426328) (lf 139100906021045) (lf 139100906021045)) (lf 57731273252903) (lf 3219847)) (node (node (lf 10625756950164750401552) (lf 9298140911126400680014) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973352521) (lf 8560081965106489327636) (lf 5973352521) (lf 5973352521)) (lf 17114718439) (lf 1135006071070359604)) (node (node (lf 90673421238059478307651596) (lf 1022408384407977998) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698602707) (lf 7231952430489609371686) (lf 14698602707) (lf 14698602707)) (lf 2089211) (lf 14630469660)))) (node (node (node (node (lf 1597587) (lf 1144016568389681180) (lf 1597587) (lf 1597587)) (node (lf 97318524477583) (lf 124804502519828) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775720983) (lf 972878680890736696) (lf 52232775720983) (lf 52232775720983)) (lf 8523849825)) (node (node (lf 9961593089371192508422) (lf 131955086458956) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9076626847213796245654) (lf 1022435873809694758) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 69825364451415) (lf 3522875)) (node (node (lf 12416393367) (lf 1135006070466347060) (lf 12416393367) (lf 12416393367)) (node (lf 1144019321196298414) (lf 6936696424625011425292) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1049465172316979368) (lf 8926461980)) (node (node (lf 8412526040113556504708) (lf 1026943868396666976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698504331) (lf 7969714100451206758426) (lf 14698504331) (lf 14698504331)) (lf 2007267) (lf 1008923973335646294))) (node (node (node (lf 1237127) (lf 1008926169741606940) (lf 1237127) (lf 1237127)) (node (lf 132503030833321) (lf 1022438071759241238) (lf 132503030833321) (lf 132503030833321)) (lf 12691900407449987498008) (lf 3514795)) (node (node (lf 5436219409) (lf 131956025983066) (lf 5436219409) (lf 5436219409)) (node (lf 34638710399003) (lf 1022435875017654328) (lf 34638710399003) (lf 34638710399003)) (lf 53332555800609) (lf 3277145)) (node (node (lf 119859250946186) (lf 9298194943326812946490) (lf 119859250946186) (lf 119859250946186)) (node (lf 466993) (lf 882782499087351820) (lf 466993) (lf 466993)) (lf 9224444023323630321834) (lf 1089656)) (node (node (lf 3288670245) (lf 9298240003512342544486) (lf 3288670245) (lf 3288670245)) (node (lf 1062970472097464460) (lf 8560280126788628873242) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7852564533) (lf 1035953267681312868))) (node (node (node (lf 1646725) (lf 139646433427484) (lf 1646725) (lf 1646725)) (node (lf 12282388643) (lf 1044959918455324698) (lf 12282388643) (lf 12282388643)) (lf 9224362949183415074970) (lf 3277077)) (node (node (lf 12013756563) (lf 138554572243056) (lf 12013756563) (lf 12013756563)) (node (lf 8389107771) (lf 1022438074846249028) (lf 8389107771) (lf 8389107771)) (lf 1876195) (lf 3539303)) (node (node (lf 33537319477261) (lf 9372026965513663807564) (lf 33537319477261) (lf 33537319477261)) (node (lf 98531217821735768226848774) (lf 7010456383720266088468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16980484269) (lf 1080959577006932014)) (node (node (lf 3154485291) (lf 1022424876948422668) (lf 3154485291) (lf 3154485291)) (node (lf 62127843434573) (lf 846764697184600096) (lf 62127843434573) (lf 62127843434573)) (lf 16577781975) (lf 1144046255673950320))) (node (node (node (lf 10403045515) (lf 102266795671606) (lf 10403045515) (lf 10403045515)) (node (lf 9002857885867424759956) (lf 1022418281489170468) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123709890977997) (lf 3162407)) (node (node (lf 10256777044238889312262) (lf 1008901982096457774) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 138551150198964) (lf 1044959922884509788) (lf 138551150198964) (lf 138551150198964)) (lf 9076870067985174806694) (lf 3473789)) (node (node (lf 15033704592) (lf 8265123247394833252438) (lf 15033704592) (lf 15033704592)) (node (lf 14564270279) (lf 990873288056635412) (lf 14564270279) (lf 14564270279)) (lf 16040714415) (lf 1026920779524898870)) (node (node (lf 97318390243469) (lf 1022424877082640398) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832836819) (lf 7010591507102250238000) (lf 14832836819) (lf 14832836819)) (lf 114852565098911132447113276) (lf 983068))))) (node (node (node (node (node (lf 155659) (lf 1135001672419213340) (lf 155659) (lf 155659)) (node (lf 8707709976289488486564) (lf 1044959917650018318) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564237461) (lf 8117450194722365145136) (lf 14564237461) (lf 14564237461)) (lf 1139548160517701820)) (node (node (lf 7453250302387237781643) (lf 138550679928886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 1022435873675477028) (lf 31339772698647) (lf 31339772698647)) (lf 16980386013) (lf 3408175)) (node (node (lf 1677910037) (lf 8043600170231632674868) (lf 1677910037) (lf 1677910037)) (node (lf 4228341807) (lf 6936642381429482881036) (lf 4228341807) (lf 4228341807)) (lf 66527500755017) (lf 131950455947269)) (node (node (lf 11476967587) (lf 1026938370838528086) (lf 11476967587) (lf 11476967587)) (node (lf 5302231115) (lf 828744801116946454) (lf 5302231115) (lf 5302231115)) (lf 7583965233) (lf 102263507845178))) (node (node (node (lf 565253) (lf 1035940071326973980) (lf 565253) (lf 565253)) (node (lf 8781505959783715651726) (lf 1022401787874983958) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441649815) (lf 1044938474622943292) (lf 119311441649815) (lf 119311441649815)) (lf 1040497)) (node (node (lf 7600842263877932630150) (lf 123159127523406) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639543) (lf 1022425978875985968) (lf 8120639543) (lf 8120639543)) (lf 1843297) (lf 3260743)) (node (node (lf 12416458905) (lf 981884782378696758) (lf 12416458905) (lf 12416458905)) (node (lf 4228358177) (lf 6789140486433576091660) (lf 4228358177) (lf 4228358177)) (lf 109412288176133264657432618) (lf 12483338298)) (node (node (lf 88858040197222780681601030) (lf 1080987063925211232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132727140365) (lf 8117360110635189665818) (lf 51132727140365) (lf 51132727140365)) (lf 2023603) (lf 1135024762768031830))) (node (node (node (lf 598033) (lf 1035951066443415580) (lf 598033) (lf 598033)) (node (lf 1080961229026295952) (lf 1022408385213284378) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 15101272217) (lf 3293449)) (node (node (lf 11879456909) (lf 131956428636256) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124557991190806554) (lf 124807186874428) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 53332287299617) (lf 3490139)) (node (node (lf 33537319477275) (lf 8265069198701746569292) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624729795) (lf 8560280119092047478796) (lf 13624729795) (lf 13624729795)) (lf 8389501005) (lf 17046757502)) (node (node (lf 7046897705) (lf 9372081028500401651824) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 792721500716531744) (lf 44535523106831) (lf 44535523106831)) (lf 2007221) (lf 125352379449351))) (node (node (node (lf 1646745) (lf 138550008840236) (lf 1646745) (lf 1646745)) (node (lf 33538930286613) (lf 1022420480244023328) (lf 33538930286613) (lf 33538930286613)) (lf 53332555816989) (lf 3277079)) (node (node (lf 10182728842672787832836) (lf 9371729710346070769708) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094074909) (lf 1022438074980466758) (lf 4094074909) (lf 4094074909)) (lf 57731139018789) (lf 3482023)) (node (node (lf 51131384569877) (lf 8412679181188222074958) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489704943750) (lf 6936696429023057936404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7449927759) (lf 819754097153851444)) (node (node (lf 12550774955) (lf 124803965763596) (lf 12550774955) (lf 12550774955)) (node (lf 101553901350691461298454544) (lf 1044923081460154400) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8120901689) (lf 139647037456504)))) (node (node (node (node (lf 1597573) (lf 819754091852234780) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 1022407285298987028) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990910679371776148) (lf 891813886658396216) (lf 990910679371776148) (lf 990910679371776148)) (lf 140204310388927)) (node (node (lf 81000833945388945089052676) (lf 131953878499386) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091751) (lf 1022413883576811558) (lf 105015777091751) (lf 105015777091751)) (lf 53332690034775) (lf 3424567)) (node (node (lf 3825410069) (lf 8486430114392524308532) (lf 3825410069) (lf 3825410069)) (node (lf 8523341871) (lf 6789095450437302304780) (lf 8523341871) (lf 8523341871)) (lf 132506789404901) (lf 95666571690012)) (node (node (lf 88253503491431971867082756) (lf 9298167939321234718810) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980291) (lf 891795195900248086) (lf 13758980291) (lf 13758980291)) (lf 1085498367919587504) (lf 1135019265209892940))) (node (node (node (lf 1613957) (lf 1008919572671741980) (lf 1613957) (lf 1613957)) (node (lf 62125695688749) (lf 1022413882503069718) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076770979996205891734) (lf 990899676470018116) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1024121)) (node (node (lf 2214731791) (lf 119861129461846) (lf 2214731791) (lf 2214731791)) (node (lf 833265998702641304) (lf 124806381682736) (lf 833265998702641304) (lf 833265998702641304)) (lf 53332690051105) (lf 3244369)) (node (node (lf 1269787) (lf 1144014369366933558) (lf 1269787) (lf 1269787)) (node (lf 516129) (lf 792710505600253964) (lf 516129) (lf 516129)) (lf 1941675) (lf 14362402902)) (node (node (lf 8486322021408760414342) (lf 9372081019704308629600) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121509793849485) (lf 7305739400187512029210) (lf 121509793849485) (lf 121509793849485)) (lf 1859763) (lf 1144034161046044762))) (node (node (node (lf 1187975) (lf 1080989262411497500) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 1022421579353014298) (lf 3959857203) (lf 3959857203)) (lf 104576584825608357357961290) (lf 3211535)) (node (node (lf 1812111379) (lf 126459138850916) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150620029098) (lf 1044959920737026108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15101296856) (lf 3277151)) (node (node (lf 51129237069845) (lf 9298140910026889052236) (lf 51129237069845) (lf 51129237069845)) (node (lf 11953940561512800755716) (lf 828740403070435342) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16980517101) (lf 1080958477495304236)) (node (node (lf 15637749927) (lf 1022399588180606988) (lf 15637749927) (lf 15637749927)) (node (lf 130855776895174) (lf 6936804522011184791584) (lf 130855776895174) (lf 130855776895174)) (lf 8523800679) (lf 1080990363466727526))) (node (node (node (lf 1006739467) (lf 123156980039726) (lf 1006739467) (lf 1006739467)) (node (lf 103915996995733) (lf 124805307826208) (lf 103915996995733) (lf 103915996995733)) (lf 68725987057741) (lf 3211553)) (node (node (lf 10268876947) (lf 8855419034664868462636) (lf 10268876947) (lf 10268876947)) (node (lf 8389107741) (lf 124809334456400) (lf 8389107741) (lf 8389107741)) (lf 9003074085041039229124) (lf 3424633)) (node (node (lf 2214830105) (lf 9298122896727891165262) (lf 2214830105) (lf 2214830105)) (node (lf 7047028807) (lf 6789194534027151147028) (lf 7047028807) (lf 7047028807)) (lf 17114734831) (lf 1035926879402246196)) (node (node (lf 12550758539) (lf 1022401787338113038) (lf 12550758539) (lf 12550758539)) (node (lf 1794259) (lf 6789149506826970382372) (lf 1794259) (lf 1794259)) (lf 1007707) (lf 13690830876)))) (node (node (node (node (lf 1335435) (lf 1080963973643681820) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169870) (lf 1022420479438716948) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098999269854576788) (lf 8560181064089500958776) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 140204511707326)) (node (node (lf 918828891648401540) (lf 113263388508236) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015642742935) (lf 1022424878693253158) (lf 105015642742935) (lf 105015642742935)) (lf 69825498701911) (lf 3440955)) (node (node (lf 5973155865) (lf 1008905280631341108) (lf 5973155865) (lf 5973155865)) (node (lf 140200551866543) (lf 693631314737446924) (lf 140200551866543) (lf 140200551866543)) (lf 1080992019110461640) (lf 125353386082332)) (node (node (lf 125906229502117) (lf 1144034160576233562) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698537163) (lf 6936696432321592819738) (lf 14698537163) (lf 14698537163)) (lf 679987) (lf 113258758340686))) (node (node (node (lf 319495) (lf 1135020364117164060) (lf 319495) (lf 319495)) (node (lf 132503030849709) (lf 1022425977131155478) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769431) (lf 120952588042320) (lf 66526963769431) (lf 66526963769431)) (lf 991345)) (node (node (lf 5435957261) (lf 139652339056726) (lf 5435957261) (lf 5435957261)) (node (lf 101717040758936) (lf 1022424879901212728) (lf 101717040758936) (lf 101717040758936)) (lf 53332689952801) (lf 3178841)) (node (node (lf 102264984453258) (lf 1008908579166224442) (lf 102264984453258) (lf 102264984453258)) (node (lf 499761) (lf 8117396131735627300876) (lf 499761) (lf 499761)) (lf 1859787) (lf 15436128358)) (node (node (lf 2751782949) (lf 9372026978707803340900) (lf 2751782949) (lf 2751782949)) (node (lf 1062970472097464516) (lf 1044919782925271066) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8121131061) (lf 1080987064931844192))) (node (node (node (lf 1187973) (lf 131949449314332) (lf 1187973) (lf 1187973)) (node (lf 12148170915) (lf 1022435873004388378) (lf 12148170915) (lf 12148170915)) (lf 121510733373595) (lf 3178773)) (node (node (lf 12013707411) (lf 138553901154406) (lf 12013707411) (lf 12013707411)) (node (lf 4094124085) (lf 1022425980218163268) (lf 4094124085) (lf 4094124085)) (lf 123709823844512) (lf 3375461)) (node (node (lf 18143888187405) (lf 8855473095452583051340) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 6493947549655459119124) (lf 1630279) (lf 1630279)) (lf 15906676941) (lf 918829990421299246)) (node (node (lf 12416589993) (lf 1022408384273760268) (lf 12416589993) (lf 12416589993)) (node (lf 130855776862350) (lf 828750298675085344) (lf 130855776862350) (lf 130855776862350)) (lf 17114783975) (lf 1135033558861054054))) (node (node (node (lf 10403029131) (lf 119858847760436) (lf 10403029131) (lf 10403029131)) (node (lf 103915996881045) (lf 1044959918857977888) (lf 103915996881045) (lf 103915996881045)) (lf 12839366271999406604316) (lf 3178789)) (node (node (lf 10256632912558071889926) (lf 9371783754641110941742) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 139100906021037) (lf 124809066037336) (lf 139100906021037) (lf 139100906021037)) (lf 108203214782563847118798918) (lf 3375485)) (node (node (lf 10805772432) (lf 1008919574282502222) (lf 10805772432) (lf 10805772432)) (node (lf 7047094345) (lf 6936804515414115024916) (lf 7047094345) (lf 7047094345)) (lf 16040911023) (lf 1144013270325116980)) (node (node (lf 97318390292645) (lf 1022413881966198798) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 8117396146029278461990) (lf 14430134467) (lf 14430134467)) (lf 2056411) (lf 15033171996)))) (node (node (node (node (lf 7158066364012550996100) (lf 927853678659469340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155279) (lf 1022435872601735188) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106488855) (lf 8560280143281303289912) (lf 48934106488855) (lf 48934106488855)) (lf 1040509)) (node (node (lf 9961593105863934074886) (lf 13691191372) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 9076653868811560468630) (lf 1022438072832983078) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 69825364451407) (lf 3350935)) (node (node (lf 14563877015) (lf 1144013269855305780) (lf 14563877015) (lf 14563877015)) (node (lf 139650796044470) (lf 7010483400919983849484) (lf 139650796044470) (lf 139650796044470)) (lf 1080992019110232232) (lf 8053293063)) (node (node (lf 1368103) (lf 9371972933313251541088) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 8117288053041151606810) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007251) (lf 1026938371845161046))) (node (node (node (lf 1368199) (lf 1080983764853276700) (lf 1368199) (lf 1368199)) (node (lf 132503030833297) (lf 124804636852246) (lf 132503030833297) (lf 132503030833297)) (lf 103972048137830297584074776) (lf 3383707)) (node (node (lf 9731956877) (lf 14630715482) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550665770) (lf 1022438074040942648) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6510321745) (lf 3342681)) (node (node (lf 981886983751221386) (lf 9372026955618059157562) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 466977) (lf 76972122832908) (lf 466977) (lf 466977)) (lf 7584194661) (lf 1106040)) (node (node (lf 3825541157) (lf 9372026979807314968678) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 6789140497428692369440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16980549861) (lf 1080989263820882020))) (node (node (node (lf 1253521) (lf 1144052852273938460) (lf 1253521) (lf 1253521)) (node (lf 12282388627) (lf 1022407286104293408) (lf 12282388627) (lf 12282388627)) (lf 1126020317460381850) (lf 3326229)) (node (node (lf 14161240211) (lf 16912449656) (lf 14161240211) (lf 14161240211)) (node (lf 33539064504349) (lf 124807723860036) (lf 33539064504349) (lf 33539064504349)) (lf 1892579) (lf 3359083)) (node (node (lf 51129505521677) (lf 1135019264605880396) (lf 51129505521677) (lf 51129505521677)) (node (lf 7896134315035445444742) (lf 693635711844433940) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15906480301) (lf 95666438078510)) (node (node (lf 3959791659) (lf 1022425976460066828) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192783) (lf 855771896439357472) (lf 62128917192783) (lf 62128917192783)) (lf 16577781943) (lf 1144046255808168048))) (node (node (node (lf 11476787339) (lf 119858981978166) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 1022420480512458788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 139103322218715) (lf 3309863)) (node (node (lf 819738705199775878) (lf 9371954891426951331886) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 138551150198956) (lf 127558583386206) (lf 138551150198956) (lf 138551150198956)) (lf 1908841) (lf 3383707)) (node (node (lf 123156108083344) (lf 9298140915524447191126) (lf 123156108083344) (lf 123156108083344)) (node (lf 15638012103) (lf 1044916484390387732) (lf 15638012103) (lf 15638012103)) (lf 1974385) (lf 100064484589622)) (node (node (lf 103915728511117) (lf 1022425976594284558) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564352149) (lf 7231952435987167510576) (lf 14564352149) (lf 14564352149)) (lf 139104127525053) (lf 16912449564))))) (node (node (node (node (node (lf 1138821) (lf 1144008871808172060) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 1022399588717477908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16443449493) (lf 8560172052492199690288) (lf 16443449493) (lf 16443449493)) (lf 9335178535360133824700)) (node (node (lf 1155085) (lf 139650191573046) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 1022438072698765348) (lf 34638307581975) (lf 34638307581975)) (lf 139103322218701) (lf 3457327)) (node (node (lf 2214797335) (lf 819754096281436212) (lf 2214797335) (lf 2214797335)) (node (lf 8523341883) (lf 7010429357724455305228) (lf 8523341883) (lf 8523341883)) (lf 66527500754985) (lf 1089564)) (node (node (lf 8338730055520019054755) (lf 1035945570093285462) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107537483) (lf 7305757412386998288406) (lf 6107537483) (lf 6107537483)) (lf 111225344864161882050265136) (lf 1135009369605242938))) (node (node (node (lf 1155205) (lf 112158239719452) (lf 1155205) (lf 1155205)) (node (lf 8781505959233624260750) (lf 1022405086409916438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108004270019068102) (lf 972880879913992252) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1040481)) (node (node (lf 927837190414786694) (lf 13825409102) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8120639541) (lf 124806381568048) (lf 8120639541) (lf 8120639541)) (lf 53332690051161) (lf 3440975)) (node (node (lf 14563942553) (lf 1008906380142968886) (lf 14563942553) (lf 14563942553)) (node (lf 4228325409) (lf 8117306059743079727116) (lf 4228325409) (lf 4228325409)) (lf 1958125) (lf 13825515598)) (node (node (lf 127005875364007) (lf 9372026976508780085344) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458639373) (lf 8560081968405024210970) (lf 51132458639373) (lf 51132458639373)) (lf 2056419) (lf 1144031962022789206))) (node (node (node (lf 335897) (lf 1080987063388209180) (lf 335897) (lf 335897)) (node (lf 1080961228892078224) (lf 1022413882771505178) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1008925627905540248) (lf 3326217)) (node (node (lf 11879587985) (lf 15033368672) (lf 11879587985) (lf 11879587985)) (node (lf 105016045559987) (lf 1022435875286089788) (lf 105016045559987) (lf 105016045559987)) (lf 6510288929) (lf 3539291)) (node (node (lf 51129505521691) (lf 9298086866831360507980) (lf 51129505521691) (lf 51129505521691)) (node (lf 14161600707) (lf 675618015739559950) (lf 14161600707) (lf 14161600707)) (lf 8389500973) (lf 783720902088310828)) (node (node (lf 11342766245) (lf 1144052852273938552) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784527) (lf 8117360113933724549152) (lf 52232238784527) (lf 52232238784527)) (lf 2023543) (lf 1135032459349426276))) (node (node (node (lf 1646761) (lf 139649520484396) (lf 1646761) (lf 1646761)) (node (lf 31339638464533) (lf 1022421579755667488) (lf 31339638464533) (lf 31339638464533)) (lf 68725718605901) (lf 3326231)) (node (node (lf 10182836929063844724740) (lf 9371756731943835041836) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8389107765) (lf 124807858077766) (lf 8389107765) (lf 8389107765)) (lf 107598678076773038304280644) (lf 3424627)) (node (node (lf 51131384569869) (lf 8486466157483194499150) (lf 51131384569869) (lf 51131384569869)) (node (lf 1646665) (lf 7010483405318030360596) (lf 1646665) (lf 1646665)) (lf 7449927727) (lf 837768495663366196)) (node (node (lf 11611234443) (lf 1044959917515800588) (lf 11611234443) (lf 11611234443)) (node (lf 101553901350691461164236816) (lf 972865486751203360) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 66527500640313) (lf 1144052852743716988)))) (node (node (node (node (lf 1138823) (lf 1008905279020367900) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 1022408384810631188) (lf 1433647) (lf 1433647)) (node (lf 1098999269854691476) (lf 7969885253729721565240) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 140204511772910)) (node (node (lf 774698310208405636) (lf 12483231802) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015777091735) (lf 1022418281623388198) (lf 105015777091735) (lf 105015777091735)) (lf 53332690034767) (lf 3473719)) (node (node (lf 5972893717) (lf 981883682867068980) (lf 5972893717) (lf 5972893717)) (node (lf 34638576148527) (lf 6936669403027247153164) (lf 34638576148527) (lf 34638576148527)) (lf 132506789404873) (lf 117656804573212)) (node (node (lf 88255274378863047984037892) (lf 9371954915616207143002) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698520779) (lf 82469680971798) (lf 14698520779) (lf 14698520779)) (lf 132507124990128) (lf 1144026464464650316))) (node (node (node (lf 1105927) (lf 1026933971449659420) (lf 1105927) (lf 1105927)) (node (lf 7583703087) (lf 1022418280549646358) (lf 7583703087) (lf 7583703087)) (node (lf 1108004270018969750) (lf 108857960038470) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1024113)) (node (node (lf 5435957263) (lf 123159664394326) (lf 5435957263) (lf 5435957263)) (node (lf 101717040857256) (lf 1044959919931719728) (lf 101717040857256) (lf 101717040857256)) (lf 53332690018385) (lf 3260753)) (node (node (lf 50031738724379) (lf 9372080996614564446262) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094107681) (lf 8117360102938608271372) (lf 4094107681) (lf 4094107681)) (lf 1958115) (lf 14630821978)) (node (node (lf 8486322024707362447494) (lf 9298194966416557129828) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 121509793800333) (lf 8117396139432208695322) (lf 121509793800333) (lf 121509793800333)) (lf 1728691) (lf 1026943867054456837))) (node (node (node (lf 1253511) (lf 125352379449372) (lf 1253511) (lf 1253511)) (node (lf 3959873587) (lf 1022424877887946778) (lf 3959873587) (lf 3959873587)) (lf 104576584825608357357895706) (lf 3244303)) (node (node (lf 1812127763) (lf 15301804132) (lf 1812127763) (lf 1812127763)) (node (lf 9224218816401005428890) (lf 1022424880303865918) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 123709823844512) (lf 3318163)) (node (node (lf 33537051025421) (lf 9298167931624653324364) (lf 33537051025421) (lf 33537051025421)) (node (lf 13758963909) (lf 8560117990604973473806) (lf 13758963909) (lf 13758963909)) (lf 16175177933) (lf 94566926450732)) (node (node (lf 11879653541) (lf 1022401787203895308) (lf 11879653541) (lf 11879653541)) (node (lf 113813011087502) (lf 7010591498306157215776) (lf 113813011087502) (lf 113813011087502)) (lf 7986798679) (lf 126451891093509))) (node (node (node (lf 1812045835) (lf 138550143057966) (lf 1812045835) (lf 1812045835)) (node (lf 103916265447589) (lf 1022435873407041568) (lf 103916265447589) (lf 103916265447589)) (lf 53332555702301) (lf 3244321)) (node (node (lf 12147957909) (lf 9371954890327439704108) (lf 12147957909) (lf 12147957909)) (node (lf 68723570810925) (lf 15234482256) (lf 68723570810925) (lf 68723570810925)) (lf 8707908163813707907236) (lf 3449251)) (node (node (lf 2214830097) (lf 8265123242996786741326) (lf 2214830097) (lf 2214830097)) (node (lf 5436416069) (lf 792714903646765076) (lf 5436416069) (lf 5436416069)) (lf 16175194319) (lf 1080962875541815348)) (node (node (lf 1417261) (lf 1022405085873045518) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 6789194542823244169252) (lf 1728707) (lf 1728707)) (lf 1007675) (lf 13825064988)))) (node (node (node (node (lf 1597579) (lf 1080966172666970140) (lf 1597579) (lf 1597579)) (node (lf 97318524510351) (lf 1022424877485293588) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761367) (lf 990893079265935416) (lf 1761367) (lf 1761367)) (lf 1148555360443678910)) (node (node (lf 1171471) (lf 119860458373196) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 1022425978204897318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 69825498701903) (lf 3473723)) (node (node (lf 10268893333) (lf 9371954894725486215220) (lf 10268893333) (lf 10268893333)) (node (lf 140200551833775) (lf 8559982881516640485388) (lf 140200551833775) (lf 140200551833775)) (lf 1080992019110461608) (lf 126452897726492)) (node (node (lf 8412490009117514285188) (lf 8486529217773582450784) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893197963) (lf 7010483408616565243930) (lf 13893197963) (lf 13893197963)) (lf 111830139851395718072385586) (lf 1135020364721520718))) (node (node (node (lf 581639) (lf 981902372551442460) (lf 581639) (lf 581639)) (node (lf 132503030849705) (lf 124804636737558) (lf 132503030849705) (lf 132503030849705)) (node (lf 12691900407449987498056) (lf 1044956066809086032) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 991329)) (node (node (lf 3288604689) (lf 123159932829786) (lf 3288604689) (lf 3288604689)) (node (lf 101716906541208) (lf 1022425979412856888) (lf 101716906541208) (lf 101716906541208)) (lf 6510338081) (lf 3211609)) (node (node (lf 119857170497674) (lf 8855473085556978401338) (lf 119857170497674) (lf 119857170497674)) (node (lf 499745) (lf 8560117989505461846028) (lf 499745) (lf 499745)) (lf 1859755) (lf 16107217008)) (node (node (lf 3288670247) (lf 1135032458745413732) (lf 3288670247) (lf 3288670247)) (node (lf 990904631520952460) (lf 972862188216320026) (lf 990904631520952460) (lf 990904631520952460)) (lf 8389566565) (lf 1135030260326170720))) (node (node (node (lf 1253509) (lf 1144046255204073500) (lf 1253509) (lf 1253509)) (node (lf 12148170899) (lf 1022438072027676698) (lf 12148170899) (lf 12148170899)) (lf 1126020867820241098) (lf 3195157)) (node (node (lf 14161191059) (lf 139653412798566) (lf 14161191059) (lf 14161191059)) (node (lf 4094124077) (lf 124807723745348) (lf 4094124077) (lf 4094124077)) (lf 827491) (lf 3457381)) (node (node (lf 33537319477269) (lf 1035940072535146572) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630687948871) (lf 6789095454835348815892) (lf 56630687948871) (lf 56630687948871)) (lf 15906676909) (lf 981880385204600878)) (node (node (lf 15637815465) (lf 1022418279878557708) (lf 15637815465) (lf 15637815465)) (node (lf 1071970524325265550) (lf 8560118000500578123808) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 17114783959) (lf 1144040758115811430))) (node (node (node (lf 11476770955) (lf 12080578612) (lf 11476770955) (lf 11476770955)) (node (lf 6936804533563976614036) (lf 1022408385884373028) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 12839492374438441746460) (lf 3195173)) (node (node (lf 10256777027746147745798) (lf 8855419035764380090414) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 139100905971885) (lf 1044959922616074328) (lf 139100905971885) (lf 139100905971885)) (lf 108203214782563847118798886) (lf 3416479)) (node (node (lf 123156108083344) (lf 8855473096552094679118) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047159881) (lf 8117396136133673811988) (lf 7047159881) (lf 7047159881)) (lf 17114718415) (lf 837769595174993974)) (node (node (lf 97318390292621) (lf 1022418280012775438) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 8560118003799113007142) (lf 14430134419) (lf 14430134419)) (lf 2056379) (lf 15435874332)))) (node (node (node (node (lf 106501) (lf 981896874993221660) (lf 106501) (lf 106501)) (node (lf 131403519221903) (lf 1022438071625023508) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232641372183) (lf 7969885255928744820796) (lf 52232641372183) (lf 52232641372183)) (lf 8523817073)) (node (node (lf 113811198713999) (lf 138552156323916) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515577) (lf 1044959919260631078) (lf 1515577) (lf 1515577)) (lf 69825364418639) (lf 3547567)) (node (node (lf 10805780629) (lf 9372080995515052818484) (lf 10805780629) (lf 10805780629)) (node (lf 139650796044462) (lf 720652911562194956) (lf 139650796044462) (lf 139650796044462)) (lf 1080992018976014504) (lf 139646903238684)) (node (node (lf 30239724216359) (lf 8855473106447699329120) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 720660609083113498) (lf 1679437) (lf 1679437)) (lf 2007219) (lf 1035945571099918422))) (node (node (node (lf 1630343) (lf 119854821228572) (lf 1630343) (lf 1630343)) (node (lf 797232803100295312) (lf 1044959918186889238) (lf 797232803100295312) (lf 797232803100295312)) (lf 12691900407449987383320) (lf 3211529)) (node (node (lf 10805715087) (lf 138553095848026) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124558541550665754) (lf 124806918553656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 53332555735073) (lf 3359067)) (node (node (lf 981886983751221386) (lf 1144016568390189114) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 401441) (lf 1044912086343876620) (lf 401441) (lf 401441)) (lf 8389501029) (lf 16912523388)) (node (node (lf 7046766629) (lf 1135033558257041510) (lf 7046766629) (lf 7046766629)) (node (lf 1062970472097415308) (lf 6789194540624220913696) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2072821) (lf 1080989263955099748))) (node (node (node (lf 1384593) (lf 123156845821996) (lf 1384593) (lf 1384593)) (node (lf 12550824099) (lf 1022408385615937568) (lf 12550824099) (lf 12550824099)) (lf 1810525) (lf 3162391)) (node (node (lf 7748434236364146507923) (lf 17046683768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064438813) (lf 1044959921273897028) (lf 33539064438813) (lf 33539064438813)) (lf 1859779) (lf 3457387)) (node (node (lf 51131384602653) (lf 1144026463994839116) (lf 51131384602653) (lf 51131384602653)) (node (lf 8486430125394151096454) (lf 693635712783958036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584211047) (lf 1135002772535476270)) (node (node (lf 3959808043) (lf 124803965648908) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192781) (lf 972865486348484640) (lf 62128917192781) (lf 62128917192781)) (lf 16577650871) (lf 138547391594616))) (node (node (node (lf 13624270987) (lf 123157516910646) (lf 13624270987) (lf 13624270987)) (node (lf 9002857884217955877012) (lf 1022424878559035428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832853197) (lf 3375405)) (node (node (lf 963853893275631750) (lf 9372026949020989390894) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 138551150149804) (lf 5682263784414951669772) (lf 138551150149804) (lf 138551150149804)) (lf 62129454243941) (lf 113258757996549)) (node (node (lf 123156108083344) (lf 1008923972329013334) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564270277) (lf 990873288190951444) (lf 14564270277) (lf 14564270277)) (lf 7584161873) (lf 1135007170581987382)) (node (node (lf 130304007577741) (lf 124804099866638) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832836805) (lf 828759094768107568) (lf 14832836805) (lf 14832836805)) (lf 1139548161054703836) (lf 17046683676))))))
set_option maxRecDepth 524288 in
private def p18573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa02357c0c518ad139e26b84e681c7008407144f589b213d20c7c023031d0636011818c8117007c045408d803e023207cc03301f103de01980f681f700cc07d40f5806603d2073c02101cd02660188098813700c404d409d806202720d2c035034903a601080e8869b00941a640e5804203921acc03706b10d6e01b835a8d031bdc34046518dc21942352c6e10d5d1a7e37086a48cb31bac32c468b8d3e1a2a334c6d30cd1149637285248d9f1b9437146cb8dde1bb2344c6ef0d111a7634e86d08d931a7436546bd8d3a1af2358c69d0d6119f6367867c8cf31b3c33c467b8de61b22323c6f10cf5165e37485968097191c02546458c8a012a31fc63f00950b162f782c4857f17bc15f42c38bde0b0a2fdc5eb0bf5113e2f6844e889b17b422644518bda1142274c4d709d1337e2a78cc69997153c665441583c210521f7c5f307dd323e2f88c8e8d7f17cc35f46fd8af21bf236ec5f30db931c601d8c70811f03140474c77807e31da639c5f718e5317e0148c5e98c700a463141a9807a06a20d5c03d035506b601e81ac836300f40d84361807e0d821b2c03f06c90d7e01f835e86bb00fc1ae4363807e0d8a309c5f30c2518562f986148c2f17cc30b4c3b8be630ea0d7c03d035d065e015819688b317d422c42d18bee0b4222ec5f508b9115e2fa845688b717d422d4c398bea30e2301c5f10c05024e01380928123009c048418789c2061a078c02901e1029601c80a489f7137427d40ff807603fa080c03b0201029e01c80a6814300e405040a38072028a04ac027012903f601d80fc89f3137427c4199805606620cdc02b03350d4e0168352859b17dc16642cf8bee0b3a277c4db09dd13c626d84f08c0f17c430346058be21812300c5f10c0117fe2f885fe9987154466146c5807a1b12634c02d18d1183e2f9860e993702ec64d4cdd8d5a0f9a64dc369193501f6050807d00fe14ea1a3c36109be0d1c2d843f58a6e07b40f585b107ea0fdc00e4bf98a6e14d40428c8097832fe45e6833b17812fe619e833f17f1336e01f842899b3138429b8199040d335e19d833f17a933561f5841099a7049c0bf4cd18ade333e1c583d2999b003c008813689ef13642b385d1034613da341c6e50d05332e013802d077d33260a48a4097db0d5c57346db8ade0f52348c30904960a8426b85670ba2068c5f6828909fa1a4427b869f0db50af60ef82bc987b077c61e4cc78ade163a5cac56b0b15184618986109637330458d8149172933060a08155161d325e64b8cc0998b077416b82bc9987009c015823503c2081a660c24b05420a2265fc5330b1d32f634386969897312c2cb4cbb836a2a7a65cc217043a0b425fbc56f0b112fce02a8059047d18462b6861097db00ac0168bed17ee13945f94cb78c621ee236bc6e50dad32d62f985f7043a0c7a659c56309e919063758641009519ce35881730d3a19ca64dc3e51936012a653c04b194e063210cc219035532ae35a865f8de2197a331c1731956198a32bc6f30cad1a36377868c996316ec373c6ef0dce165a35cc6eb0d7132be335864b8de2192a656c1730d7232ae375866e88a732ac229897c9957126c24f89728c931bcc3244ca9824e031c0344ca78cee18fa652c43f0c87012c32186ba9947012c1f38c9b99361902650c3730226131421f8c9f87ce327635c8c9b8dd61ab209dc12900d104e609d80130271114e24e896c882b08d42b8822485830b0434d8452881b10342ce84148d371a6c34f86c698fb17d463e4c7b8be231ea359c6ef0d6530e61f68c388b2b17bc09784690b29326634f869a992f1a3c36cc6e50db10af62f783030579325603382469927320429d4c9186ae13d2647c54d0c0132360ea82b699170e040344c898c86012a37ec5f7062a185236fc54f0b11149636f85248d7f15b4307442f8dfa1afa1f8c06100ca05da1f7c56d0c29090e1f783f100390906121805f048110a621785a308510e5e1cb83930039321e24284d0990b0e2c63f46dd8bae183a18bc3170c211b1626e84e1035518f631e86dd0a4918ee31d86c487230e441c6801c9907006c09b434981060d2406e801c9903137c270801c98ff157463242bd849e0af263ec5bf090217fa63dc4850b7e17fa63cc129056d1bd635f86fd0de91a1e37286868c871b843214c7786860d7a156c02b038e060c0cc4281851e0ab213bc2770b3e0a0263ac0c702fd023e01381fd011d035e32b86f30cd9035606b80d50b6131ce12982cc98e303f42ef80fe98df00a4128825d01e105ee2ee817a98db00a4090806898d7171413d4c6989b6137c1a94c6794d60da45364c658bee079429d4c6381a603c2630c3190af20c7262fc0d3024203c262ec38f0a75316e092817498b300fc1be806897cb16042c28be498af07f41234c5589ba17cc2ea85b098a7030c0ba4c51804e023a33bc6f30ced31360e38c4c989f04940be4c4d807a060c0d646a38de21a8a2cac2c30b2a1142625c6e70dde1a52621c3ed08f217d462146938dfa1a4a624c25304fd13b626d84ec988f198c375864e988b177c2d84c43872a115a158c5f5056131060ca8c3f89b60d442784c3d849a0af2354c64b0de21aa2158c39507e61172157c2b100c60aba0bdc4dd0aea069c27d417982f201740bd4c3b8bb2185a61cc48108ad145e02e8063048d145628a80670a2d) (ReplayFast.packedGroup 6 0x30ec6c4815d13c2179c4eb4d89957a179c5794d7b9b0e158c10a82f70ab636246bd8d7783aa0adc032812918d235da6c4c53709b613841038a11189d361e2b18d71042a156c0fe8d87067e2aba6c3c52f09b613742c58d859332265c284899e9333140428189988ac735c417b852f0a6a136c26e855b0a2a158c28d806507020adc2c781fd0772226419e8d8395722ad41d189d69b03004c0484d7f9492290c1338a089afb13945344d7b867a2b026bcc037006628d26bbc5ab0b3635cc69684108ac7136c26e85630a2935ce6b98d758bc2178c55d4d739582179457b4d718c6e08526b7c3830a3535b626d84dd10a214044264d6b9ad6131425f8af29ad72bb425d8aea987b325c61e423d847a163a634cc9118d130f653684c314dd19f626d84dd0cfa30f44d04c97898e1324575470d8ba20c2427b81a3192d1c2e385870d00d1158e02f8063047607640bf89a0842b08542b1862711bd35a611d81d90b15359e2ad85fe91f70a145134855805223ea429c05500ae05fa427c4db09ba213c42a84ff10a5146626d84dd00a6014428c4d6595f629d40a38159122a296c511804f18c5356e6ad89e302aa287a6adc15902ba272a627cac106722aba61dcc3b14e2278c0aa8143143e356c52b4c3b987627440a38159139e356c4e54c3b82ba05440b18a411ab6282a423c84509fe211a493c927024a01540bf491595f6051c48a4bed95e216145574a3d893e2292508c1d10331269619f8a10934325d44bfca63067629824bac33d067e2a8249acae715ea107451e49278da2313a376c3c50dd9245652d8afb02b2057451189e711f7034c375c07519011b4602f80c701861baa2e6c59b0bfd158e2d0852f0c1d085661d89a50a5e156c10a84fd0b11085626e85a11876269435f89ab05ea24d449382f7122a0b4c29784db0ab608542b1837d0b99158e2d086bf135613744d0856312ea1b444bf849f17d91b462d0852f0b56136c26e855b084e0e0c2e6c51b0476163a2b1c52f0a6a0f3210ac4dd1342158c2e6852f0a6a162c57e8229046a23ec36986970d0e1b6410a86d1012e0d541e483d712e930ee2d0852f0c1e18944d549278606249c1808305060e23ec4d585791875358e3218438872b0e541e94d61839606b2648c5bf1921357e0628c5088430fa42104d5d89e2074c2764d5b8246318a6acc0c50771355e06183ba9aab02fc6734d0588220ebc20745bb8a9a164e1798d048a8b0fac2dd444d889a119c2a241af831606ba2c8c5930a4e1642372c4d90dc9354e4c3806119a5184e2eb8612987f170c61f429783560a5a698c1cf047d31c6286856b0b1131be2a68c7a8d4315b436e463d8c7a19fa0d7cd31049606ba345c2510b61060e0c181a88abb1574345467387d6111a326c1510c990efe08b80f10b8a03f46388c6f0b610ede05f817487670efc29583b6875b0ecc1d6853a84bf02e433983e083d7097c0f582ce8cf319e4350464781721ab41f083c11a71069632381a5041e02826a8c15501c9353e066814101c9353628e83d58a96146a1e7c3cf07a9352e28e8063088d35260338d4780ca0ad26a2c05d088d34460318d1088ff0e3c23f4ccf8aee333a6a1c5270a620eea4c3c127088d177627f898686db0db4320457580ce09120d3c5dd0aea069c27c4d418ab6170430340db81b616c269fc0cb01c934f6071800501151b3632886cc9a7701d4048464d80da026c04686490c99345e0718d1701ed2f0e5e7833b178534e603980bd014534de2d685a1053534d60e781989a6707440cb4d3184960a841354d2f88ce11ac4104c8b805a322a210c5c9086a12342104d2d824209c415b4d2b80e2026a694c37315e1349e090827e9a4b2b8c54d84f315ed348e060821d196a01f210ac1df04291bc61bc86f0831b06040c64d2183f6065a68fc21d018208fa68ec1e51a3a343a622c5f704b2311268ec59f059d0c4612c83109a37030c04a4d198232040268bc6570cc1345603d81369a2706fc6444d1180ba0912188c31103d20b42687c55b05ea1802686c0d901fd342e09c8b969a13176418986169a0f156c30045bb8b8a16c2274c18b0b7613a2682c5c10c010c5e2ec8579062d340e0f082089a0307841124c4183c214ea2dcc3970a75151e2dc854718811bd6039801c8a8b151437a4cff822e03f2649c1a30425310617785fa8d17170c6204597849e0afa0d7c68b0b2d04ce0e581ae826304cc09882cb192533f6030835299f7049415a4cf984a609ea67bc2c9027133d60f282cc8487079463941ed83d607b41214cf380ee314261ccc390a5631f2678c5d50ae6183a243c48719b133be1f5840a99db0d4c2054ceb82ea134a674c5530b7a17fa673c07b014119f60ec85188c8b191433e81a499cb12142074ce3824203c2670c1e90599035606a80f08deb1bd42fd4cd98ab217fa660c07b014511fe23f8cb987da115a659c5790c2932862a98c7a993715dc36e4c918ab212242ff444d87d2119c1c3844c98af14c43074c3d83ae146237bc38908991a9e35386b308411bce06080a6879f14c41e746f186860d82377c5770c1d1bb601b8c9a858317bc160407d807201f2375c4db19b116561c385948dd302e465046e58b9e3242308c5f30c210c5e2f983168dc717dc65c46e182ae3302369c5ef18791b4626c8cb2843300f410c42818236)) (q (ReplayFast.packedGroup 6 0x78c0c3480585b20b5c4024dd786fe133a62ec54f18b93756044854903e5374e031805d047d37460ea823e9b9f036406e49c382962e4a495c1e504a60bc4167424385e2090a484c90912360a844954909854a24224ddc9c3136614044dd43b18a1226fa1d5c3ab076214ea6e6c38708a1320e0ab815b1605082e10280750415303e062809496e3075415a4b6185d20b944734b5596e22d540ac8b60978f005c6414b9180c201940ba4b6196aa05345c84b5596aa051c5b04b71978e2dc40a08ba491cb303c47288f0966b2ddc5d781491669242e485891d054224b25f8c2e317e1306e0638174981f08c411588fe9707306c5c1841f181d26c628189b09b97020c03a83ba92170a9c152890a9abb08241488d0091cb08bc472422d811208b2276cd5d0a3a13b2484c2a7121119a615a827c82d31a5c34c86830cd207cc19f81688d1f01d4049468783be093c0d1828904261a1c3474dc983d231ca1fcc0d101fd0e3e1c7854f02610e6e1cd801c87330fe41cc8456830f06440c34dc38ade0f4a6e0cdb303d536fe0f085510a750d761be835c9b67005400c8136845b08b40ed863d03e504c62fb813081af042c06b4003806e000a1fac5f707e90d1e01f83469b630dcc6e1411586ee0452331c0cf0cc5128e03884a2895b12b46c64d97820e36ca326c0ab0c990efe06883be9a970e0c6a54d9586ee37026c7c0af1b2935d60578d969aa306d46ba48f9822623e2375c0270dd535360858d509a5f0e0c6a6446388c634ba690c1d31b6106360da818c8dcb15943724c718a9631c268ec2f51a39340e0e78d208433072410c46af83aa1aba308c5d90c2131de0398d8e8307071c0c140a5817a029233cc37918ed095e12b8dbe887705545ba4437846a340a1b8c5d90d7d04ee0ea813a869b10dc024843a831f0dc4272809118a20e7c0f7834d0cf2063a6d8c3811b61063e0dc84e50302063a6e3c56f0489371629583d29b8712bc1e383e0822b071408a86409b8304542f3843e9863031461840818106020429d4dbf84aa007210bc2171b7b030403e4dbb916a22ac24c88c09b73047c0ba4d4580c2351215fc2dd057d30c603a8c5096a32d4461983c518612fc60c58bf09a7f041469f40dd82360a3c07e40db81ba036a6dbc27f055d30fe0368db68aab14542aa8c3e9b6f02ac04644a18952112c2504da580c636926cac0711b2936d62f0843e9b6705040b9420d899605da101c2030a5a08326d8c4eb0a3536be09482b49b5b0df41b04dab8afe0f9a366c3af0121128e05783c70952112c04d86cd094536360858d8c8cc7041c33180f69b530dec1ae447787ce18bc23b4d8d81963632148c073017a0242145c291051616c26d3c1d318b1369602f817488b30fb422c47458e8a1d0c0344da38aee18521b6c03706d93686004801100d1367e1b483c307c134f63248d3c9b3b017403086729b37022c00280e49b33076428d4d4f8216353a62fc27118bd01de03b80790a75365e1e3809a9b2b0f1404d4d35804234d211ec5510479364e2428d918b7e180a6c7c0bd18a135061f584308da70b5418286d2843f0bdc6a04217842e087c29d4d138046042401983771a2503d608380cf0cc603d2001c69f1912000c1ac4d8d82b2035e0b980d701c92bfe03880988dc31b8457f81451609362e2e085bd033105be2ad859b02de1802102c205041603140484d87883a28fa423c07b1901210e42388429af729542628a528dd730ec375426584ca29ec5588269142535de05689fe9adb160c536490d89e6243265dc105019603d21b7cd6d15be0dbc5784a7794ee32ec5454d7584d206326b8c1130216287269acc890cb603924c4c0bd00e60282037c06f0115261626d84e11a69177626d84dd131217744c2426584ca28541318a0c84cb09941338a7c9a4f0abc69382b494ef06fc0dc8a76804b00940118a7e9adb0dd41b88ad6994f06046534d69816202e44ef4d3d8cae34f2655c8250a02208a63cc0c1043a09124d0c9a113b2055450a49a182ae268261dc00f009a0242546c84514b509ce13981a094232bc42628af6814b01cc05249a182b6272a4cfc99f155e06dc54f499f838606e45464999943a131450d4977878613cc4bb499794da0504529497f80be017415b492784222812489c06500ce0ada488c583155523e6083810b1472158c50e4853823205d2427c0f7195610e2422c84f0c6a35b23d8c6bb087d1ebe631804f10a9158e08b80d101e1141619e89d082df05bc10ac55b18f505be26d84dd042a05bc282856302f2298c53a87af0a360e0c2f28a6e8f5f05bc282856302f229d40eb897e8da30da431f45638a0a05bc6b8821505ee156c27e856314c6214c3688cd31ae5158e26d84dd0ac6140415389108ac70a9c489450582de35c410a82f70a5e136c26e855b124e158c53a8505132e14242c4899e8a0b05bc2ad82f7124e08542b18a751ae214122b1c4db09ba076428d8065056d141629784db133217846b48c7914dd05be10a82f70a6e156c2b18d8702de06846bb82068343136c2708a1082df08546b88d7b108a05bc0b68d8702d60bdc26e8c3b1aea268420181f90342244c15389d702aa284a0d0c4db09ba13840f785010a0a141c4cc89110f621ebc31f823b046a0a9c33b81ab11f229ec0c781a1151d211626d84dd108a14044214c3b82d6) (ReplayFast.packedGroup 6 0x26c44dc41f989b613840fc8919839e065a478c52f0a6e0c7c1db82228b2729d46b68a60857323c448c82b9127a14a42c989c491e3098471581a111e138be265817891e3136c4da84dd137a145446c8501138a2a2c0b7818b11e10ae615c8e2b9c4638a626d89b509ba26f4294859b11b214046b98ac1138a17fc19e8ce514ea132c4d342b99c52136c4da84dd137a38ac42b82b89c5b16ac2cd8baf86fe103a472c0051a99215e35781d509b626d426e89bd0a2a23646968501144627144f3816f048e031c53a815510ad0ae615c84db136a13744de8e2d0a2a236428084db136a23940d089191516062c478816f05f52396557852f0a6e09bc54589c502de23c447281f1175e279a4e2c8d90c5a2712716ce2909b626d426e89bd1c5723642808515159938a616b82db11e205bc4e24e279ae62362423c0d9108d389621283cc9c47136c26e8514924f249c54f4e218c5e215a70fc623118d387631c88ee9ba31f8c3f3862b0f71339631b863911b133661f584410b7e33924e3cdbf19b2271a6dfc62f19791a2634486271b7e18c44e34685818e3742340c6810d0926764da8639133926b64d68639138937162938dc49c3718b43f14c4587d616fc6224e198fc618b43f34e178c4618743ef439b845608c43ad4135827204d41f680150735383e2b7803f00720e2c1e84e0d86f60f326d3c02b1b4d377601d803f086133fe31b88d8997b18b446c45f5812202542a8807689f7034467f42138ace084a27cc5f51bba11721aec4dd09b6146a1a2c5410b6e119c2fd42bd89f613e41a2835c84270c3c15e81a3197a084a6fdc2790396349a6fbc0750039206e703881b05da25026f3c5c5005600a413e46698b8a0164015802900ae19a26e3c37d06bd10de2a884369b7b15c411a8dde994f04e469d81e5041126ce28d8590872b15bc1ca46e589fe234a361c6e50d8526ae30f89b29277140c27f89b6927315dc1e6493786f60d82499c939126624ec63d893b0a9a26ac49b49398c6e24e249dcca71275365e2358168995f0fb423c8456994f18b449c4bab8bae2d56307852718f526ae31a893893530f4c1c98dac930706d4653491780da026247fc035191123f60608dbd1b8e029a37bc62f0c6a2162346c61d0c462162344cdbf135218744d545cb86fe00b401c80c1027516760fe8c30815b02b46cb8caf15fd13de47082ef8c5a237a16ac2f50b390afe15f86371c1a31bc48b42c5812602543478c0f1a36004c02e80f116a90afe316891e8513004c02e80f084d716fc68741e18a8e0bbc0c58dfb0df105a61f484990ded04f647f8dbf11fe04f40f086230ad609ac2a68637192231f44778951131e0774662812f02d109ae47f86230c6e379a0f0c623031318dc425413d91fe188c09e85b50c6e37bc48b413d8ab605bc2df85f111fe0a941818623049e0ae42e582830c6e18d464885ff1bde31f442582d5134e117c1578917131e0afc0978695058a1a2434683e904d60a244c18189033a078418d88fd175613dc09e89a283c315c40f082351bed37fe2b881e1046a37fc10441698a92022423481689c1315c470448ff8c4618b44708635054a0c0c311824f0572172c1418c6f192231ec6c98e111c1e149c296855b05a623c40ee8cc50d2e1a54341868d1b62375414488ff045206746fcc31d044115ae16c82d7100d04f62b585db027937de6fb8222889b12642264ddf8a9e163a6ecc0cb1a6936fe31b8dbe8d1717c43454db185d2377a402c2db100931762fa8c5c98af02bc6d848e78a9e3762274c54309d1181602f851e8b3b156c30242dd85ba0b7c47344f78b960af42ce86970bc613da2cec24f1bf20af223ec47d1c2a17fc2ce859918ad3856293852b1c27183c2d184569c2318d442b4e0f8c6a256a706c6351231336631a89c48b83170466c45698ada1b7a2a9c5530ad109de02c802b0052015c15a82769c1714342774e098aa208d42c74d178196345a703c2d905b621722cbc2d90b2d0d0e1a183528b7315bc2dc484f8212213a680c5c50816103c1a78d00857f04bc15f4c418be23102697c1d91a5d34060778068991f16fc647457b8af63402702c1e10ae208d41104597825e165a701c48108b138060978dcd88d237326ffc291044513de36c84f6988315ec6204dfd825e22da2cec59d0bfd37ee344826a9bf3068c34a868d051137de14882069beb0bcc639852d0b2537ce2e0860287370e641cd84569be3126c4574def8b82156c17b86009bdb175c2d84c618c26318436e4deb8a9a17fa649c1db0456324a6f4c02b005209fa345c5c10d150fe608b83f8838f071c0d54a3d947a22ba6f3c635134d379646588b7093a22926dfc6230c5a26b2407c5711b7d16762ce84568aeb01842ba42d585aa0b644074dd987160ee2162c5ef0b960c0c12782c51bb104f6040813c9bc705845854ce1862a3382620c55b02de31022b4c02d005613c2182c30510e114962b485249bc315c419043f58bbe0fd26efc1db045637526eec5350b6114961c285249bb714e41034c4b995e05ca2e9c5ef049e33142e98c4a8dcb1b643724dd98606165a5d7cc770446089614682248a4302e4331413d81b604f2228c141175d0b16162869508a214843734647825e23020c3c255030d148e2b985d509f10b162f786c10d8e1b9c64c85230589078e3208646830f))) (q (q (ReplayFast.packedGroup 6 0x2b5c2d684db09ba166c13f8d990a2a17447278da7070615f411a8ad515b2130c1f283c1078a1bcc4fd419d818e06741428586833b13ec063819d0ad6099c0ba46178b120622133ca7f053e16b42cd811f0232285c13e8d3704ce241a012c03514fe00940c0864484f716b42cd81f904f6261227dc4fb1b060e0c2f28ad88ba30d9c6c1836e8b0f214c519456b83f20cc4561454380e6357a27dc5e315bd13d6039808e861f07e47278ac303de056c04542e3959e0afe2d0852f05732b7430b860b0241088631186271335068e30e89ab136d062628084ff11b1048618781890572068c180852f0a6e0afc438822705c6088427d81210b5a157c3a1887905a20a844238a2f050e2a3a171c52f0a6e00e401e8226857f13ec18481a2844313ec0d1830910e20c3c0d18301031214bc29b84dd057e3134110856b1c9d0afe18781a306020624297853705c6202c15f822085c70c3c0c4854305730b8c27a82b88a8704842d6859b04fa09e418781a3060214bc29b8221044e00e403d8542861f13ec0d1830f0abf0c0c449430f82de068c18084db09c237d40cd887909f60484468830f10cd150e37182fc89f7062444341a389f606240d1899d125218dc49644fb8312068c4978189034618b449644f589ba13840e481ac86371a1c53141a385de068c47042bf85c60ae629785290b16271a03dc02909c2137c03d80d3003907ce32387fe834707cc18d82b9057e0bcc0b781a30a5e14d426d84dd0a2a1abc1528ad3120226e449f88f3138223642a18cc50ba2157c1188697155e1b64367821d09ea161c5028355078a0f444bc41f386360ae415f82f302de0b4c152893f11e6216c0ee8cc50d2e1a0c71a8e3b09b626e42a185350a5208a46c181f31baa0e0404383b912bd0c6e15c82bf024214bc2948ab309f61624179818905c60c6c090852f0a6a14dc3b189f70446360c55c837d07a22adc1e28931027a25e23b1c21d1c7513ee71181211582271471442bf857e05bc294859b0bfe23cc31b848511dd0afe26d816f024213840cd82bf061e234215fc2bf12390b960aa89d285c7137427081cd03590ae6171812115620a840c4812105722ac4152891c857316b455884dd0b3609e413d8c4d05710b8e27d82e502de2d8440982e3100d0b963b1891f05ca21723b1c2ed05ce204a27dc18909ba166c09085ad04f231340d1852f0a6e136c27084fb00a200e43b181970446202e0b7856b846a271a27dc1210b5a166c13d81a30a6e13ec167856b0bf20b6c4758e4b11ea10dc317893c8ad716b429b81a309f60b3c0c484dd0b36048413c8c4d0a5e15ac47a894102de393c6fc44fb89f6202c2b5c56b02de381a405c5ad031214dc4058e5111e9202e09085ad1bce166c13d80d3190201ec0c484dd04f2313429785370446393c0b788e08d0f23ec52f44fb824216b42cd827b10aa0bb4175880b100e10dc71042b989f60ae2187c2a1031629ea0d1c4dd09c2062410781b103460c8454941a389ba068c46b42b994620a1454841318ba2159c187868682430ae40c4852f09b6137c0908951138e1b7c098806506a526762948c7a92a3048463481891a91215e2798ae0848f091c535481b878219e2357c9c50d5d0dde40d837706ea2baa40dcd2915ed13ce57884f31531091e52f84f314e9074626e84e11ac104c6297852916e2162a090c2b90a5204c4297858b03aa06246d782b90a5204c4297858b03aa06242d5859b056a0484208413189b6138409881d11a4e065a098c2b90262206c12386af10ae2b32357c4db136a13744de850111b1091e40d81d5057214d426d852909ba166c6e3862f0c7226744d689a302de180427f82471c3a1abc6ac89e7109602244a8481b831216ac294859b10360abc4e3860104e2104240dc2b913620cfc26d881b136a34544e385290b3638bc2ff49b189b62abc71c89b11369349e0b789c69a2b35f453a481b8b0a16045784131831216b42cd82d31b6e166c29482d30c02349c02881d50396395429b852f0446088401482d30a5e14d429b85ad0a52206c16780d30262345272ac59b0a520b4c30081890a6e16b440d8e5186420b32693c59b05a606242d68d269b03338c2418d809a8f0cfc53442b989ba136c0ec81891a8e146a0c4c2b91ca2062442d45058706360a15cc4f7057231bc2824cc99992394e0aa81431411141615c8e3b057214bc29485050b12360e0eb835c8a0b05e472984f702de0ae429785ab0a52166c03386010b120e0c61e88ef1922104460789511a5a02242828d829ca713dc15c852f0a5231a41c085889ca313dc63782b89c9f136c27089189c9b276c1d28ad69c9714dc2d68855059e206a723c4db09ba07647234d059a0a0d4a724c9d915860e8c56248eb85b60bac4754e478702146a722c5ab0b3610423a9ccc30ea5390e316885a9c83065c13782089c7f049460d426394ba298c1318a649c7b0cdc71e4cc99992282a71ec33d156138ee29785290b1d38e653c84e5154538de57284bf15c1109626e84df084a0d823ebc7d70a021f8a71ac52f0a521622468c4db11a138ce2418352853316842d684dd09c20a6410c8d369afb35f452e4e31817a01a215cc2b91b8f14a463d89c69223244457d42b98572371c715c635118d371e31c82b89adb137426f8dc6938b13744d8850909fe27024d8c4db09ba) (ReplayFast.packedGroup 6 0xd4c1c08afb0a0225aa038c5350b56117c22b816d0a6a16ac22f84570002101404b852f0a5213741e983bb0cf20094035806f094e12a4575406f928a11a44b7406b88be1332012c3c707922b82000c5a10a5e14d42d58529004a285c035800115b601bc03889fb00f6293c0698add08ae110463d8ad7076a0f4c30783c70dd604847268453128611ac40e407b80022b6c56e844b0b5614d4096845b00e227ec29785290b362b5c1e985ff078e128c4b8861912e501c656e809d000214a429a83b50072009450b807b149e2b6c0a88070813b000456d8039004a285c03d8a4f089614a429a83b50b56116c1488e4d103d01be0928001804a285c04f8a69023e0b8c00080d101fa037414a8ab5152a067403740018002293c035809f14d2132c56c8ad706e61684297860f02422b742528a330ba2042408086670d7a188c21e400180d6027c53484cb15b22b5c1b98025142e14bc29a80e1013a27ec1e980af033e28cc0848000833f047c2d085ab09ba137c1fc80fb884e0d7c030817481331624002c5e106dd00060128a1701c227ec04c86b5000a197c00080f681332b6403584a50871001601884dd09c21ad435d864b0cbe322407d80f703660a0c00281ad0132067c54a436f8afe236204fc09f02d6134c03543238b4216ac01d803f08590c3e01c86f485ff081c17f42bf9a261ec215cc4db09ba3612140c0d11901099e231828104cd0ab626d84dd19550a3e25f815d10410a1608f8c7485031194234894e84cf118c42484611051089e420846d103d06de23784711299021e29485cc80d714d42d58add00d62b6c22b8087149e112c0db89db02a212ac41d41b780d614d429481b7076a0a4210dc97b106e11c44be41b78a5e14d41e989fb15ba06dc1e38ad6836f2b740358adb010e293c22585350b56115c4b784a915ad021e29a85ab00d6115c0128a17010e276c0b6cccd10a9021e0128a1701c2021c29a852900d60ef44fd8adb15ba14bc56b83d31c9a12a41e38944824b16ac2cd840a81c300e403d409f804a100c50b406b95ba009450b812502f229a40db8a4f00d628cc08381010cce1af404f80e080d705e453481b7149e04940128a17005200ec0688c8100d601cc4ed814301c22b5c05c8113195a027a035c025142e0344014803b190201ac0bc8a69024a2b5c56e852f0a6a27ec1e983c71aea20b4327840302da1ae404f8ad8836f05e4534812515ae2b740128a170052034c2018ad90226027404f86b50c9606dc01d8847190227ec0358d74836f16842d5842b115d049656b8add004a285c25780e08203033c2e880f681c3100c56c409f95ae0dcc21c809d95ba009450b84170ba20fe4519409b89c2137c0138df68117072410d86c480e30a444ed406f86762a8a012c02500de29a2012c025156a137427080711546009419d8ab480e3067454a821905c501be012833d156901b610e8ce6804b00945518d4705c60494012809d0b4214bc0368c5b0186276c0a48161149e2b0c164860f11e101b609280251546027c33b809d152a06dc324806d18a6276a036c06f011601b44fd80bf18b501be26d84e103de07c46998a7e804b161c01289fb00de276c036809f0cee027454a81b7006a040456b86490042042c187815514fe30fc0da86410cde193c04d83d902e501be01289fb03aa027c33b809d152a06dc01a81010042136c2708d03018a29fc0da806f03fa167411f8a4f041e01c462d8a6902161904327809880df138426d8d0314fe00940ea809d152a027c33b865701c214bc29b85ad0b362b0c13f82691aa207bc6af8075149e03340a580e3021604145348a330d0a0a041134025813e19dc04e8a95036e195c01c806f14fe38fc534810b004a009c0398c81019213d4561826902ae038a012c09d152a027c33b81b700de040471f8a690216195c32489db02aa00940f78d9a804b29fc0da80c103aa08fc68f820f159e009414182871466046c5b8406f8072075404f864909b6138401581a1032e340c137826103de276c56181611a7a01bc0828a4f108e28ca0dbcad709b6138405d80af016a2a8c4fd89db09ea340c2a18ac314fe07bc6a8409d82022b5c0e586c5013a02ec0578aa3043627ea04ec09d03a20a4c5198105051a2b3c1428021191219942b582be813b072c362820f09b613840db86650ca2099c551821b13f6245c04e89db07820f146818ad514fe35b40df8ade84cf07441468acf09b606ec53f82ad04de0c8c561409f8cc2027c0dbc4fb03a1027e0108a95006a0a3c04f8a33020a099c080863f15ae02ec05c8aa314d2075467d410186ce136c26e836e813f027c551811b051e2dc204fca95006a0084297853709ba137c11481b70572088c1f2810100c2027c05f835f14d22b5c56a810b0da1040608d828f0a6e14bc11482b9044603f400980a302020f9454a81b7006a00843228ad9021e18fc1b98ad68c8b14bc29a8e2487cb02ec56b42b985722b3c08d828f0a5e040436e832086df36641b742bf86562a8a15cc301057d0a3e2d0852f07ca0a3c15c8ace84cf010c0da81b7037229fc5518adf03f2099a1f2c2830cc20f922e8c41709ba137c20d841f15b224dc56a45879c7e29a22b5c1d509ba13840d684fb85260a0c1f2ccbb14650a1601a8033152a0a4c519426781c22b0c355833714d2049464680c7024a)) (q (ReplayFast.packedGroup 6 0x136c26f83811c65054e1e68152821f136c26f834d07e2043c1118352869b049426642b98afe2fb2002c5290a5e16245768afb000a2bca111c5350a52355a092c37f18d20ffc202819d0a5e14d429484dd0776088c2208caf0de20f3469c85a10a5e183c09081251405088e0618cd284230e0404f41cd8572231a0d1c5a10a5e183c09085290b12136c26f835318d211fc0a94177817e16842d584dd0de210ac08c8176833f0de4719415389b613740d1861d08a62bd457e85e1031226fa07eca050a5214bc2c48a01000a27fa035c06b09ba03f4000411595e20f1457440978782125c6f2406b80d6067c04b40d98a5e14d41e94097812e0004297853509ba045429a852f012e0f4426d800101b20e0426e851b012e14bc29b81d7039a2a9454b82230422202206cc0970a5e14d40a983d115d214bc26d852909ba20c406c882e85c704146ec410f821e05da14ac29303a1067e03583550a6a14bc04b83d10fdd06762d584db09be166c5d7835281b313fc2c48832813b207404a846702de20d2038c0c31b7101be2c7851480d7000429a85ab00e201ac520809d14da0364538845b029a282c202806f073e0404535829514e5040604b815280df29b404b852f0a6a136c26f835300c20de404a83d114d605bc03740d987fe102404c807a813b29044e88cc902a21024538406b80e20004035809d0812000404b809d02a604040cf85350a5e0f440ce800107fe0b8c0a489e113be03644f242e380020ffc50d8a21143a03661e280d8833f054c1ff85a10b56109a0cec9dd029228620a9c52f0a6a137408a410180020274529809714a20f1408040d9883212bc06c410194a214d4000852f07a2294c1ff8a550b4216ac080842714b2106406c4101895e296204ec097005a13740a986790202014c1b3838106fe38b45fc80c901a2067c25285290a6a0eec297859b0bfe16240ce809d02a227344ee89e104371074427419f8b56168421685290a6a0eec22d859b1c6a17fc0ce809d02a2099c4e689dd13c2107410d409d8b5616842168ae5013a2bca0cec5ab0a6a116c5288a5314ae01be1e2806e820314d426d852909be0402087c02d0b56136c26f806500c6013c02e8127021e0d4a0a9c5350a5e025c1eb853509b614a426f8379020101ae04b80010a5e14d426e806b022b0f4c33c406b80e201aa087cd010b56166c1a7840f023e3684078406f80de251c235894280df11a4239897280d714d4000852f012e0f4408a85a10b5616b42cd84f9021e054c2028409084e06740cf839f00de0b8c00084db09be0d4c1c08d8f0c9e194c35c869d069a2bcc22584a900d625ba1a6c4db09ba106425784a112ca259c1a6850115f501be5708ae315ca12bc035806e833f16ac2d084270b5a166c27c85350a5e025c1e8835f15c22b8c0cf86a918ad0d7e14a82e395d62bb420c844b12c10a560578d8f0ca61ac462b8d9f09522bca0cec5ab0b42109c29a852f012e0f4452a8a5114a6295c20c84a9099a258a0a9c001021e14d4297809707a2030c0a9819d024e05d20cec59b0b56103a0a9c5ad0b3616842d584f90002030c29783ff075e109c04a816f0c1e0494090410f8b5a166c2d085ab09f2030c52c8ae715de054c565819d144200840a68af907fe0ebc04c8af5012a2bf4087816f040207f42458a89155a12940dd85830dd9067652c8ae715de0da405785ad0b3616842d584f90a6a14bc04b83d1022a10142048af515f212e40cf86530d620f841cf819c833f02bc695419d95f22bbc57a84b9099a01ba0a9c14b02a628842048af8822b137407ec3c10cf2009204fc52f09b614a426e85151b06163a038c097000214bc29a84dd00e2027c1e98679004a168407e809b0b561374000852f0a6a025c1e986790862045407c816d824e314a092c61d08a504562978535012e0f4c45040fd800214d426d852909be03f4716810187760d4a07ec097000214bc29a84dd07a619e407e8025804a2bbc1e28ae681fb00041ff84dd0cf216ac2d0842701ce03e406c85a10a5e183c090862112d5036622f8963133a036207cc0f9126903664b682ed01b103e607c8419083628d207ccae3083e28e2073c1191a19036629784db0a5213744b2896712da14fc2db85fb0df61b5c27384fd0c2d027e03880970002168429785350b56137453983d314da19e405783c714d6027c1ff8a6f187a109c20c84d312c501d626d84df00ea0ebc67e86cc813f137433c8a6b141629b45398a7102c6059425489d114ca1674452809b144e107c6eb84dd0cf2319c5358a0b0b56166c2078441013d026e01d80d90135037601084db09c2196432080e7036606ec130819914b9027e26e896709b62594065810509be0d4c1cf896b013e140432d866514ea039c07c8e470546298a04fca6d09b61374352800307c606cc28d8592813316ac26d84df0b360e04682407b94ea29bc536852f0a520262038c00100e201ea04ecafb1476178420e85dc80f7034c20484050062025c29785350b56136c26e84df15ea2be422b8aef07a612e41b980af0cf22b9c1e2807b06a61bac1c089e515fa007c1d2816707c22b2c3568c5f022a2afa03dc0d30a52372c09b4071800201c429a8409012e14bc26e83d30cf2009420285ab0b42137433c842701a600b426d852909be2bcc572841912ca259c3c88c811b96) (q (ReplayFast.packedGroup 6 0x2b140af8099081e2bc401c802d00e6320407682051089026604c81d701da322a002c5ab0b360014207409d813a295c0a08a1e813b051c0ac8a0880672bb40ac8a1a800b0ac4035852f0a6a0014070809b10aa00fc1918c3b07a20e7c019809d140a043408a8790813b00fc04d83bd06ee35ac04e80d101ea1ac435e83e715d62b8451b841d087103d601784db01ea14042838701009503d601784db09ba1eec381850b0095034626d84dd0a12140c3dd409d807e026c1de83771ad6027435886bd087e2bac5008ae3078a0f8204ec5350a5e00fc1e8803d005e026c1de83771ad614a426e809d0b1a267c02586ff0e0a1c0c1b78856813b026c1de84db09c2340c2ce8a7707b2012c0af802314f900ce191803f007a136c26e87170e2a1c3c6928857021a140427f86e8800b040c00082b100d635ac07e8273013a158c0788205069e01ac47c83771ad605ac000802d1aca001426e8a551486289401181bf0066358c20b841d0de2294204ec0fd00d609c404e8463028e0514564409d8a52166c07e82710c0e098413985ab0a6a116c00082b106ee01ac6b5802d0a5e03442c681d5018a068c07a8113077a2bac579803b021e31b4680807306f228041e88ae3078a027441540f58a5e14a4000858d018a07542d6853704e20b3c2cd860704c209cc035822301ea066c01c8c7718da08d41bc80a4833727c44f9819b13f103d60ea84dd09c2022c0d68283052603d44f541a383aa16b429b82cf09ba138452a8a431496044c0cd8a45035a0a341928a4c8337008c0cd40d185620344546419b806a260c17582d71031034607e8273056201ac6b5816b09b6137406884cf1085043e01d828081a300041bb806b005a138426f8af7021e044c01d80d1044600740398a0481fb0004158837700d635ac01684db09ba138426f82cd033603f4100834f108a00ec0688a5b003a01cc50281a30446083c6818aaf038e249a100c06b059a0ddc29785ad09b614a4270859b0afa16346818279011e07f40398c0f073e0f94225845281fb066c158800100d600b429785ad09b614a4270859b01fa15f42c68d0304f2023c0fe800f181e24541cf833907ca051c57686e915e503f603582b101fa00160a3800481fb066c03582cd05620ddc6b58a5b14aa294c52b8a4901fa057c0e288d91496160c13a8a471486023c011807313da00c43218d94833701ac16682b1020600041bb8d6b09b613842b180f1040a0d3c15f846f03360804231ca5702be292a1a7c46d15190816009802d0a5e14dc26d852909c21634231808f1a06357c1a7820488df01ac16682b106ee35ac26d84e1057e051c0a2819b04022b22236c845021d118e00980110a5e14a42c68d5f018a08ec034410f80d6000426e8a3f021e198c20b86f082070004158837700d635ac01685ab09b6138426f859b00ca018c027805d02060d4c680840f01da0e7c2b18ce30f5e066400e8073057e112c52d845384462812225c37700d621142be83e5044627fc50089f70bce1ba21f2ca5514a603f437442bf80d605ac000802d1aca0ce41ec814714aa290c15f8a2487b32bcc54382bf14750ce607e81471b110ac626d84df00020e041a9839f013201ac6b5816b09ba0f640898339007e19e437888550782133c20b82b106d62bb4529814710760f8e2258aee86d70dcc1f08c9d08710ce6035800107020dac1ae81d903ae2adc19c8aa486d70f640358001013235ac035800107020dac1ae81d903ae2ae419c8aa686d70dac01b806b0226136c26f800107020d4c1cf84dd1c4615f41f386ad0d72146c69084390366105c20e864107f2008c51443d989b6137c000838106a602640358d6b02d614d42d583d910aa116c52a806b15e6051c0b584cf1076112c57a43d995d600e401f85191c1e280457183c509aa1e4a1ebc25f13ce27844f189d3022612ec0df8d62877b044c0838a3886df160c4fa83c515490d7e01b8035152d0d3657883a513cd0b3608981111575097e011801f13a5088e018806b000213740d18173041e19ac338864b1a560f0433c81cb1912008c5418d8f1501072e0d986c514ed068e6258afe82ef02e46bb416593d2286450d8153878a097a092c02100462832052c52f0a6a0f34052410f94b62bc451f8521021b2bdc6c38ae8820b136c26e895512ae14244a940fd94aa296c2f38a4881cb033c42740e3809e05fa05eca6714ba022c52f8181019201cc05e8a0b0b4216ac29b85ad0b36289c06f829d050e16740d28a6504fe0b3432a867504d2354407182df120501ee01c802d0a6a136c29484df06fe0ffc09483531c620eea035c06b000203f403d89ee81bb0764636407b842203745368039005a14bc29a852909c2137c53a807b0b1215fc202837f07fe282c0ce8a71077612f405e8073003a03240728a610b96298c2f188d881cb0e7c5368a7506ea137405d83e70d5a19640728d3f02060434513806914c610940e5824710a103765368039005a14d429484e109be084453a807b06ea15fc20283ff1416067453883bb029a05941cf84bd00e62904532801d108e16740648a2714c2041405d803301ba337207ec001021e084409280fd0b4214bc29a85ab02ee109c1e683f10345043e000810f024a14a42978001044616242d0860f0242267429a85ab09b6137c657848306a60de421381528447) (ReplayFast.packedGroup 6 0xc02581b9004600c4035808f15321314023408f80d6008c001804b037e00c40d981c3013202b40218295011d02b64d081f905ca283204cc53709b614a42708a791c820682047c4dd09c206ac10781d10506022c03a8a0d13a628a44f88917188e32ea03ac4db09c2065c0fc84371089011e02380430366136c2708a0f13aa29dc0d0819704c207bc0aa808e8097008c0018047008606cc018800500d6136c2708a111446012c0d0819704c209bc0f78acd02ae01d44f3808f9a7a19b40b9408d818201b203ac023144601ac00280310006284402581a104de2b3426d84e11a060ccc557404b808601ac0008a7703962a2c0e8820f03760a0c1498aaf147e022c65d8a050cca02b43288a5b122e01d44f3402380021024002401f95ee06fc5424003800200142048003143a01ac6b88031003e03a4000800515d602e41bb80fd14aa008c03a89e08047000c0358d71143a2bac05c801f00422bdc571836d0cde03440aa8172803f03440358001000a000c57580b900620a7c1bb84db09ba137c33c837907820d4c2048483073e0ebc6b88a1d07c2278400f81550d5a1c44320400380d605ac61e803106ee02c404c806b00060e7c011804b01d2044c14f801f01d9012e002800106ee00c405884df09b6000c1cf84090046012c1a9806500c203a404c806b022601d414880910026023401080fd1ac6294420b841d01fe2892046c113143228244f48d8f0206193a025c0e900d6044c0478a1b0042358a011c06b02ee0a446b440038002001403580c9000a00041bb80990162000c011804b08122862025c40914360f0c5104023800a00041bb8031013202c4074806b0226008431f804b0c92195c3588023011a0ebc6b18ca5011e0f9c2be8503020902366d589de804701ac0aa88e50119007e0108023003e03d44e540e986be0a546bc400380d6044c00180e9011e0f8435681038d7236d2047c08f15c103f60a0811481d3000403580c9815205dc6b480730d99000e08984390d6a1a8c00180b9016e05dc5708aa706b6022c279400388721aec1b5800315c102c6000800500d6136c26e84df0cf20de437883c106a6105c204839f075e120c0688d69022610e41b586bd13be286c00f81550e22012a04cc06b0226000426d84dd09be2bc450880b9013219e41bc86f107820d4c20b839f06d50266035811300020014508809913ce2bc405c837715d200dc00f863f0cae00c42048d631446105c0868d4d0236032407f409995d200dc0358001000a2bc405c8a1102260ddc2048a2300420262018c001000a0ddc03584db09be0b3407480b100622bdc57889e7142202e420483af14460d4c010837915d200dc04ccd630c7e043432b809b1a9e296a018c001000a03a4058806b059a0ddc26d84df081200c455d8ab913ae284c26280b9075e00841a98379156e00dc6b1863f083a195c5178d4f01362922018c001000a102404c80e9016201ac166837700620014000840900d6040c5758a1d13c202e403a80fd0c7e35ec32b8d4e82070014000840900d605ac2f38103098a26644ef83af00ea0a444cb8d7b02ee04560668d3482070014000840900d603f446380b902ee120c14889de813314bc26d852909ba00840928a1d04f6179c2c680988063000400280e9016214bc26d852909ba00c408185e70f8a185c3e9410393c228041d7829081fb001403580010c7e012c32b86bd1b2a28744f08d4f00ea2952074c0fd038607140df8aa101d229ea07ecac1038206f45578a8b01d3102413d40b181a201ac058801f059a0004002837709ba13840818af71582045420480fd14460c9c62782a715a603a410c865b11fe2a7a08ac06b000205542048a22820700140358001020604540aa8409142504560818abb01a201ac058801f059a0ddc6b980fc8207034403582cd000200141bb8103022a102450e411580d602c400f800109b6137c2f388c7033e102465280371431040e035852f0a5205542c4884481fb1c7465240d1992e01aa04cc7cf03121f02002c00500d605ac29a8529077602640688af313c20e9426a828e81a301ac04c80b90002136c26f8529000a14d41dd835306f20e041b3806700ca06746b5811301a210e435b86bb0cf61a9408180fd022a05740a3815f13ba273c4ec803718c609d41eb411593c62b9400f814302b600dc52b8ac91912317c0e28abc81fb1a9405c811501fa007c1d28ae5006e32240e281bf157a09cc54340fd89b613844ee803701fa0f5a08ac4db09ba209441184ff07cd040e03580b90002136c26f85290a6a0eec1a9838106ce014c016891515f60d3423b40d180d6026400084db09be14a4002853507760d4c1bc838106ce019c0ce841701a20fe408640d18a5214d41dd80d1038a06fc07a8103157a05741d282ad104d040e26e84e104e629dc54081ad083a0a4c51440f593a609cc4eb40d18a5214d41dd80d109b6138407a801f04be03f6139819904ea275c19789d881a300dc57289dd01a2057438e40f5822602e46b580ed99121aec6da40d195ca27740ae83a50559026600084db09be14a4002853507760d4c1bc838106ce06740358d6b15d6277c5788ae10226007c05880370132023c6b14099838a06fc55c82731505023e20c8aee800b01ac000802d0b56166c00280a9017202dc0bb8aed154e00e40398c81011e))))) (q (q (q (ReplayFast.packedGroup 6 0x41a585ab0b361044093820c8063099430e862312350086002811f015205d2002c003000a02a4000834b0b4214d42d585370b5a136c29484e1006600d45208a6d015e02ec4f78a61007201cc0458023052231dc68184f514be037c1da81ef14ba29941678031080629bc01b81d518da063c53a802106fa299c14e8a6b085a0aec143841d124100de532829904c60c6c48182e1101900d6002803514d9007e1a5859b003d00d600180050082010c05484db09c200d2019c003000a010402180a909b613840198a6d006b02bc05d89ef14c2008c0708d0300da02f2019c0051482000c05480010b4216ac29b85ad09b6138453680af017627bc53080730116008c63b8d0309ea297c06f816f14ba2994167818f14ea0084533829d050e0aec4914031800a29740458a5f0302010c05485ad0b36098413c80eb031a19d40d2828316e1008e01384e109be0c3a001c0310046000c05a8005015200041a585ab0b3629b40be811f082100c600180b5000a29b401181270061008e0018023016602ac05a80a90b4214bc29a89ff154e00e40458aef0c1e04843058ad1043a02843798321000e383409d8d368047129400180ab016a0114000834b0b56166c51b89ff15d62bbc019803514a5000e4ef80af1392000c4ee8023094a011426e84df006e0dec2208360806f00041a589e5139a16ac2cd89e10066273c01ac0e1082100ce20d80e4806302a40bf40238006277400289d1015216842d5802319a610aa011c5a10b5a169c26e859b07e20d1a001c9cd000216842d583550682008c4e580cb13ca107c2188031006600d44e483c9000500d620f8001068202a466083c1000500ce20f8001068216842d585ad0b3613e400188af091e22b2018c00513a200041a585ab0b3600bc2658412805f00041a58e44804727340118001068227344ef80af139203844e780cf13ca0f0c0014005800a35a2011c41f13c9001601880b9015205dc27a8073158a00141928ad08043075c01385a10b56137426f821d014a36b462c81230855000e02080450005007e2d58412800b0874050400381ee199434f8358800301ac002800100060ffc00f833f1555007e00f8021000a25d403540218a5e14a400280470b1a00d4000800307fe10140ce8535077601ac017810b00420e7c26e803300ea008c1ba81cd009211040ac86f1122203a46514023805e000400183ff00d62bec0118159006e0da40254075800a000c000852f0a6e137427081b3133e01ec0d682250355012e035802f021603f41718a5b013628fa024c52f0a520014023858d1089008e017800100060ffc1bf806b15f62ba421280228067000c2978529000a011c2c6800107fe10140358033108a2bc2023c001000601ac1bf816b0cfa001471d4035800a01ac018c0b9016e2a9a017c06b000a0004001840513490016000800307fe10140ce85350a5200141dd402395fa12b451f401f898201aa002c0050002000c1ff806b003e12fc25a8af8803f01ac00080050062000a002c01f0b3a0004002800307fe10140ce839f00d6008c05c8aed1436294c6a7865d0d920f8c23a4023803e1674000800500060ffc202819d073e01ac0118a1b141200bc4f480350ca6192c358866b02e601241f08101078a286201ac0010006101426e8d8f1a56206c50c402f89c2136c6818001000610140118a0d1436007c2ce812507fe06741cf837f00d600b42d585ad007201cc04585cb1902283c50980df006a06d4088842514320da40f14023803e1674062800100060dfc202802d0a5e14d42d585ad004600e40398c8101be10941e680a28047007c2ce80c509c2136c6818001000a000c1bf806b005a008c09d8075005e011c51284e109b6340c0008003080a0314016837f0276007c2ce8d7f14a616b42cd827d0a5e14d426e811d084a01a41e881d7039229145288a5b078a2432023c0cd01ad00be035810b0002000c1bf89f713da27fc4f889eb037a10944fe803706d203f2011c06b021600ec01f80470096000400183ff080a06741cf806b146a27ac1b48152803f031427084db1a060004002800306fe1014035802d0a5e14d42d6859b04fe007c01185cb027605dc01d803f07a200bc0238075146a27ac5148a31078a09a43b4407580d6012e06580d6808f01ac0bb800100060ffc5768d8d146d00be29a852f007e0f4401e802f007601ac0bb810b0002000c202859b0b5a09fc1ff84dd1c6e011c5418ac5146e09a468b876d06ae1da2023c00100060ffc03584bf06d22a1c51d8a9d036a0b8a018c3ff09822bb2011ce3d00d5007e0008003080a03141bf806b005a285400f803b0276008a00fc06b0002000c2028a15140e007c011c32f1425007e03581070002000c2028a1b07fe287c25f80c5000a06741cf837f005a172c09d803f14320da40b240058002000c1ff840500d6356c002859d003e287c0af8a14803f000400183ff00d605640ab8ac8800b000400183ff080a027403540038002084403584db09ba138400181b30046001457b801f038606fc0dc8aa91536340c0568075035500160118003036600c4000800506ee01ac297853709b614a426e84e109be012c0df8047075e0d4c1bc808f03a20a340d58295013206840cb8d0304de357204cca0d150628a454084c50196086a047c4db09c2267c6818a76808f) (ReplayFast.packedGroup 6 0x26003875d00ae0024005802b005a01642a5807509e206ac3e885990b3e1c34014877c806f016402d84e30159003602c8057056e009c0038009001600ac016875f001a1f1c2a5807509de13c40d587d509fa16642cf870d00d600a614d86a101fd003601387df054e0294003875f0ada016402b82b7006e1d442a880430f0e17bc36981df0d2e003436f8bf70f1a1e5c2a08524801b009c3ef805900ae0adc003875f00861e1c3698695049a17bc27e800d0d421e92006c6cb0b6a0a9c0138029005a172400685e907d218dc21987ab0f6e11e42064043804e001c3af800b00b218440d4877f0d2233c43ea4037800e00ac0f7822b03162fcc5f74027806e001c02a8059004e323c1224027806e02ac003802b004e011c1cd806d17e2010c025408b8c7238aa036c0470161012e3b586390edd011e059804700b2016c05680ae804f00dc013802b040602ac3a486370e9d00de0598cf1006e011c02c805b0a3500de0598037000e0bdc5f980af015602da01bc0370bfa02cc03685d900960be4307800700aa009c01580590a6615b4045406d8166011c003800b00b2016c0d4806d0baa148c35f851e80db012c02c82d3016602ac02385f900b6146c047854d0ada162c11480b5013201b43c287670eee24cc280870c813302643bc86370ef902d605580070eb218dc3ae409981321f4431b87b28133077c109408f806e17f4003805500b2091402580b30156009c015808f05f2081c299860e806f02ac01b404b80b2015c15b80b3000e002c02585d91a1209641898573052d012e055805700aa05fc00382f517e6016415b80470bf2009c015802d00b602d428d8099017202ec5df8bbd16322f440f884e5009502ee02c8057056e001c17a8bf3015601540bf805b008e02d428d809901720cfc0148027005600b45b68b2917fa2fbc0aa84e50e2502e65eb833f180102de39986390e6d02d667880b2806f16fc01b40b3808a02ac3dc86370fc502ae63780ab0163011c3e180470c6a1ef2055c047000e015c02a805900b602ac3ae870b18de147c0588c910ea902c60038c6f0eb61424022876108fa1d5c013846918f612142ad8b4501121d1a055cc6f0156135c46c853d0ac201143f1847d0f5217b438d8c9118f6364c3c5855b05a60e1c116874e8157001c02a8059015631bc12240ab815608bc1158c6f042a1d32057c54d0ada162a055c485015502b6678851a8157011c637804500b2016c28f86350fb61c64055850119e21f2a055c029004e2cc45b98163181502a631186250c4e236463788c6814b135c26c87c700ea1f52051c3a5180502762e28c488117091410340758a9600ac0168e0a80971d44023874a8093152c27740078092012c003807518de01ee31288d880eb385c003404b800e012431388c68093188c003403780ae00a4016805b0091001e00387e3006e18d43ed4037800e022c3e480370b8a16fc3ba87e7013a012c3c7807b08ce1eb2025c45f199500de00380370f1e012c66584831ba1012e02b8029005a016c6378489009310343398412806f001c3a987e300ae016405187e7006e1e04025877505660a8c0244037800e022c3e4807b0f5a028c3f38c6f0f7211841c3875319861f8c02b802700b2016c01b86c10d8e1acc64c807507d61e9c223843508420d540bd871f0a361f5c0448b4080eb17c40908057005200b402d8411088e31142ef871f0f1216c434582dd03ba04bc12482c2806f016402b805500b600dc003844f025a0c4403a87888147001c70d409d800e1f8c04587c90b661d4c2a386fb0dae13a427e87d7034e1e0412582a303c1022e015802d0b86152c278407b800e022c3f383ed0ea600a4016807b08f2104c2e2877503161c7c013802b08e60224593408b87da00a401685bf014901ee0038cb6801b135c65840078e76022c399805700aa0024003800d013a0fb41f5872f0e5610d437e817d027e1c1c0b8807b17350276014802d001a022c39984110b7e18ac39f400d801a022c02b805b1936111a047c057005200b402d85990139022e00680570052009c0048007005a016462183170e761bf409f8723056a0a9437785990b4a168c0458de70822121439082fb09961c1c39f82e716362dd2006c57901461c9c37e860f0e76015c0048007001a016402d85a50baa175c2ec808b0e6a0d843958669056a023c23c83570e0e04dc397807b17590296240841281471cec31b8732813b168c2eb84470821026e33485a50c1d010e02182768133023c3b882a10ef9023e15282a70ec9022e014802d0b32168c209407b825e1c9203ac12f0e3d01ce5828b6502862d62036c783008e1e1a035c77b008e1dfa025c7e30f0219a409e82530f110126013802b008e1f2438f818b01122c92023c5bd0aa5010e2e282511bd100de01b806900860116311873a80870c5c3a14037862e1d1418b8043008a00dc24f86230f45011601f803b0bbe10c41f98729093a1cc2021c03f00720f3a020c7390c3e1cf201bc7950c461e6201ac379068500ce1fe84070b61007e2ec86ee800b07dc6794003803e001400180a90002136c2708a3f146e02bc05d89eb145a01cc0458d031456063c514401f803e00861c1809e803f001400185a10a5e14d42d584dd09be28dc05789eb085636b41e68d38800b0084002801f0001001601080050152)) (q (ReplayFast.packedGroup 6 0x22c0918175004e100c0f18d530886101c20280cb09da38540d640cb82ea15f46788027019e078c02686f702ce054408080d30196049c1648181041e072c61241278c2a14c465c819482230e0c27685148117049c0458111042615f420081a702fa07fc0fe86008223022c09a857d022104d60b0816d026905860458127018a34ec0b684d102c233c4219818b08b2034209ac4d103d9022e101808b0406084c0b6812719e215f46a28d4b026a34ec0ec420382da33c42be84d11a9604d40bf815b02b2078a0b6c16d024d068e24184d082cb05940d14127840e049c045c4830115049e093820c840332440be4127824e306c103857d19e208046a984cb0406183c2cc8487040904466d18cf1034a087412085751a2204420c6c18d19661bca103c2070116084e242817c842318d43fd4207841a081c0938cf1086615f40ba8c1b017e009c067815b03c606940b186f718720342107cc070b0a30aa106c4d1011508262688d44840f132c6a94205819e056c0f181630ded080e2658d428347068c5e04201870614740e9855483df201440082eb103107660bf810103b205040f741ed9922063a0e5c3a10c5e18d44ae41a3866e0cc45df4195839611cc0e58469117d063610e86f28317062c0f64097812e078a0c0c62f0365057e06881a30302057c58b815d177506060ca818102a22faa0afc143028e2d12067c18d0b02057a04bc097019d07ce029804f088d05f631a862f11b9056e0be858102b506b631a800881a31fbc0d687f30fe203443fb41f18c5e2164319884883c707cc0f8418b83c6062c5b441f783fa303a0f9c58503e5078e0f181ec83e715fc60541f19812160461b41ef82fa160c0ad41ed97662dec0a08be083c705640a38b5c83b304040bf81d9028216045be41e197da0ae42c08aa683b32e8c5b7814117890746196833d17f505fe5f2817e839b0e645e341cb913e11ac44b41c985da0ba447441c78ffa071631687fa835b1fbc1ed87ec835714a429a83b4819f099c113883a812f025c067847308d6252206dc5f301b604da0c5c14d173102e605c8c6a82c3062c0d683db114904fe2bb8e0d035504ee5b48161163d01ce09f80730276378c5a941c385b20bb444841c19992274472989cb0282273a0dfc03304da03520dec1291226111a0ddc1f703fe14ea0dcc5290a6e08220dbc37b06c5035609180d480eb01d443d8307110d04b660a8c1d169e2ec40968b36836b14ac6ed41b392760ec44d741ad831622620d3c517034d0446060811104660284053801700fe06ae1b08938834f351464a8446834b0f3c1bd819c8347068c46785031199068e28486e4833f21d415388bc833b15dc0cdc3d3079e0e4c1b04199879230320cbc03d039201a2082c4b70209063e317818e822300e40884195963e15fc591418f91ba18cc464418d966215fc596418b87be0f7444a4181974215fc5cc417f978a15fc5e5417d96e615fc5b7417b8706111a0b5c16b0fc2187c3f441778c72231a0b9c57d01d105be118822f11c505ae30e86290fc9059619a8bc082bf161459f415b8b0a2df20a9c5290a6a0ee20a7c1c9035102f612c80bc82971fec0448862827f01cc0ad86e08277052c0a78b0080e72c6c03941358fea18e43fc412d874a0f1432640af815e31fa092c5390a66384a04dc09b07f104765ad8b9702aa2c4208dc12f111904560f98892822705240a18b668223030403441078fea37f444540ff81fe041c465410f821e2d0c584814d1629043e0878bb902c62d7a087c14902a22dfa047c4a5011d042e0b0815b16d5041e6f888b6820b13242638c3282072ce45bc815517b5040608085850b022ed2080cba30afe2e9a07fc0ff1182123445a40ff892a124445640fd81fa308c25b8bd881fb12cc2648bda81ef28f424b84951141023e0478491114503d62d8840b06960002076c1611631010e0e981d9008503ae22088c681d3271c03dc62300f503960e7805a81af0bc40ca855d03ca155c105892a81a3173c1ab856509320e241f486a70795033e13380971319001e003810e819b001c42340cb800e04d2064c0070b7102f600383f48177001c1c740b9800e095a05bc00703d902d600383488167001c65440b1800e0e5a057c00707210076003801c80d3001c03440a3815e028c60483a31809028e1d380a2815f2cbc59683a1165502b62b68de08107020c1ce40ab8be637b2052cd8b0c01026e1f583be813315446ff409788ca06da047c609012d01d6185855e80db14c415e406b8b8a33e202dc5c504f101662e2827e80af07ec6184055883a2d42025cb8d078a2e3a024c04509a9011e1c083510a350116038840c8087171413e402b84a200aa01bc511172900b61e080971bca123c460402b8bbe1512004c00910b2264c234895c801300242398467107d009e030805f0a39003624f88ac8017165c34d8dcc8013209c235894a800f0024317862d11b200341b8800d0016001a006c0451c36002601380450fce00243ec8371000e009c02287e700121f64005c56d01350026013800a800f001c01380090fb2002e31a87de801336fc003c0070ee2009c003862d0ee5001e01380451c3200ac01680090092016402b82b7001a18b467887d10016001c0d5875d0ada1f0c348877d00531764307400980b2015c15b800d0c5a13f400480370f85) (ReplayFast.packedGroup 6 0xc6b988c70a5e1684307812100020d2c26d802f00de0882011c071000e0094001852f09b614a426e859b0a2a360c1be80230c0202141068c3c810b16842d584270a5e183c09088c707f203e430c8980804714d4003852f1b060df41e685a100e216ac213860f02420194012800318ea08b461e88c701ee008a038c403004901be25b8d14805f14bc2d0860f0242000426d8afd151213941104025800e000c01285a10a5e14a4307858902250096282802e800f14a429780070b16000c2d0860f0225008e57a85e5157d000e0018025004500c630e81b2804b14bc28285a10c1e14bc29485890049008e2d0852f0045009603d81208047183c09085290b1e01ea003c52f09b614a426e806e800712142d085ab09ba137c2698023000604640178007019a039c06c80fa800f001c08c85350a6e0edc042400389a600bc08f800301c211e426f84dd0b56168421580d906ca03e4297860f024214a460d80250b1e25ac30f89688007134c011802f0062129429b85ad059e000c018811f183606e2018c11f18360682001c00302a614bc2d0860f024200041a5818b158e2b147248acb1462063c0b9810908361864103402389a6030c42980df09a6030c29785a10c1e048401188550b5a316c63581e104f600c2011c4d300e2008a06fc02f090608aa011c5ab0b4210ac297860f024214d42d684dd09be117406f802301b20d9407c8025039625b20e1c1c30ffa0b6c3f5422d83aa34b20d0c1e104e206820f0c52f09b614a426e858f0a2a0784713422b8a5e136c29484dd03ee163c28a81e111b235cc138897f1b01081630e8204834314dc29481a105fd080e0e9805a804b00940068a0283f70b7c10141e783f634c2002c0c5000a17d20dfc6010d11059e15a816481a3014c028835c819315b411240158b4a0342009c1bf10e60a9443b400f802a003c00981e7019105860b08167118d089e097888e8433324410c42258b220f542c742198b7e33a46764217842e223a0aec8e707161bc40ae414b8296227210bc12f1179081e1b98c9f042d05162b881350b1d05060a281408227339408941b18d421a2201bc0370351058e2968cbe806f00dc0d8415787d608620a8c3eb082503b61038c8301d905160a28157138503b60768bcc829b2cd40b18151029a2c0a0b1cb0d02c62d5a111c55b0ab21a3a10dc22b11d903b60768b62828b2d5c0a28b628433158c201842a82832ea45ba81411799085e1b9843c842b0a9446c4213984e10745c54005818a00141d6420f881e0ea4208420d823e31d42c740e3809a038a0acc419083e2e22049c093051202520a3c20d041e05640a38b56841f11445bb420d97262f4c0a68b6284130cb45e44207966610ec5e641e382de23da0edc3870a9213640ed856703c5060e2b78c7719a2060a0f8c1f1120a0a9448742058c4a25620f8c2a703e1080e0ee8dd50cfe10bc3498594840318d44af41ff98de01ea0f7c63503dd07c648782a1124907be312899483db121426641e38c7a36c20ecc63511e5074631a8994801704bc00541b3836626ea005c3030015072e30c896a8393308460f841b170d05261848567029106d611a84151c0a203c1488c4d0369056e70f884a829336c43408c92823b0fa470040f58b4203d203cc09518a20eb41d5854f00f20ed2089c8c70c6a0522048c0910806050a085c11d02262c740a08b068207040c0858b2102ae2c22067c52b0a621622047c15b011e033a0a9c0010696054a0dfc2a70542220a07ac59b0b5a16ac07a4105839204140df41c9820a2f9c2598bde830b061448c41ad898e06b20c0c639030107061288c6a837f130c2588be2835b12c45cf41a781ee232a0cac0610c09063e311895c82ab055442c418b83de20140e4415d8ade057466f418398ee024c03c83d2830337ac67f41558c4621720a4c623134d050e0a18b6b164205245cf414382aa2d7c0a18b0882ab05540a08b1482ff05fc315862110b905fe42c861b10b505b60af89b2813f14bc294809f0b11059e31688c882c318c431b88dc82bf0e0c2c840118022003c09b81c10e11057610b83d0826b08dc11c80688267335c5ff833d1791049e183830d10d1044629585310b1d040619f81d0811f0524080403381a200ca016c02d1bca023c45540d18b3e0342045c1330115003624e800c819b00e406640eb8c7218d407540d18b5216b40df4097812e30d45a183a31859032e69c8989052231dc1c58c40812f025c59d83a11679025e1d283a7185102460488097028e057458a4097973e0544590409196862ee40a18be88117060c0d8825500b5009e04880270116100c37785990aee048c0be85ff0a56383426884468123009c045812319e20edc0d240278122022c20184d10116100c203857d004e069c6b3818e8123022c01380c7024605d2013c2010116100c01380cb0412048c678857d012234ec04a80d1002611640788def012d032e01380710115009e0458403080a0ecc0458403080e33c4219857d004e03440658ce91b2217fc61c85270c2a33dc0af40d189a2352a065c0cb0116100c2958cb9004e025e26880968197009c0458403080e1014678857d022213440bf81e3019e05740f840278116100c203812319e210cc2be8d5302ea009c0f180cf0196364423e85ff0a4e185467b810102a20342065c57d19e2))) (q (q (ReplayFast.packedGroup 6 0x1714045801d030e02bc11d80b501a602e46d7820e803b00ac2a78dd316e231ac02d80d3039e007411f819300c203e2019c07701c500ae01c803f079e1ca4020802b006a013c026803301221ce40138cea80670104015803b092600dc0138032807700ac3964033807e00e401d83dd0066012a01bc0350e7100ae0158035007e00ec01b80eb1a821ed446c85d70c421f72020c04f009a01440298745008200d601a874118de024431b873c80ab0bd416740358c5a1cf2019c055185d00ae22080368037143429140118ada0332004ce03001232840088e0301260024650801a801317c4004802b002a336404d84288057024c701802b0037175c35f801a8057380c00840099c06024c04e8009191e006e672898a801302747018035006600240088029058e184a008c011132a18dc4c740118c4e387a004ce030be200240158c61117a222409e887c801305e424480931c0616fc2f882f90012335421188bb117a1afc31188c08013055c2eb85df0bb6004418e81f1055e038400d8229001100ce01a85bf0be205446778423006500d66488034813b024c70185bf090a37ac5d58010812f026c06a842a812718d404985d716aa05da049ce0303dd024671581610126222c70f88cb118a024442f87f50a9a31f46488cf10dfa22dc44c88c310da17b40ed4093812621fc70f88cb118a231c048885f0fea331434c863b0c5a23242a68c7d19221a8445b8899023a22ba049ce1f11960dc446240919c3e232c3fa88c7012622dc04b85d90bae21fc45783e9013a222c316800b0122232204ec0970b32343c0b04097918a387c35f88ca812723142a88c7d02c10246648889880031544000408f811e2d3460c83c51825023e0478b4907862d2a047c3c70331005e00b8b828097012c5a34083802a07b203bc54f071615bc66f807701be357a03fc14319ee040a03dc0c503cd00de01d8cda80530fac2df80aa80470fac037401b8202006c194832b177d006e0808bc2802b31bc2208c91002a00dc013889a802b008c2df84850c0600a417980150b7e17fc2ad8c910446024c04a82c51a3625fc19d8146802b00546434019813e0aba00ac5bf090a180c2ff8527192232842218445088205d461c80bf1b8a00540e68cf706a618540068096802b12142df85ff0046180c01482f3088a05d405f8dc5194231bc0ca897f00be30e460d855b0a5a110403d8405002a03c404b80a305a2006c00c800d06260c546d481a9004e33c444080f7042a11a460b8c1117ea25dc096407b890a16fc2ff80230c0600a4179844502ea02fc6e28ca118de06544bf8c39183611040a6810f011e00345aa85d9042a2202014c4850b7e17fc2958cb9005100de01b807b00fd00de03d895a805312142df85ff0ab632440148d1b09a100a60118441090a16fc2ff855b192231bc0ff8029006e226c03fc027040100de09c8089006e22ec01381d0806f11a458982270c6a046a014c861004e0762011c4850b7e17fc2ad85270c0632846378441004611f4013883d10722364401884d0b9216cc26b83e90bda0b4c014881705e6342440881af102900a61f485d300522052011cc6f01e9005e20e841b1825001600280230bb2134c35f80a0800b134c00280a10bf203a2002c07f09a6110c2418479004615b435f8cf107de1bf400285a5002e06942fb8403038a02446d98cf70596020c03885510a9600dc07d809c8123024431680ed117902760b6809d03a6164200bccf1002e017c06080c880ff134c2fc807f1b7d02860138cbc80ff110c222802519e20fbc18c8e09026a05142c882fd1a5e059200bc0a70142005c03f813e8213057c06440e78ade066a006cdbb01ce36ec006849b114102162a8808481f7374c48c8b7100b503e628d858881ef05bc10d81e281eb01ec708885a814b0bd46e0855b03ca347410580a500be073c653408388aa2f1c04140ef8392056410940ed914e126445840e7801a228a007c12f11210006000800e81c700040ae4079800201e2070c0010369037e00081ba8067000401940db8002036a06ac00101a902be00080ae8137000404d402b800200aa055c0010155036600088fc81a30004642408180020202066c00118b901de0008076813f000414540878002348a03ec00100f902160008c6480e3000429d406f800216c2008c01111b100f629685330b1100de157801302821a3c07640318d8605a2002c0010ada17cc00285f500c2017c064402f82aa1a34721402589ee188c30e88dc80471874177402181de04aa008c62313210026444886b10fa04c445c4007829e00da001c1f503090006003800300020d2c0d54007800e000c00085a10a5e14d42d584db0a521374008802108ae183c04385890012048410283a115e218640d940078046000c2d0852f0a52183c0438589000e0482011c0210023169c00180f4800f137426d8515000600c457d40038b4216ac00180530022001c2658ddd130d001e003801101c6000a003c4850006014c2d0852f0c1e027c0b580068023000c00880d1007e00f401d85a10b56136c26e8ddd03e603e43d1879b0f3a1e7c2808a11048d004600184d3080611e42418c3b0021001e19180d1007e00ec26d84dd0f421efc3e681890219000e00380030b4214bc294859b0c1e06fa003c007004a000c1428007004a08b40fc802300e2) (ReplayFast.packedGroup 6 0x183400785d90baa175c1648d551722039c6d28b91006a33ec68c8363002e0cc40774035806a089202ac3ef00a7006c028c8d90c5a009201bc551047a01f401b400f8bae00fc31688b080030004007404f80022422026c0010385010e00082fc807f0004459403d800222a201dc00110dd00e60008884805f000445f402d80022242014c00111a9009600088da8047000444f401d8002219200cc56d1bbe075c2b440118102004200ac00102c100360008024801315bc00f8e09014500060008039005d000601c80a911be00242dd80010106231c0208c3902f204e410b81ad001a2eda000c08300120fbc350856d0b76005400085f1080635142448071010601046a988c7000230e409c821700fe12dc0a58b0a8013020c0488627010602440278179187217c402888bd0d421afc1f780090b32168c2ec848d003200b2000c041010602446f78c39010605e4027802904d604e40008023173500060008c39010609ac00e8139009e05e40de803b172618dc458848d033d00ee61c826b0045007661c8139009e020c0bc801d173d00a66488c39014a00a2016c01317a900a60418179187204e40d68c39003b00e410b4009807222c2000c0410002167c61c80091a1e04e2004c0010b3e341c6f780010b3e16942d7803d009e020c004801c804718dc10b401d85ea020c0bc8c39003a07f40118029005a2e7c5e48be30b0a01a2014c01d0196020c0bc8c39007615ec026401d810605e4014803b021601d400e8042807b17c404b403b863e0c7400ecc4104b6097400e40299872020c04d402385ea020c0bc85af0b3e156c61c85f103fa331c01680570266027c18e400180520002004c0910d423392000cdef00020fdc2f885bf004601bc2ed803d0026020c157804f02f230e45ea802d0ade002417a8cf500aa00ec0688321189a0262004c2af063a00fc5e740019bde30e404185f10b7e008c1578179009e00f4004890b17aa00b4000813700aa04545c940098be216fc0118def010600f40278179055e30e40098bd5005a014c00081370011015e0418179187200b4049805680ab079402a404d8086013408a8627020d015e61c808302f200b40308bdc80a300e446f404f81060182021c127013900fe01c804f11bd00f604181128077156c16a82f503ca122410540238bbe008a01cc08300a100de5fb89a90db500be00d88d88043365c020401b8c6a18e4463808302f9005e00b8b83170a10645c0400d896e2e6a001c00d00360174032800302c601ac01080af18e602b400d800d0006018c03285bb044a33c405a401b8036003405b401b84a6000c2c8801b0c22059a00dc06700be006c021400d84a6000c2c8815f001a048c00d805f07fa17dc0b18c730b8a022c0b2401b803600fc101400d8006057c129816318e616442e285f718d6010c094801b001a3674045400d8006058c63985f7001a023403c400d84a6000c2c880431b5e31aa001c003001a100c2dd84d103621344001800d0246094c05885bb1a8a05ec06786890ada3384042823e801b134c2dd81608007094c63580b10b8a000c2b68ce10c22003415a8d491ba6035c2a880370b12315428d400d84a631ac058892b1ba60ad2001c25300b216ec00182cf03d201ec039802e8007094c02c8c6b016216ec2e28057048631cc6e48dd3047e14e401e800300f6030427582b5007602d40bd8039082611e46e1800d020600ba02bc0b700ae094c63580b10b8a17dc1f5808a80af094c63580b10b8a17dc05b8057011602361fd84d08117027c6d7405784a6023402c808b0166015c04a8040811703fc12980590b76015c081808a816f16ec05ac4d30d1102ce1ca81a702b6015c081403784a617140428037032237ec0c3406b84a60b3c6398dcf022e01aa058c1d501c902be15482ab003502ae2358040805714ac01540a386321852050ccb51a3e31e410e855101b102761828892813700b40a14095820612dc259813b01f9024e1958208800b0014268408b82fe1fd2040c47b024900ce2a78032802b17146f982f30bfe1534040888d0b8a17fc2a6821f0102218400a8449010201042e285ff0a9a37cc17985c1043e04e444d812f011211a40fd8b13012a030c19f8b9c802b02042e285ff0a9a005445d40818c4a022a00ac081073200541f6821917221352045c21f011618d4431408b811601042e285ff1be60bcc2e082310c6a022404988bd1c2a237a049c449044e11a409c8b1303ee2e92045c5c10c6a2272040c0910b8a060203cc5c5013e070200bc0f3002d01de2a783b480e333cc03c4069823622ea007c00f117d018604881710081016e6e98c1a80a7124404840518c6e0242027c307111d013618f8d0a809711e42664041838e010404886370ff501061088c6f0ff100ae0158144800b00ac002403f8056037201dc02b017900e601580b6806f00ac05a4035805602ca00ec02b0161006e0158068800f001c178856d0a9e163c2c481d70036031c37e823e80371a842b6854f0b12006c1c1858f000e0bc40d183ef062a374c223401b89a604140484007800e15b46ef400784a633842b68d090a9e00740f5892b059e001c6e980fb0a722dc400d805b039e08fc6ac8d210b11007601583ef0b8a153c2b685f3010202ec00e85d501b5007601585f30ada153c1658071071a02041298ce11a12)) (q (ReplayFast.packedGroup 4 0x120c6b7804709a601141d94011801a15b42c484fd00aa002c04380010c5a1b74458851318e2234c0ce8017015600c2005c00d000218b42b68ddf113a1b74458800f0222163c2a588cf001232bc45e40098b6e135c2f5844d07d20d1400b86f90dde007c2e3800311061b9c127888e800b000400d802480030054009805506021a8401f802d0ada000400c80111bbe00bc05083e9199e005c24c8389001607740ef801d1b7a00ea000c04d0082008c00280170012060c021801d1886022409c8001161d00160028022801700bc013802c800b006c01280150016001c65780050095002e350803f070a00b401783e9093200a418b803900160102014c6a1007e00bc1f48055060200b401d81df004f010402680010581005e01e862d114d004e00186be801f0bb4020400780aa0dc418c40058886111401540038bae005400784d3004e00140128055002a175c0078005062a18342ec85d50be6000c01b80330025000e02a80150bae003c00285d909a60c542ea81b7002e000c157804f011e00f2001c0550bb2003c18a85d5000e000c17880138026010200bc18d014e017c0844013805200ec01c802302920072007c05700a601542ec85d7062a183400785d51b4a2e4401a8cfb1a320894050805b01ce24ac1b18013002d015e0298055062a) (q (ReplayFast.packedGroup 2 0xc2ea8007046e012c23c8443006a1342004c00d000218b42b686dd1162003c008854f0a96227400488ce8023002c00680010c5a15b436e88b1001e01542c4808709fa075c00888cf0a7e16dc004889d199e005c00985d50a1e00541a584e70daa10bc0104015890601dc1d9806d018a065c22280488027) (ReplayFast.packedGroup 1 0x30c5e18c4000809080070014006400180a20034000856d0c5a002c00488bd0d7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18573 : (runProg 6 (evenMask 217) (s18573,get4 s18573 0) p18573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h79 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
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
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18573 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4754 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1119,Z6082,Z1119,Z1119⟩,⟨(R u106 Z2174 106),Z7641,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u65 Z218 65),(R (R Z4962 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1340,Z6374,Z1340,Z1340⟩,(R u106 Z2380 106),Z3528⟩,⟨⟨(R Z544 u79 79),(R Z5311 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1553,Z6733,Z1553,Z1553⟩,Z2668,Z3950⟩,⟨⟨(R u1 Z814 1),Z5800,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),Z7241,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u64 Z2877 64),Z4366⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4842 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1177,(R Z6158 u111 111),Z1177,Z1177⟩,⟨Z2210,(R Z7751 u111 111),Z2210,Z2210⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z328 u79 79),(R (R Z5003 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1395 32),Z6450,(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R Z2423 u15 15),Z3639⟩,⟨⟨(R u68 Z586 68),Z5422,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6790 u111 111),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u53 Z2731 53),(R (R Z4058 u15 15) u79 79)⟩,⟨⟨Z930,(R Z5844 u124 124),Z930,Z930⟩,⟨Z1935,Z7305,Z1935,Z1935⟩,(R u121 Z2936 121),Z4608⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4881 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1230 u96 96),Z6234,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u106 Z2269 106),Z3353⟩,⟨⟨(R u68 Z366 68),(R (R Z5035 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1471,Z6526,Z1471,Z1471⟩,(R u64 Z2470 64),Z3737⟩,⟨⟨Z653,Z5586,Z653,Z653⟩,⟨(R u1 Z1663 1),Z6876,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2759 53),(R (R Z4116 u15 15) u79 79)⟩,⟨⟨(R u4 Z987 4),(R Z5867 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1977,Z7424,Z1977,Z1977⟩,(R u121 Z2979 121),(R Z4681 u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4917 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1288,Z6302,Z1288,Z1288⟩,Z2350,Z3424⟩,⟨⟨Z440,(R (R Z5056 u15 15) u79 79),Z440,Z440⟩,⟨Z1510,(R Z6630 u104 104),Z1510,Z1510⟩,(R u121 (R u117 Z2551 117) 121),Z3823⟩,⟨⟨Z669,Z5717,Z669,Z669⟩,⟨Z1815,Z7070,Z1815,Z1815⟩,(R u53 Z2810 53),Z4250⟩,⟨⟨(R u117 Z1053 117),Z6010,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2052,(R Z7475 u104 104),Z2052,Z2052⟩,(R u64 Z3069 64),(R Z4724 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4773 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,Z6106,Z1126,Z1126⟩,⟨(R u106 Z2180 106),(R Z7674 u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3211⟩,⟨⟨Z248,(R (R Z4971 u15 15) u79 79),Z248,Z248⟩,⟨Z1363,(R Z6390 u111 111),Z1363,Z1363⟩,(R u106 Z2391 106),Z3566⟩,⟨⟨(R u4 Z555 4),Z5325,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1558 32),(R Z6745 u111 111),(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2677,(R (R (R Z3976 u15 15) u78 78) u79 79)⟩,⟨⟨Z864,(R Z5811 u124 124),Z864,Z864⟩,⟨(R u53 Z1885 53),Z7252,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R Z2906 u104 104) u128 128),Z4418⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4847 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1182,Z6178,Z1182,Z1182⟩,⟨(R Z2237 u111 111),(R (R Z7805 u104 104) u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u64 Z3275 64)⟩,⟨⟨Z334,(R (R Z5010 u15 15) u79 79),Z334,Z334⟩,⟨Z1422,Z6474,Z1422,Z1422⟩,Z2456,Z3689⟩,⟨⟨(R u68 Z592 68),Z5493,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6818,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,(R u117 Z2738 117),(R (R Z4080 u15 15) u79 79)⟩,⟨⟨Z964,(R Z5850 u124 124),Z964,Z964⟩,⟨Z1955,Z7343,Z1955,Z1955⟩,(R u121 Z2941 121),(R Z4638 u124 124)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4887 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1235,Z6250,Z1235,Z1235⟩,Z2295,Z3373⟩,⟨⟨Z387,(R (R Z5040 u15 15) u79 79),Z387,Z387⟩,⟨Z1476,Z6554,Z1476,Z1476⟩,(R u64 Z2474 64),Z3743⟩,⟨⟨Z657,Z5680,Z657,Z657⟩,⟨(R u65 Z1703 65),Z6985,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2763 53),Z4162⟩,⟨⟨(R u68 Z1002 68),Z5954,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1995,(R Z7431 u111 111),Z1995,Z1995⟩,(R u57 Z3002 57),Z4690⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4923 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1305,Z6318,Z1305,Z1305⟩,Z2357,Z3456⟩,⟨⟨(R Z466 u42 42),Z5113,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u32 Z1514 32),Z6646,(R u32 Z1514 32),(R u32 Z1514 32)⟩,Z2582,Z3841⟩,⟨⟨Z676,Z5721,Z676,Z676⟩,⟨(R u4 Z1825 4),(R Z7076 u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2822 53),Z4272⟩,⟨⟨(R u117 Z1064 117),Z6030,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2095 57),(R Z7483 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3076,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4795 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,Z6122,Z1135,Z1135⟩,⟨(R u106 Z2186 106),Z7714,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z276 u78 78),(R (R Z4977 u15 15) u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1374,Z6410,Z1374,Z1374⟩,Z2404,Z3579⟩,⟨⟨(R u4 Z563 4),Z5397,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1590,Z6770,Z1590,Z1590⟩,Z2699,(R Z4023 u78 78)⟩,⟨⟨Z895,Z5834,Z895,Z895⟩,⟨(R u117 Z1907 117),Z7295,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R (R Z2910 u104 104) u128 128),Z4520⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4854 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1197 32),Z6194,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2241 u111 111),(R Z7824 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6494,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,(R u64 Z2460 64),Z3696⟩,⟨⟨Z644,Z5541,Z644,Z644⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6827,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,(R u117 Z2744 117),(R (R Z4092 u15 15) u79 79)⟩,⟨⟨Z969,Z5856,Z969,Z969⟩,⟨Z1969,Z7351,Z1969,Z1969⟩,(R u121 Z2945 121),Z4651⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4894 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1265 121),Z6266,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2320,Z3386⟩,⟨⟨(R u65 Z415 65),(R (R Z5046 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1499,(R Z6578 u104 104),Z1499,Z1499⟩,(R (R (R Z2504 u104 104) u111 111) u128 128),Z3757⟩,⟨⟨Z661,Z5692,Z661,Z661⟩,⟨(R u106 Z1755 106),(R Z7028 u111 111),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u117 Z2783 117),Z4182⟩,⟨⟨(R u68 Z1010 68),Z5970,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2026 u104 104),Z7436,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u57 Z3014 57),(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4936 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1326,Z6334,Z1326,Z1326⟩,Z2364,Z3472⟩,⟨⟨(R Z487 u78 78),Z5189,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1531,(R Z6666 u104 104),Z1531,Z1531⟩,Z2611,Z3866⟩,⟨⟨(R u32 Z774 32),(R Z5729 u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u4 Z1834 4),Z7114,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2836 117),(R Z4302 u124 124)⟩,⟨⟨Z1088,Z6046,Z1088,Z1088⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7502,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 (R u117 Z3136 117) 121),(R (R (R Z4742 u15 15) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4824 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1160,Z6142,Z1160,Z1160⟩,⟨Z2194,(R (R Z7720 u104 104) u111 111),Z2194,Z2194⟩,(R u64 Z3265 64)⟩,⟨⟨(R Z302 u15 15),(R (R Z4995 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1390,(R Z6426 u104 104),Z1390,Z1390⟩,Z2412,Z3595⟩,⟨⟨(R u68 Z577 68),Z5414,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6782,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2715,(R Z4034 u78 78)⟩,⟨⟨Z914,Z5839,Z914,Z914⟩,⟨(R u117 Z1914 117),(R Z7301 u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2930 121),Z4552⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4872 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1218,Z6214,Z1218,Z1218⟩,(R Z2264 u42 42),(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨(R u4 Z352 4),(R (R Z5031 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1447,(R Z6510 u104 104),Z1447,Z1447⟩,Z2465,Z3727⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5578 u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u32 Z1623 32),(R Z6845 u111 111),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u117 Z2751 117),(R (R Z4108 u15 15) u79 79)⟩,⟨⟨(R u4 Z980 4),(R Z5861 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1973 u104 104),(R Z7392 u111 111),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z2953 57),Z4670⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4901 u78 78) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1274 121),(R Z6282 u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2344 u111 111),Z3415⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5051 u15 15) u79 79) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1503 32),Z6610,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3789⟩,⟨⟨Z665,Z5703,Z665,Z665⟩,⟨Z1787,Z7058,Z1787,Z1787⟩,(R u117 Z2787 117),Z4226⟩,⟨⟨(R u68 Z1016 68),Z5990,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2032,(R Z7447 u104 104),Z2032,Z2032⟩,(R u121 Z3038 121),Z4714⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4951 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1336,Z6354,Z1336,Z1336⟩,(R u106 Z2375 106),Z3495⟩,⟨⟨Z517,Z5292,Z517,Z517⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6690 u111 111),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2661,Z3876⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z5751 u124 124),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u68 Z1848 68),(R Z7134 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2847 117),Z4342⟩,⟨⟨Z1113,Z6062,Z1113,Z1113⟩,⟨(R u121 Z2126 121),Z7633,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3158,(R (R (R Z4747 u15 15) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4764 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1123,(R Z6090 u111 111),Z1123,Z1123⟩,⟨(R u106 Z2175 106),(R Z7661 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4963 u15 15) u79 79) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1341,(R Z6378 u104 104),Z1341,Z1341⟩,(R u106 Z2385 106),Z3531⟩,⟨⟨Z546,Z5313,Z546,Z546⟩,⟨(R u32 Z1554 32),Z6737,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2671,Z3954⟩,⟨⟨(R u65 Z840 65),Z5801,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1864 68),Z7243,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2878,Z4398⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4843 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1178,Z6162,Z1178,Z1178⟩,⟨Z2223,(R (R Z7756 u104 104) u111 111),Z2223,Z2223⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨(R Z329 u79 79),(R (R Z5004 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1398,Z6462,Z1398,Z1398⟩,(R Z2425 u15 15),Z3642⟩,⟨⟨(R u68 Z587 68),Z5429,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1608 32),Z6791,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u53 Z2732 53),(R (R Z4062 u15 15) u79 79)⟩,⟨⟨Z935,Z5846,Z935,Z935⟩,⟨Z1937,(R Z7337 u104 104),Z1937,Z1937⟩,(R u121 Z2937 121),(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4883 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1232 u96 96),Z6238,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u106 Z2279 106),Z3355⟩,⟨⟨(R u68 Z371 68),(R (R Z5037 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1472,Z6538,Z1472,Z1472⟩,(R u64 Z2471 64),Z3738⟩,⟨⟨Z654,Z5655,Z654,Z654⟩,⟨(R u65 Z1689 65),(R Z6878 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2760 53),(R (R Z4118 u15 15) u79 79)⟩,⟨⟨(R u4 Z989 4),(R Z5869 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1982,Z7425,Z1982,Z1982⟩,(R u121 (R u106 Z2980 106) 121),(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1299,Z6306,Z1299,Z1299⟩,Z2351,Z3425⟩,⟨⟨Z461,Z5065,Z461,Z461⟩,⟨(R u32 Z1511 32),Z6634,(R u32 Z1511 32),(R u32 Z1511 32)⟩,Z2560,Z3829⟩,⟨⟨Z670,Z5718,Z670,Z670⟩,⟨Z1816,Z7071,Z1816,Z1816⟩,(R u53 Z2817 53),Z4252⟩,⟨⟨(R u117 Z1056 117),Z6014,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2053,(R (R Z7476 u104 104) u111 111),Z2053,Z2053⟩,(R u64 Z3070 64),(R Z4726 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4783 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,Z6110,Z1127,Z1127⟩,⟨(R u106 Z2183 106),Z7683,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u64 Z3221 64)⟩,⟨⟨Z249,(R (R Z4972 u15 15) u79 79),Z249,Z249⟩,⟨Z1368,Z6394,Z1368,Z1368⟩,(R Z2398 u78 78),Z3570⟩,⟨⟨(R u4 Z557 4),Z5326,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1560 32),Z6764,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2681,(R Z3982 u78 78)⟩,⟨⟨Z882,Z5819,Z882,Z882⟩,⟨(R u117 Z1900 117),(R Z7254 u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z2907 u128 128),(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4851 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1184 32),Z6182,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2238 u111 111),(R Z7806 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u4 Z335 4),(R (R Z5011 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1423,Z6478,Z1423,Z1423⟩,(R u64 Z2457 64),Z3690⟩,⟨⟨Z595,(R Z5506 u124 124),Z595,Z595⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6821,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,(R u117 Z2740 117),(R (R Z4086 u15 15) u79 79)⟩,⟨⟨Z966,(R Z5851 u124 124),Z966,Z966⟩,⟨Z1957,Z7344,Z1957,Z1957⟩,(R u121 Z2942 121),Z4642⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4888 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1239 57),Z6254,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2299,Z3382⟩,⟨⟨(R u1 Z389 1),(R (R Z5041 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R Z6558 u111 111),Z1487,Z1487⟩,Z2493,Z3749⟩,⟨⟨Z658,(R Z5684 u124 124),Z658,Z658⟩,⟨Z1712,(R Z6986 u104 104),Z1712,Z1712⟩,(R u117 Z2780 117),Z4166⟩,⟨⟨(R u68 Z1004 68),Z5958,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1998,Z7432,Z1998,Z1998⟩,(R u57 Z3003 57),Z4694⟩⟩,⟨⟨⟨Z175,(R (R Z4929 u15 15) u79 79),Z175,Z175⟩,⟨Z1310,Z6322,Z1310,Z1310⟩,Z2358,Z3469⟩,⟨⟨Z469,Z5114,Z469,Z469⟩,⟨(R u32 Z1515 32),(R Z6654 u104 104),(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2602,Z3854⟩,⟨⟨Z758,(R Z5722 u124 124),Z758,Z758⟩,⟨(R u4 Z1827 4),(R Z7079 u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2833 117),Z4286⟩,⟨⟨(R u117 Z1067 117),Z6034,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7484,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4737 u15 15) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4798 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1151,Z6126,Z1151,Z1151⟩,⟨(R u106 Z2187 106),(R Z7715 u111 111),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R Z279 u78 78),(R (R Z4978 u15 15) u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1375,Z6414,Z1375,Z1375⟩,Z2406,Z3589⟩,⟨⟨(R u4 Z564 4),Z5398,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1592,Z6775,Z1592,Z1592⟩,Z2704,(R Z4026 u78 78)⟩,⟨⟨Z899,(R Z5835 u124 124),Z899,Z899⟩,⟨(R u117 Z1909 117),Z7296,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R Z2911 u104 104) u128 128),Z4528⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4855 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1209,Z6202,Z1209,Z1209⟩,⟨Z2242,(R (R Z7834 u104 104) u111 111),Z2242,Z2242⟩,(R u64 Z3281 64)⟩,⟨⟨(R u4 Z346 4),(R (R Z5027 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1444 u124 124),Z6498,(R Z1444 u124 124),(R Z1444 u124 124)⟩,(R u64 Z2462 64),Z3719⟩,⟨⟨Z645,Z5567,Z645,Z645⟩,⟨(R u32 Z1620 32),Z6829,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u117 Z2745 117),(R (R Z4094 u15 15) u79 79)⟩,⟨⟨Z970,Z5858,Z970,Z970⟩,⟨Z1970,(R Z7384 u104 104),Z1970,Z1970⟩,(R u57 Z2948 57),Z4654⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4895 u78 78) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1268 121),(R Z6270 u104 104),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2321,Z3390⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1500,Z6594,Z1500,Z1500⟩,(R (R (R Z2505 u104 104) u111 111) u128 128),Z3763⟩,⟨⟨Z662,Z5693,Z662,Z662⟩,⟨Z1761,Z7053,Z1761,Z1761⟩,(R u117 Z2784 117),Z4186⟩,⟨⟨(R u68 Z1012 68),Z5974,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2027 u104 104) u111 111),Z7440,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u57 Z3015 57),(R Z4699 u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4937 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1328,(R Z6338 u111 111),Z1328,Z1328⟩,Z2368,Z3475⟩,⟨⟨Z493,(R Z5191 u124 124),Z493,Z493⟩,⟨Z1533,Z6674,Z1533,Z1533⟩,Z2623,Z3868⟩,⟨⟨(R Z780 u15 15),Z5730,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1836 4),Z7116,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2843 117),Z4306⟩,⟨⟨Z1100,Z6050,Z1100,Z1100⟩,⟨(R u121 Z2121 121),Z7580,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u117 Z3142 117) 121),(R (R (R Z4743 u15 15) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4825 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1161,(R Z6146 u104 104),Z1161,Z1161⟩,⟨Z2196,(R Z7724 u111 111),Z2196,Z2196⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z303 u15 15),(R (R Z4998 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1391,Z6430,Z1391,Z1391⟩,Z2413,Z3596⟩,⟨⟨(R u68 Z580 68),(R Z5415 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1601 u96 96),Z6783,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R Z2716 u124 124),(R (R Z4038 u78 78) u124 124)⟩,⟨⟨Z915,(R Z5840 u124 124),Z915,Z915⟩,⟨(R u117 Z1917 117),Z7302,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2932 121),Z4596⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4876 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1221,Z6218,Z1221,Z1221⟩,(R Z2265 u42 42),Z3337⟩,⟨⟨(R u4 Z353 4),(R (R Z5032 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1450,Z6514,Z1450,Z1450⟩,Z2467,Z3729⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5579,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z6860 u111 111),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,(R u117 Z2752 117),(R (R (R Z4110 u15 15) u79 79) u124 124)⟩,⟨⟨(R u4 Z982 4),Z5864,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1974 u104 104),Z7393,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z2955 57),Z4676⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4902 u78 78) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1276 121),Z6286,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2346,Z3417⟩,⟨⟨(R u65 Z430 65),(R (R Z5052 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1504 32),Z6614,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3792⟩,⟨⟨Z666,Z5704,Z666,Z666⟩,⟨Z1790,Z7059,Z1790,Z1790⟩,(R u117 Z2788 117),Z4238⟩,⟨⟨(R u53 Z1027 53),Z5998,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2033,(R Z7450 u111 111),Z2033,Z2033⟩,(R u121 Z3039 121),Z4718⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4952 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1337,Z6358,Z1337,Z1337⟩,Z2376,Z3498⟩,⟨⟨(R Z518 u15 15),(R Z5295 u124 124),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6694,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2665,Z3877⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z5789,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u68 Z1853 68),(R Z7159 u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2848 117),Z4346⟩,⟨⟨Z1114,Z6070,Z1114,Z1114⟩,⟨(R u106 Z2163 106),Z7634,(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3183,(R (R (R (R Z4748 u15 15) u78 78) u79 79) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4766 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1124,Z6094,Z1124,Z1124⟩,⟨(R u106 Z2177 106),Z7663,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3208 u128 128)⟩,⟨⟨Z225,(R (R Z4964 u15 15) u79 79),Z225,Z225⟩,⟨Z1349,Z6382,Z1349,Z1349⟩,(R u106 Z2386 106),Z3538⟩,⟨⟨(R u4 Z548 4),Z5319,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1555 32),Z6738,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2674,Z3958⟩,⟨⟨(R u65 Z843 65),(R Z5804 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1874 53),(R Z7245 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u64 Z2879 64),(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4844 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1179,Z6170,Z1179,Z1179⟩,⟨Z2224,(R Z7757 u104 104),Z2224,Z2224⟩,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨Z330,(R (R Z5005 u15 15) u79 79),Z330,Z330⟩,⟨(R u32 Z1401 32),Z6466,(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2454,Z3647⟩,⟨⟨(R u68 Z589 68),(R Z5485 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1609 32),Z6795,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u53 Z2736 53),(R (R Z4066 u15 15) u79 79)⟩,⟨⟨Z938,(R Z5847 u124 124),Z938,Z938⟩,⟨Z1939,Z7339,Z1939,Z1939⟩,(R u121 Z2938 121),Z4614⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4884 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1233 u96 96),Z6242,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u106 Z2281 106),Z3357⟩,⟨⟨(R u68 Z372 68),(R (R Z5038 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1473,(R Z6546 u104 104),Z1473,Z1473⟩,Z2472,Z3739⟩,⟨⟨Z655,Z5656,Z655,Z655⟩,⟨(R u65 Z1698 65),Z6879,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2761 53),(R (R Z4120 u15 15) u79 79)⟩,⟨⟨(R u4 Z990 4),Z5871,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,(R Z7428 u104 104),Z1984,Z1984⟩,(R u121 (R u106 Z2982 106) 121),(R Z4683 u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4919 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1300,Z6310,Z1300,Z1300⟩,Z2352,Z3427⟩,⟨⟨(R Z462 u42 42),Z5072,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u32 Z1512 32),Z6638,(R u32 Z1512 32),(R u32 Z1512 32)⟩,Z2576,Z3830⟩,⟨⟨Z671,Z5719,Z671,Z671⟩,⟨Z1817,Z7072,Z1817,Z1817⟩,(R u53 Z2818 53),Z4254⟩,⟨⟨(R u117 Z1058 117),(R Z6018 u111 111),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2055,(R Z7477 u104 104),Z2055,Z2055⟩,(R u64 Z3071 64),(R Z4728 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4784 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,Z6114,Z1128,Z1128⟩,⟨(R u106 Z2184 106),(R Z7712 u104 104),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3255⟩,⟨⟨Z250,(R (R Z4975 u15 15) u79 79),Z250,Z250⟩,⟨Z1372,Z6402,Z1372,Z1372⟩,Z2402,Z3575⟩,⟨⟨(R u4 Z560 4),Z5368,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1562 32),Z6768,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2693,(R Z3984 u78 78)⟩,⟨⟨Z885,Z5821,Z885,Z885⟩,⟨(R u117 Z1903 117),(R Z7275 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2908 u104 104),Z4506⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4852 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1186,Z6186,Z1186,Z1186⟩,⟨Z2239,(R Z7812 u111 111),Z2239,Z2239⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨(R u4 Z339 4),(R (R Z5021 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1441 u96 96),(R Z6482 u111 111),(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2458,Z3691⟩,⟨⟨Z599,(R Z5507 u124 124),Z599,Z599⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z6823 u104 104),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,(R u117 Z2741 117),(R (R Z4088 u15 15) u79 79)⟩,⟨⟨Z967,Z5852,Z967,Z967⟩,⟨Z1959,Z7346,Z1959,Z1959⟩,(R u121 Z2943 121),Z4646⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4890 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1242 57),Z6258,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2316,Z3384⟩,⟨⟨(R u1 Z392 1),(R (R Z5042 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1495,Z6562,Z1495,Z1495⟩,(R (R (R Z2501 u104 104) u111 111) u128 128),Z3754⟩,⟨⟨Z659,Z5685,Z659,Z659⟩,⟨(R Z1738 u42 42),(R Z6989 u111 111),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u117 Z2781 117),Z4174⟩,⟨⟨(R u68 Z1006 68),Z5962,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2024 u104 104) u111 111),Z7434,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u57 Z3010 57),Z4696⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4930 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1320,(R Z6326 u104 104),Z1320,Z1320⟩,Z2362,Z3470⟩,⟨⟨(R u106 Z470 106),Z5168,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u32 Z1516 32),(R Z6658 u104 104),(R u32 Z1516 32),(R u32 Z1516 32)⟩,Z2607,Z3860⟩,⟨⟨(R u32 Z770 32),Z5723,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u4 Z1828 4),Z7107,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2834 117),Z4296⟩,⟨⟨(R u117 Z1069 117),Z6038,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7490,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4739 u15 15) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4809 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1153,Z6130,Z1153,Z1153⟩,⟨(R u106 Z2188 106),Z7716,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R Z280 u78 78),(R (R Z4991 u15 15) u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1384,Z6418,Z1384,Z1384⟩,Z2407,Z3593⟩,⟨⟨(R u4 Z566 4),(R Z5400 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1594,(R Z6776 u111 111),Z1594,Z1594⟩,(R Z2713 u124 124),(R Z4028 u78 78)⟩,⟨⟨Z908,(R Z5836 u124 124),Z908,Z908⟩,⟨(R u117 Z1911 117),Z7297,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2928 57),(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4857 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1212,Z6206,Z1212,Z1212⟩,⟨Z2248,(R (R Z7837 u104 104) u111 111),Z2248,Z2248⟩,(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨(R u4 Z347 4),(R (R Z5028 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6502,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2463,Z3725⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5569 u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6835,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,(R u117 Z2747 117),(R (R Z4102 u15 15) u79 79)⟩,⟨⟨(R u4 Z973 4),Z5859,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1971 u104 104),(R Z7386 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u57 Z2950 57),Z4660⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4898 u78 78) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1270 121),Z6274,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2330,Z3412⟩,⟨⟨(R u65 Z421 65),(R (R Z5049 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1501 32),Z6602,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R (R Z2506 u104 104) u128 128),Z3775⟩,⟨⟨Z663,Z5698,Z663,Z663⟩,⟨Z1765,Z7056,Z1765,Z1765⟩,(R u117 Z2785 117),Z4206⟩,⟨⟨(R u68 Z1013 68),Z5978,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7441 u111 111),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u121 Z3036 121),Z4702⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4944 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1331,Z6342,Z1331,Z1331⟩,(R Z2370 u42 42),Z3488⟩,⟨⟨(R Z514 u15 15),Z5234,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1535,(R Z6678 u111 111),Z1535,Z1535⟩,Z2634,Z3873⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z5735 u124 124),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1837 4),Z7118,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2845 117),Z4310⟩,⟨⟨Z1103,Z6054,Z1103,Z1103⟩,⟨(R u121 Z2123 121),Z7584,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u117 Z3148 117) 121),(R (R (R Z4744 u15 15) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4838 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1163,Z6150,Z1163,Z1163⟩,⟨Z2198,Z7728,Z2198,Z2198⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R Z306 u15 15),(R (R (R Z4999 u15 15) u79 79) u124 124),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1393,Z6434,Z1393,Z1393⟩,Z2415,Z3613⟩,⟨⟨(R u68 Z581 68),(R Z5416 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6784,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R Z2717 u124 124),(R (R Z4039 u78 78) u124 124)⟩,⟨⟨Z917,Z5842,Z917,Z917⟩,⟨Z1919,Z7303,Z1919,Z1919⟩,(R u121 Z2933 121),Z4600⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4879 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1224,(R Z6222 u111 111),Z1224,Z1224⟩,Z2267,Z3341⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1469,Z6518,Z1469,Z1469⟩,(R u64 Z2468 64),Z3732⟩,⟨⟨(R Z650 u78 78),Z5583,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R (R Z6871 u104 104) u111 111),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,(R u53 Z2754 53),(R (R (R Z4112 u15 15) u79 79) u124 124)⟩,⟨⟨(R u4 Z984 4),Z5865,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1975,Z7400,Z1975,Z1975⟩,(R u121 Z2977 121),Z4678⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4903 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1277 121),Z6294,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2347 u111 111),Z3420⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5054 u15 15) u79 79) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1506,(R Z6618 u111 111),Z1506,Z1506⟩,(R u121 (R u117 Z2544 117) 121),Z3801⟩,⟨⟨Z667,(R Z5705 u124 124),Z667,Z667⟩,⟨Z1813,(R Z7062 u104 104),Z1813,Z1813⟩,(R u117 Z2789 117),(R Z4242 u124 124)⟩,⟨⟨(R u53 Z1032 53),Z6002,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2038,(R Z7458 u111 111),Z2038,Z2038⟩,(R u121 Z3040 121),Z4720⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4958 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1338,Z6362,Z1338,Z1338⟩,Z2377,Z3505⟩,⟨⟨(R Z540 u79 79),Z5297,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6702 u111 111),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2666,Z3881⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5794,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u68 Z1854 68),(R Z7161 u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2859,(R Z4358 u124 124)⟩,⟨⟨Z1116,Z6074,Z1116,Z1116⟩,⟨(R u106 Z2166 106),Z7635,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3204,(R (R (R Z4749 u15 15) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4767 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,Z6102,Z1125,Z1125⟩,⟨(R u106 Z2178 106),Z7665,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3209⟩,⟨⟨Z228,(R (R Z4965 u15 15) u79 79),Z228,Z228⟩,⟨Z1358,Z6386,Z1358,Z1358⟩,Z2388,Z3540⟩,⟨⟨(R u4 Z551 4),(R Z5324 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1557 32),Z6739,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2675,(R (R (R Z3974 u15 15) u78 78) u79 79)⟩,⟨⟨Z859,(R Z5808 u124 124),Z859,Z859⟩,⟨(R u53 Z1879 53),Z7250,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2882,Z4414⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4846 u78 78) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1181,Z6174,Z1181,Z1181⟩,⟨(R Z2236 u111 111),(R Z7760 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨(R Z332 u79 79),(R (R (R Z5009 u15 15) u79 79) u124 124),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u32 Z1407 32),(R Z6470 u104 104),(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2455,Z3683⟩,⟨⟨(R u68 Z590 68),(R Z5491 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1612 32),Z6802,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u117 Z2737 117),(R (R Z4078 u15 15) u79 79)⟩,⟨⟨Z961,Z5849,Z961,Z961⟩,⟨Z1942,Z7341,Z1942,Z1942⟩,(R u121 Z2939 121),Z4618⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4885 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1234 u96 96),Z6246,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R Z2293 u124 124),Z3359⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1474,Z6550,Z1474,Z1474⟩,(R u64 Z2473 64),Z3741⟩,⟨⟨Z656,Z5661,Z656,Z656⟩,⟨(R u65 Z1700 65),(R Z6914 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2762 53),Z4122⟩,⟨⟨(R u68 Z999 68),(R Z5872 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1986,Z7430,Z1986,Z1986⟩,Z2999,Z4686⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4920 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1302,Z6314,Z1302,Z1302⟩,Z2356,Z3430⟩,⟨⟨(R Z464 u42 42),Z5087,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1513 32),(R Z6642 u111 111),(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2581,Z3837⟩,⟨⟨Z672,Z5720,Z672,Z672⟩,⟨Z1818,Z7073,Z1818,Z1818⟩,(R u53 Z2819 53),Z4258⟩,⟨⟨(R u117 Z1059 117),Z6022,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2056,(R Z7480 u111 111),Z2056,Z2056⟩,Z3072,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4792 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,Z6118,Z1129,Z1129⟩,⟨(R u106 Z2185 106),Z7713,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4976 u15 15) u79 79) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1373,Z6406,Z1373,Z1373⟩,Z2403,Z3577⟩,⟨⟨(R u4 Z561 4),(R Z5394 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1564,Z6769,Z1564,Z1564⟩,Z2698,(R Z4016 u78 78)⟩,⟨⟨Z887,Z5822,Z887,Z887⟩,⟨(R u117 Z1905 117),(R (R Z7280 u104 104) u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R Z2909 u104 104) u128 128),Z4510⟩⟩,⟨⟨⟨Z88,(R Z4853 u78 78),Z88,Z88⟩,⟨(R u32 Z1191 32),Z6190,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2240 u111 111),(R (R Z7820 u104 104) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨(R u4 Z341 4),(R (R Z5022 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6486,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,Z2459,Z3692⟩,⟨⟨Z609,Z5508,Z609,Z609⟩,⟨(R u32 Z1618 32),Z6825,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u117 Z2742 117),(R (R Z4090 u15 15) u79 79)⟩,⟨⟨Z968,Z5855,Z968,Z968⟩,⟨Z1968,Z7349,Z1968,Z1968⟩,(R u121 Z2944 121),Z4649⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4891 u78 78) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1248 57),Z6262,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2319,Z3385⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5044 u15 15) u79 79) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1498,Z6570,Z1498,Z1498⟩,(R (R Z2502 u104 104) u111 111),Z3756⟩,⟨⟨Z660,Z5691,Z660,Z660⟩,⟨(R u106 Z1749 106),Z6990,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 Z2782 117),(R Z4178 u124 124)⟩,⟨⟨(R u68 Z1008 68),Z5966,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2025 u104 104) u111 111),Z7435,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u57 Z3013 57),(R Z4697 u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4935 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1325,Z6330,Z1325,Z1325⟩,Z2363,Z3471⟩,⟨⟨(R u106 Z482 106),Z5177,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1518,(R (R Z6662 u104 104) u111 111),Z1518,Z1518⟩,Z2609,Z3861⟩,⟨⟨(R u32 Z772 32),Z5725,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u4 Z1831 4),(R Z7112 u104 104),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2835 117),Z4298⟩,⟨⟨Z1076,Z6042,Z1076,Z1076⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7501,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R Z4740 u15 15) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4822 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,Z6138,Z1158,Z1158⟩,⟨Z2189,(R Z7719 u104 104),Z2189,Z2189⟩,(R Z3263 u111 111)⟩,⟨⟨Z281,(R (R Z4994 u15 15) u79 79),Z281,Z281⟩,⟨Z1389,Z6422,Z1389,Z1389⟩,Z2409,Z3594⟩,⟨⟨(R u68 Z574 68),Z5402,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1597,Z6777,Z1597,Z1597⟩,(R Z2714 u124 124),(R Z4032 u78 78)⟩,⟨⟨Z913,Z5838,Z913,Z913⟩,⟨(R u117 Z1913 117),Z7298,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2929 57),Z4546⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4868 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1215,(R Z6210 u104 104),Z1215,Z1215⟩,⟨(R Z2263 u42 42),(R Z7838 u104 104),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨(R u4 Z351 4),(R (R Z5029 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6506,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u64 Z2464 64),Z3726⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5577,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6837,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,(R u117 Z2748 117),(R (R Z4106 u15 15) u79 79)⟩,⟨⟨(R u4 Z976 4),(R Z5860 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1972 u104 104),(R Z7389 u111 111),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u57 Z2951 57),Z4666⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4900 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1271 121),Z6278,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2342 u111 111),Z3413⟩,⟨⟨(R u65 Z422 65),(R (R Z5050 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1502 32),(R Z6606 u104 104),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3780⟩,⟨⟨Z664,(R Z5699 u124 124),Z664,Z664⟩,⟨Z1782,Z7057,Z1782,Z1782⟩,(R u117 Z2786 117),Z4222⟩,⟨⟨(R u68 Z1015 68),Z5986,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2029 u111 111),Z7442,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z3037 121),Z4706⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1335,Z6350,Z1335,Z1335⟩,(R Z2374 u42 42),Z3489⟩,⟨⟨(R Z515 u15 15),Z5288,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1544,Z6682,Z1544,Z1544⟩,Z2635,Z3875⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5743,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1838 4),Z7124,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2846 117),Z4314⟩,⟨⟨Z1105,Z6058,Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z7586,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u117 Z3149 117) 121),(R (R (R Z4746 u15 15) u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4841 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1165,Z6154,Z1165,Z1165⟩,⟨Z2207,Z7749,Z2207,Z2207⟩,(R u64 Z3269 64)⟩,⟨⟨Z317,(R (R Z5000 u15 15) u79 79),Z317,Z317⟩,⟨Z1394,Z6442,Z1394,Z1394⟩,Z2418,Z3620⟩,⟨⟨(R u68 Z583 68),Z5417,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6787 u104 104),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R Z2718 u124 124),(R Z4046 u78 78)⟩,⟨⟨Z922,Z5843,Z922,Z922⟩,⟨Z1924,(R Z7304 u111 111),Z1924,Z1924⟩,(R u121 Z2934 121),Z4604⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4880 u78 78) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1229 u96 96),Z6226,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2268 u42 42),Z3352⟩,⟨⟨(R u68 Z365 68),(R (R Z5034 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1470,(R Z6522 u111 111),Z1470,Z1470⟩,Z2469,Z3733⟩,⟨⟨(R Z651 u79 79),(R Z5585 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z6872 u104 104),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,(R u53 Z2758 53),(R (R Z4114 u15 15) u79 79)⟩,⟨⟨(R u4 Z986 4),(R Z5866 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1976 u104 104),Z7423,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 (R u106 Z2978 106) 121),Z4680⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4914 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1279 121),Z6298,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2348,Z3422⟩,⟨⟨Z436,(R (R (R Z5055 u15 15) u79 79) u124 124),Z436,Z436⟩,⟨Z1508,Z6622,Z1508,Z1508⟩,(R u121 (R u117 Z2550 117) 121),Z3806⟩,⟨⟨Z668,(R Z5706 u124 124),Z668,Z668⟩,⟨Z1814,(R Z7065 u111 111),Z1814,Z1814⟩,(R u53 Z2807 53),Z4246⟩,⟨⟨(R u53 Z1038 53),(R Z6006 u104 104),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2044,(R Z7474 u104 104),Z2044,Z2044⟩,(R u121 Z3041 121),(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4959 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1339,Z6370,Z1339,Z1339⟩,(R u106 Z2379 106),Z3527⟩,⟨⟨(R Z541 u79 79),Z5309,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6732,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2667,Z3930⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5799 u124 124),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u68 Z1859 68),(R Z7167 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u64 Z2876 64),Z4362⟩,⟨⟨Z1118,(R Z6078 u104 104),Z1118,Z1118⟩,⟨(R u106 Z2173 106),(R Z7640 u111 111),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R Z3205 u128 128),(R (R (R Z4750 u15 15) u78 78) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18573 ok18573)
