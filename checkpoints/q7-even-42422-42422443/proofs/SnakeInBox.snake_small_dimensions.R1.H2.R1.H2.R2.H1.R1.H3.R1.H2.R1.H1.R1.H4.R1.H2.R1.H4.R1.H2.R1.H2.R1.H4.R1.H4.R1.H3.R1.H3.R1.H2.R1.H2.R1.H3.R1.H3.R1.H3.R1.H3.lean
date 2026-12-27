import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s12177 : Store4 := (node (node (node (node (node (lf 90117) (lf 14027448521) (lf 3375461) (lf 1080977167783477326)) (node (lf 1543675923) (lf 136905372803273) (lf 837765197262700590) (lf 1044912086343942156)) (node (lf 1433771) (lf 958515) (lf 136347495727109) (lf 8560009908611962896406)) (node (lf 140200551768223) (lf 3244301) (lf 837765192095285294) (lf 17180622908))) (node (node (lf 1237127) (lf 12691900403601495359512) (lf 3391859) (lf 1117024657037197402)) (node (lf 10805780631) (lf 1941675) (lf 1080966174210916410) (lf 855762000700489742)) (node (lf 131403519221927) (lf 2039929) (lf 927837191353778222) (lf 936831191771381782)) (node (lf 1646665) (lf 3293467) (lf 113256409186358) (lf 999907975236386886))) (node (node (lf 1006739467) (lf 14966972575) (lf 3539325) (lf 5534662810227242549260)) (node (lf 88521357615247) (lf 7584211047) (lf 1144026463994478597) (lf 1044917583901540372)) (node (lf 3959873587) (lf 17181941996) (lf 1080966175754420282) (lf 140748226265120)) (node (lf 13893214411) (lf 3391803) (lf 918836585276473402) (lf 13893214411))) (node (node (lf 7600770206283894702214) (lf 1603345246266892386) (lf 10604306486) (lf 675616915825278988)) (node (lf 1319071) (lf 17114718415) (lf 138547525812310) (lf 936857579513495572)) (node (lf 104466155389082) (lf 141304358969585) (lf 138549069316182) (lf 1153025970023153712)) (node (lf 52232104501263) (lf 3260753) (lf 8855473085556978401338) (lf 52232104501263)))) (node (node (node (lf 90119) (lf 16174948557) (lf 3359079) (lf 9298239990318203011150)) (node (lf 151734014066692) (lf 909421) (lf 1135002771930857477) (lf 936826793187508238)) (node (lf 12550758539) (lf 8121131109) (lf 1080990363466727526) (lf 1153018271696814102)) (node (lf 139650795946142) (lf 3211535) (lf 8855355985369596788782) (lf 1153030369009254462))) (node (node (lf 598021) (lf 12765696389844770185242) (lf 3375481) (lf 1117024657037197412)) (node (lf 1270046982567772170) (lf 130857723052202) (lf 927853682484691020) (lf 891790797719519246)) (node (lf 8781442908838841073806) (lf 1024123) (lf 113260301500470) (lf 1044917583902081046)) (node (lf 5973352521) (lf 3162407) (lf 6711623734) (lf 999913472794493008))) (node (node (lf 10403029131) (lf 17248805073) (lf 3441023) (lf 1152999579327774732)) (node (lf 122606352326807) (lf 7449927759) (lf 1080977167783411717) (lf 1044923081459761172)) (node (lf 11437512784544503578662) (lf 2089087) (lf 927853684028194892) (lf 8560181050895361425440)) (node (lf 1679437) (lf 3350935) (lf 9298077849736501100602) (lf 1679437))) (node (node (lf 2214731791) (lf 108203214782563297027211302) (lf 113260301500421) (lf 792710506137124876)) (node (lf 1368103) (lf 13577312605488510992464) (lf 9060515930) (lf 114355115524116)) (node (lf 4228341815) (lf 17249050865) (lf 139648580960346) (lf 140749300269104)) (node (lf 113813078204559) (lf 3227993) (lf 9150666026733141884986) (lf 113813078204559)))) (node (node (node (lf 1130630) (lf 8855378520966094717072) (lf 3359083) (lf 131948912345174)) (node (lf 10201784454) (lf 892971) (lf 138546787041285) (lf 7674521152677973508110)) (node (lf 34637904994343) (lf 8121147479) (lf 1135039056553410672) (lf 999881586957058070)) (node (lf 175926021685296) (lf 3227925) (lf 1080959575597547566) (lf 140750239793214))) (node (node (lf 598057) (lf 191323345494106) (lf 3187075) (lf 9298240003512342544486)) (node (lf 12550627467) (lf 7315693645) (lf 112156897542149) (lf 936826793993306126)) (node (lf 3288719401) (lf 2072701) (lf 138549069316150) (lf 1153049058022850582)) (node (lf 14027399367) (lf 3309867) (lf 136347495727158) (lf 8560289163674697580624))) (node (node (lf 1206973497100812292) (lf 17181688016) (lf 10604306437) (lf 76969840640012)) (node (lf 122608365592731) (lf 7449731119) (lf 1135020364855738446) (lf 96763197653012)) (node (lf 2039961) (lf 14093884496544365527102) (lf 113260301598798) (lf 1153018272770555942)) (node (lf 114912724082829) (lf 3547567) (lf 1035930175722405946) (lf 114912724082829))) (node (node (lf 5435957261) (lf 130857387475110) (lf 10604306532) (lf 855760900920426508)) (node (lf 11678310534) (lf 141303419363505) (lf 131950455947354) (lf 122052099637268)) (node (lf 8523341879) (lf 3514795) (lf 1080990365010231398) (lf 999907975236206652)) (node (lf 8781650092566125265038) (lf 3391835) (lf 1080976068271849548) (lf 8781650092566125265038)))) (node (node (node (lf 188423) (lf 52232641372183) (lf 3457393) (lf 1135039055815114838)) (node (lf 5972893719) (lf 811051) (lf 102260621656069) (lf 1153012773601722382)) (node (lf 34637770711055) (lf 8523800631) (lf 1135043454599921784) (lf 7674737329858134196246)) (node (lf 56630687948871) (lf 3211543) (lf 1035930175722176566) (lf 8191291226307494019142))) (node (node (lf 1646727) (lf 69825364451415) (lf 3416479) (lf 9372081028500401651824)) (node (lf 10738679948) (lf 1974509) (lf 1080976069815566412) (lf 8560289127390813863950)) (node (lf 7583703057) (lf 14020088513050675347516) (lf 102265185288250) (lf 1153035864151556122)) (node (lf 15638077641) (lf 3424567) (lf 1135039055815114806) (lf 140752387293276))) (node (node (lf 1679501) (lf 827491) (lf 126452897726469) (lf 999876089398591500)) (node (lf 1318945) (lf 16175194287) (lf 131948912230405) (lf 17180360724)) (node (lf 94905178124558541550665754) (lf 140754602934462) (lf 1135020366399242318) (lf 8560226090190170095654)) (node (lf 1695823) (lf 3457357) (lf 1144016568389943354) (lf 1695823))) (node (node (lf 9731956877) (lf 66528037642343) (lf 138549069316101) (lf 891789697939456012)) (node (lf 7046832169) (lf 9445818464107210014896) (lf 139647037456474) (lf 140753058463764)) (node (lf 69823216705583) (lf 3211529) (lf 1144046257351671920) (lf 1044949469739221052)) (node (lf 62127843418129) (lf 3539291) (lf 1135019264605634636) (lf 62127843418129))))) (node (node (node (node (lf 155653) (lf 16174948559) (lf 3391845) (lf 1135020364117229646)) (node (lf 1812111379) (lf 131957033582792) (lf 927837185984806917) (lf 1153049057351761932)) (node (lf 1532075) (lf 974899) (lf 138546787418117) (lf 747680007421476886)) (node (lf 105015844126878) (lf 3260685) (lf 1080959575597170734) (lf 140752387293244))) (node (node (lf 1368199) (lf 1549304248486395928) (lf 3424627) (lf 1135039055815114842)) (node (lf 1253527) (lf 1958091) (lf 1116994970222804997) (lf 1153025967741452302)) (node (lf 131404458762415) (lf 1693419988264583272) (lf 1080959578684653614) (lf 8191291199919214952470)) (node (lf 5436416071) (lf 3178785) (lf 1080977167783411766) (lf 140750776664134))) (node (node (lf 1812045835) (lf 17114587295) (lf 3359103) (lf 6493893502061884063756)) (node (lf 105014166282395) (lf 8523751535) (lf 1144026464598868044) (lf 936833390257324052)) (node (lf 3691405347) (lf 17181941996) (lf 1116994972773449786) (lf 855771896305139744)) (node (lf 13758980235) (lf 3440955) (lf 8486421110491804434490) (lf 13758980235))) (node (node (lf 7600842263877932630150) (lf 57731273252903) (lf 102265185689658) (lf 8559964867118130970636)) (node (lf 1319065) (lf 17114718383) (lf 139646433148933) (lf 108857557303316)) (node (lf 12550750362) (lf 17249067257) (lf 139648580960342) (lf 1153030368069730352)) (node (lf 100949364644900102929465414) (lf 3342673) (lf 9150620990736868098106) (lf 100949364644900102929465414)))) (node (node (node (lf 155659) (lf 14027432081) (lf 3408231) (lf 9372026966613175435342)) (node (lf 151734215417860) (lf 893027) (lf 102263641554998) (lf 78071231315982)) (node (lf 1941681) (lf 8389566565) (lf 1135033558256893957) (lf 891795194289553430)) (node (lf 4228358177) (lf 3244303) (lf 1135002771931185198) (lf 1153035866567475262))) (node (node (lf 204817) (lf 12765696388745191309338) (lf 3408249) (lf 1135039055815114852)) (node (lf 1270064574753816586) (lf 7584194661) (lf 112155958018053) (lf 8191246159524894654478)) (node (lf 8781505959783715651726) (lf 1040507) (lf 10604019766) (lf 1044917583902113814)) (node (lf 7047094345) (lf 3227943) (lf 131948912263222) (lf 1044949469739286608))) (node (node (lf 10403045515) (lf 14966988961) (lf 3473791) (lf 675616911396077580)) (node (lf 122606352326799) (lf 7449927727) (lf 1080977169327194190) (lf 891809487940616212)) (node (lf 11437512784544503578646) (lf 14093884496544902529118) (lf 112160789938252) (lf 936836689329520672)) (node (lf 51132727140365) (lf 3375425) (lf 9371864826031473524794) (lf 51132727140365))) (node (node (lf 5435957263) (lf 130857454854342) (lf 113260301967438) (lf 8560081960708442816524)) (node (lf 56628540203047) (lf 13577312605488510992432) (lf 126452897726554) (lf 999913472794427412)) (node (lf 4228341807) (lf 17249018097) (lf 131951999451236) (lf 1153043562209460272)) (node (lf 122609439662223) (lf 3277145) (lf 9298239979323086733370) (lf 122609439662223)))) (node (node (node (lf 106501) (lf 52232775721031) (lf 3391851) (lf 138546787418198)) (node (lf 10604437638) (lf 909411) (lf 918836587625283642) (lf 8191029986742780477454)) (node (lf 26941189316623) (lf 8121147447) (lf 1144046255204073477) (lf 140747555176470)) (node (lf 175926021685280) (lf 3277077) (lf 9298239972726016966702) (lf 1153043563148984382))) (node (node (lf 79791760605869320014184452) (lf 191323345494092) (lf 3219847) (lf 9372081023002843512934)) (node (lf 102265185853578) (lf 8389501005) (lf 1035940073541779532) (lf 8560226076996030562318)) (node (lf 3288719377) (lf 68727329235005) (lf 139648580960310) (lf 1153018271965249562)) (node (lf 15638012103) (lf 3457327) (lf 138546787418166) (lf 1153049061915164752))) (node (node (lf 9887797105876965343236) (lf 14899871904) (lf 112159246352389) (lf 891789696731086860)) (node (lf 122606218043535) (lf 16175194343) (lf 1144027563506122757) (lf 140749299908628)) (node (lf 2031768) (lf 115457101795695841518534718) (lf 113260301680718) (lf 140748628918310)) (node (lf 14027432077) (lf 3342663) (lf 1080966172667199546) (lf 14027432077))) (node (node (lf 3288604689) (lf 1908841) (lf 126454441500774) (lf 855760901188861964)) (node (lf 15436406918) (lf 141303419347153) (lf 136348502523994) (lf 127550328864788)) (node (lf 8523341871) (lf 3547567) (lf 1135033560538775654) (lf 1044943972181000252)) (node (lf 1712209) (lf 3440987) (lf 1117004865827684428) (lf 1712209)))) (node (node (node (lf 319495) (lf 1549304248486510664) (lf 3482023) (lf 1144046255204073558)) (node (lf 2214797333) (lf 614443) (lf 102263641817146) (lf 7674638246268285353998)) (node (lf 91277957943850287122169894) (lf 7986798679) (lf 1144052852273938437) (lf 891795195497594902)) (node (lf 98530627489893313900199942) (lf 3326231) (lf 112155958018102) (lf 8560226107782356140102))) (node (node (lf 1646745) (lf 69825364451407) (lf 3441021) (lf 17180680252)) (node (lf 1261708) (lf 2072813) (lf 1117004866834595916) (lf 792716001010696212)) (node (lf 16174686383) (lf 14020088513050675216444) (lf 102265185321018) (lf 1153049058291286042)) (node (lf 5302231115) (lf 3473719) (lf 1144046255204073526) (lf 5302231115))) (node (node (lf 9961448974183116652550) (lf 843875) (lf 131950455947269) (lf 1044912086343385100)) (node (lf 158331889188880) (lf 17114718439) (lf 131950455947350) (lf 936853181466918932)) (node (lf 94905178124558541550600218) (lf 1153061708313116862) (lf 1144027565653999694) (lf 1044926379995103270)) (node (lf 52232238784583) (lf 3490125) (lf 1035930175722520634) (lf 52232238784583))) (node (node (lf 10805715085) (lf 66528037642341) (lf 138549069406332) (lf 936825694213242892)) (node (lf 1400875) (lf 8892402629997261095088) (lf 126450683117573) (lf 7674539171474529533974)) (node (lf 69823216672815) (lf 3227913) (lf 1135043456143425656) (lf 140751447654460)) (node (lf 12396576851988690042896) (lf 3342685) (lf 1080976068271964236) (lf 12396576851988690042896))))) (node (node (node (node (lf 286725) (lf 14027448465) (lf 3424613) (lf 1080977167783510094)) (node (lf 1812127763) (lf 1117024664621465800) (lf 95666572050478) (lf 675618010907705358)) (node (lf 1400971) (lf 13651140118578578866226) (lf 138547525812324) (lf 8191102048734865047574)) (node (lf 139650796044446) (lf 3326221) (lf 8486340039101441851438) (lf 140753058463804))) (node (node (lf 1630343) (lf 52233044189211) (lf 3539315) (lf 1144046255204073562)) (node (lf 1319065) (lf 1958059) (lf 1144016568994218042) (lf 7674737325460087685134)) (node (lf 131403519221903) (lf 1693419988264583256) (lf 1135002774213197870) (lf 8560226081394077073430)) (node (lf 5973286983) (lf 3211553) (lf 6711590966) (lf 8560289158177139441734))) (node (node (lf 1812062219) (lf 140202699514015) (lf 3383707) (lf 7305550241306580729868)) (node (lf 122606352326811) (lf 7584210991) (lf 113258758062158) (lf 1044919782924828692)) (node (lf 11289668611578869858322) (lf 2097405) (lf 1135009371282964538) (lf 1153025968949411872)) (node (lf 13893197963) (lf 3506491) (lf 8855355991966666555450) (lf 13893197963))) (node (node (lf 1187857) (lf 108203214782563847118798918) (lf 112160789856261) (lf 747674509863337996)) (node (lf 1319057) (lf 1974385) (lf 139647037456470) (lf 999907975236206612)) (node (lf 8389107771) (lf 17249067249) (lf 131951999451226) (lf 1153035865627951152)) (node (lf 122609573945543) (lf 3178841) (lf 9298194943326812946490) (lf 122609573945543)))) (node (node (node (lf 286739) (lf 16174948553) (lf 3424615) (lf 131948912263254)) (node (lf 10256777027746147745798) (lf 1007725) (lf 6711328773) (lf 999877188910219278)) (node (lf 129754184630412) (lf 8523817079) (lf 1135033558995271782) (lf 936831191234347030)) (node (lf 4228259873) (lf 3178773) (lf 1080959575597465646) (lf 140750239760446))) (node (node (lf 598033) (lf 12765696389844702937114) (lf 3424633) (lf 1144046255204073572)) (node (lf 10671579275) (lf 8389533805) (lf 112159246434380) (lf 8560181040999756775438)) (node (lf 8781505959233624260750) (lf 1007707) (lf 131951999451190) (lf 140747555438614)) (node (lf 7047159881) (lf 3326247) (lf 139646433181750) (lf 140751447720016))) (node (node (lf 11476885643) (lf 17248805025) (lf 3506559) (lf 747674506507747340)) (node (lf 122606218076311) (lf 8523735119) (lf 1117005966346223694) (lf 936845484885409812)) (node (lf 11437512784544503480342) (lf 14093884496544902529086) (lf 1080976071359070284) (lf 8560226086891635212320)) (node (lf 12249124504285802504266) (lf 3408193) (lf 8486430117691059191866) (lf 12249124504285802504266))) (node (node (lf 2214731789) (lf 130857454854310) (lf 10604306518) (lf 1153018271025725452)) (node (lf 88858040197222780681601030) (lf 13577312605488510795824) (lf 131948912263173) (lf 1044949469739221012)) (node (lf 8523341883) (lf 1157564759124410608) (lf 136350046027876) (lf 140750239547452)) (node (lf 131405532684431) (lf 3342681) (lf 9372026955618059157562) (lf 131405532684431)))) (node (node (node (lf 172037) (lf 52232775720983) (lf 3285391) (lf 139646433263702)) (node (lf 1677910037) (lf 909387) (lf 927843786880041018) (lf 1153003977508569102)) (node (lf 34637904994319) (lf 8523800679) (lf 1144046255808168048) (lf 855766398747000854)) (node (lf 1441185969645944864) (lf 3326229) (lf 9372080992216517935150) (lf 936857580050448454))) (node (node (lf 1187975) (lf 1826911) (lf 3375485) (lf 9298276037806919712880)) (node (lf 10805797005) (lf 16980517101) (lf 1080976068271767557) (lf 999877188910776334)) (node (lf 7583703087) (lf 68726792364093) (lf 918836589168787514) (lf 1153025968546758682)) (node (lf 1712329) (lf 3277107) (lf 139646433263670) (lf 17180622936))) (node (node (lf 1207006482650996740) (lf 17181687968) (lf 9060433925) (lf 936825693675880460)) (node (lf 8191075032088930599054) (lf 17114734831) (lf 9060434006) (lf 114354578489364)) (node (lf 1531963) (lf 140754603065566) (lf 1080977170870698062) (lf 1153025969352065062)) (node (lf 130306155323533) (lf 3375437) (lf 1035930175722438714) (lf 130306155323533))) (node (node (lf 5436088337) (lf 62129454243941) (lf 131951999639664) (lf 1153025967607234572)) (node (lf 3288670247) (lf 141303419347121) (lf 138546787336197) (lf 127550328897556)) (node (lf 34638576148527) (lf 3383707) (lf 1117024659587399792) (lf 140750776483900)) (node (lf 62127843434573) (lf 3473755) (lf 1135019264605601868) (lf 62127843434573)))) (node (node (node (lf 581639) (lf 1549287205854838808) (lf 3506545) (lf 131948912345178)) (node (lf 5972893717) (lf 109412288176133264657432618) (lf 102261292744709) (lf 1153018271159943182)) (node (lf 105015240155307) (lf 7986798647) (lf 1144052852877934716) (lf 8191246163922941165590)) (node (lf 113263121064070) (lf 3162395) (lf 112156897542198) (lf 999907975236354118))) (node (node (lf 109961364504710) (lf 69825364418639) (lf 3473789) (lf 999907975571947590)) (node (lf 1310860) (lf 1941709) (lf 1135019264605519877) (lf 936831191234035732)) (node (lf 16174686353) (lf 14020088513050138345532) (lf 102265185402938) (lf 8560036935707285307424)) (node (lf 6107537483) (lf 3522871) (lf 918836584336949306) (lf 6107537483))) (node (node (lf 9961593089371192508422) (lf 13134604257418583777378) (lf 136348502523909) (lf 6493929530858903093260)) (node (lf 10805829785) (lf 16040911055) (lf 136348502523990) (lf 104459779162132)) (node (lf 94905178124557991190806554) (lf 140203706269886) (lf 10603937878) (lf 1044926379995136038)) (node (lf 44535523106831) (lf 3457359) (lf 1080966172667314234) (lf 44535523106831))) (node (node (lf 11879587985) (lf 66528037642281) (lf 139648581034110) (lf 8560226075896518934540)) (node (lf 3959808043) (lf 9445818464107209818288) (lf 131948912345093) (lf 8559982887014198624278)) (node (lf 140200551866543) (lf 3260681) (lf 1144050655398183032) (lf 122052099637308)) (node (lf 12396716465226405969936) (lf 3318163) (lf 9150666036628746534988) (lf 12396716465226405969936))))) (node (node (node (node (lf 548869) (lf 14027432137) (lf 3457381) (lf 1135020364117262414)) (node (lf 1243006692703223812) (lf 136355549880520) (lf 1080959577141149742) (lf 792711602964168718)) (node (lf 12550791339) (lf 8389599349) (lf 139646433263621) (lf 792716003695263766)) (node (lf 1144019321196232862) (lf 3162383) (lf 918829987267182638) (lf 891817185998585918))) (node (node (lf 335877) (lf 12765696389844770185290) (lf 3252619) (lf 1144050653250650202)) (node (lf 1269787) (lf 1663147) (lf 927853678659469317) (lf 891790797451083790)) (node (lf 8781505959783715651750) (lf 17181909224) (lf 102265185058870) (lf 1153035863883120662)) (node (lf 7047028807) (lf 3277089) (lf 131948912230454) (lf 1153049061244076102))) (node (node (lf 9597722763) (lf 139652943691934) (lf 3408255) (lf 639588118806249484)) (node (lf 88521357582479) (lf 8523735143) (lf 113258758094926) (lf 936836688792256532)) (node (lf 30239992635415) (lf 2072812) (lf 1144016570537721914) (lf 7674737335355692335136)) (node (lf 113263389532298) (lf 3522875) (lf 9150503897146556252218) (lf 113263389532298))) (node (node (lf 1140973581) (lf 108203214782563847118798886) (lf 112160790339660) (lf 7674638245168773726220)) (node (lf 3422871587) (lf 62129454063665) (lf 6711623685) (lf 1044943972181000212)) (node (lf 1564735) (lf 141304224751857) (lf 138549069316186) (lf 140749300236336)) (node (lf 122609573945487) (lf 3211609) (lf 9371981919621785370682) (lf 122609573945487)))) (node (node (node (lf 1138823) (lf 16174948497) (lf 3457383) (lf 138546787336278)) (node (lf 86871620378758) (lf 893003) (lf 131950455947318) (lf 7305586271203111387150)) (node (lf 1433647) (lf 8121147495) (lf 1135039055815114757) (lf 82469278154774)) (node (lf 4094042145) (lf 3195157) (lf 1135002771931217966) (lf 999903577189875774))) (node (node (lf 598041) (lf 68725718605901) (lf 3449251) (lf 1144052852273938532)) (node (lf 12550660251) (lf 8389501029) (lf 112159246467148) (lf 936826793724870670)) (node (lf 1450033) (lf 1007675) (lf 136350046027830) (lf 8560289131788860375062)) (node (lf 1646791) (lf 3260715) (lf 131948912345142) (lf 999913472794525776))) (node (node (lf 13624369291) (lf 17248690337) (lf 3539327) (lf 792710503452540940)) (node (lf 122606218076303) (lf 8523735087) (lf 1135020364117164037) (lf 96762929217556)) (node (lf 93696104730988573316399126) (lf 14093884496544902398014) (lf 113260301566030) (lf 1044923081460219936)) (node (lf 12249124504285601153036) (lf 3522881) (lf 8855364999165921312826) (lf 12249124504285601153036))) (node (node (lf 3288473613) (lf 1071984270166769830) (lf 10604306522) (lf 140746884087820)) (node (lf 88859811084653856798556166) (lf 141303419363537) (lf 131948912263175) (lf 140751447654420)) (node (lf 4228309039) (lf 3416479) (lf 139648580960356) (lf 108857557303356)) (node (lf 8191291231262545068174) (lf 3359067) (lf 112156897624140) (lf 8191291231262545068174)))) (node (node (node (lf 122887) (lf 48934106488855) (lf 3441009) (lf 1135033558256894038)) (node (lf 2214797335) (lf 909355) (lf 102263641784378) (lf 7674593210272011567118)) (node (lf 25841409253391) (lf 8523800663) (lf 1135043453861691397) (lf 1153025968278323222)) (node (lf 1671368) (lf 3162391) (lf 918836583665713206) (lf 936857580318883910))) (node (node (lf 1253511) (lf 52232909938767) (lf 3391869) (lf 9372063014101892137072)) (node (lf 1310874) (lf 16175177933) (lf 1080976068271767559) (lf 999877188910809102)) (node (lf 7583703081) (lf 14020088513050675347548) (lf 927843788423544890) (lf 8560226083593100328986)) (node (lf 1908937) (lf 3408183) (lf 1117024657037197366) (lf 140753058463832))) (node (node (lf 1155211) (lf 17181573280) (lf 9060515845) (lf 76971719688204)) (node (lf 8191210140627843072142) (lf 16175194319) (lf 6711590917) (lf 127550328635412)) (node (lf 94905178124558541550665770) (lf 140754603065534) (lf 1117005967889727566) (lf 8191246172719034187814)) (node (lf 1062963875027697804) (lf 3440973) (lf 1080966172667232314) (lf 1062963875027697804))) (node (node (lf 5436219409) (lf 66527500755045) (lf 136350046150776) (lf 7674737324360576057356)) (node (lf 7046766631) (lf 9445818464107210014928) (lf 138547525812314) (lf 1044957166320730132)) (node (lf 69823216705591) (lf 3178761) (lf 1135039058096914544) (lf 114355115524156)) (node (lf 62127843418185) (lf 3490139) (lf 1144026463994560588) (lf 62127843418185)))) (node (node (node (lf 1171591) (lf 1549304248486510616) (lf 3359091) (lf 138546787418202)) (node (lf 5972959257) (lf 1958125) (lf 1080966172666970117) (lf 140747018305550)) (node (lf 97318524510351) (lf 7986667575) (lf 95668115259438) (lf 8560181045397803286550)) (node (lf 126457260597382) (lf 3277083) (lf 1080976068271767606) (lf 1044943972181147718))) (node (node (lf 1138699) (lf 17114587343) (lf 3506557) (lf 639588114242846732)) (node (lf 88521357615255) (lf 1957999) (lf 1135019265344110668) (lf 999881586956746772)) (node (lf 131953275027600) (lf 114852565098911132447113276) (lf 1035930179480633402) (lf 1153018272367902752)) (node (lf 6107553867) (lf 3359035) (lf 918836584605384762) (lf 6107553867))) (node (node (lf 113811198828687) (lf 1603340847951945826) (lf 138547525812229) (lf 7674521151578461880332)) (node (lf 10805829777) (lf 16040911023) (lf 138546787303429) (lf 140750239547412)) (node (lf 12752216218) (lf 17249067261) (lf 131951999451222) (lf 140749300006960)) (node (lf 52232238784527) (lf 3244369) (lf 1144016568390025274) (lf 52232238784527))) (node (node (lf 14027071633) (lf 136905372803303) (lf 95666571755566) (lf 1153035863212032012)) (node (lf 10994520702000933650442) (lf 974965) (lf 131950455947364) (lf 7674566193072293806102)) (node (lf 140200551866527) (lf 3195149) (lf 1144052854421438588) (lf 17180590140)) (node (lf 14027448525) (lf 3514795) (lf 9372026965513663807564) (lf 14027448525))))))
set_option maxRecDepth 524288 in
private def p12177 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2a031c04700c50f9604683e50439025e04b808c90bf079c03043a9827a0bf21bbc3a906ed0be609d82f88d2b0b0c18687e287d7006442e869487cf0fac10e438987120f9a42ec0a3012120960b883ff104a1122425c3190fc510a64258428889b08b41b8844d0fc9216e3e4834a85ef0adc10482f68807096c2014817862e205a42cc3c7089e1f8a20bc3ed082d215e0db819690ab06643f2823d08960f740f1485386be0d02428c3fd0855213e3dd87e2909b0434082801090971eec1a543b184c603ba1d6c3b1075907c615082a703ad07be0f781f086b70b8c0c0835a90930a7c15181d6908f02741cc484585760d1a1c5c0950102021c02e83910715210e0408086865702041954841807e0142005c0870016014241fc833010d0e66041808683cb07940ce432b86560e641c4c38f010d0dfe1bf838880c3011c03c8060907b1f8c3e2c7c502ad20ee0e0880090730a243f143af875e10a241bc80f04b920d618181569043011402e419f835e067a0b1c31507ee10c41f6844882bf058c410815e90670e0c1c9483185660cf2417c165080920b614d815c90570964211482985220cfa413c101021907160e282a887770eec0a4482587da0c92411c0a502a520860838188903f0dc4226834e903b0abc185833682130424008435585b60d52400c2bd00b2075a3f0c7bb044e0a541a547c98fc20ce23dfc2df04d5183e19c880702b11116072825688731fa41134431861209dc19141038206058a217c04b00c110b61718354884f0acc19b4425860e107e159822f08361f7419b441b845e10660de8226882b0b8411f8354882306fc1134409842e1cc20f7c2a303dd0a3614687c8880b0ca43df440386362002133c25b04cd0cae00c860e84cb096c1324229865608a21ffc32b0821056e197815a80a3004c02840538026014a02ac01300a9023600c808c80b7005c02d405d802e0172077c01b01dd03b600d80ec811700540454089802a0222043c015010d066e00e819a869f0cac1a743fd8872100a1d7c445075d0f86222840881ff105407f4383882a0e0a1e8c41507c10eae21383aa8723109c1c843bd87a20ef21edc3ff07b50fee20d841887db10bc21643e3885e10121e4c3c907f50f4e1e483ec876b0f241f143b187920f4a1bcc3fd06f10ea621883a8860b109418243af883e0c120a2c3b5028903fe1d780fe86f30ec407f403386f200ca1bbc37700650fc6223843907e208b23f6c32b0fd9055e197815682bb0cbc0ae4159865e056219bc329066d0cfe194833e867b0ca419e435386560d4a116c32d0459089e196822684570cb4115425d84b2097212fc25904bd098612c82608fe30af43f84809820220223f2c2cd0fc903c601180f0833f00940cf419d804a0672031c01f00c502460108090812700840494061803e0182047c021011d099e16382668253007c01181288eab156411e856082271a8c08987548597096c165831d01d6099a1a6c3290699206e18582af06730ca419c481981fa200a19dc3290675204e13f88128fb70b5c10182fc845308e4114434d86721f6c1a643dd88360f7240bc2390695205616a835690270b4c136481185ae080c17b44078836101a132c2c704c90dee213837b0065203e202842f08750f961f2839788620e5a1fac40f07e9202e052880a884310e4210830486fb0df4019443387ce0e3e219838e901b00cc028837f06f1183e040808c8c0f083c01e43b9885e0ee2211c42f08460c121f4c42707d10e1e21883868c07181c301860e8c0f08e411e860686ff10cc1bf480b80fa00f23ecc37f08660e621bec37d010e10541c943eb80661f641f543df87d2109c1ef46038476180a404c13b02570b6409547bd815e1ef21bac2e306e91f7e16d835688870cbc0bb8410878f0f441e343bb8776103e20d840e877f0cbc0bb87de869b110c1df832b069a0c0c0ab48078f8e10d2402c12f024d200e19781690fbd09a612d82689003066413247ff836e00f21cec43107391ff63ec80328ff70adc17b47f985aa0d523fbc2d9024d10de1948317069d0dbe1b784368feb041c15447f38412094a3f7c2bd0fdd1fc608187ef80b204321f7c44507dd0d4619583508fdb0b341a847eb886e10e41e6441186320d3a0e2c1c500210fde1958315058e0d321bac17d06ad0a761ba841105390dc61b883f6879f0acc117823b06561fac19b843506ea0fbc1e747eb847606fc166832b05fe0d2c3e082268fd310e41f841c3838600423e0c7c107e11f9e0278010881b103422447e5862e08f41a543d988360f623f1c32b06991f863ed8442881b10bc206411b81fa046a209c413053909a60cc82688fbf05040ab434b86560d2a3eec3ef0fb7111421a43b388360eca3ecc41506f90e961c7843307491f5e3eb874f03561d2a3ebc1ad03521d323eac10305511f4608087d08e7b03d407c873c8fa7008c01e47d185be04a2079c02301e5081e103803c8f9f03843e6c24304a91f2e21a8375077e107c0ab829906091f261458291060a055c211842f07851f1e22283be8f830dbc22343cf865606fc113437386e60f3a1e0c32b0f820dd421a87bf07820dbc223834f06a20bfc14483388f7f056418087be8f8b111c3e1c43907811f0619583bf08860564181834e8f7f056c14883388f7b040c0b044138872104a3ddc4450885) (ReplayFast.packedGroup 6 0x17842f1856104f61614171835c84f70ebc2f383630bc60d9413d85e08ac306042c2827b84f61662221c3af0f9a179a1dec237083d0ebe2ea83af077a17321d7c5d104720ebc2e181bf0fca104622387e907e708b4053888a877b0ebc41d85c2875f17542ed830b0ba20df611c841e84f709ec2ed405b8082016a198c09d01060df2187c23708210c160d4887a85fb053c00183e685270adc149410d8572040409d86130219086e182821a85f70204438421b80be086c18488450c5d086e17d816905fa017c0a08313108a165431782770c660b4c10d42fd860a0bf2148c16505210c16183805f060a0a3430a4305860e05940a0832f0626096418242fd85fa017c187830900f218ba187c2fd05b2017c03c862f043709640b4805f02820cbc1898421043610ac0748867061e09cc136863285fb0c8417d833106da0594183805f02820cbc189863b075e18b415682fd06710ebe0b2830702820cbc189830590360bf6211843a85f7017c0a0832f0626211431c862f04b20c241d7888685f30c1c3e5842b05231f0c1b7880305220ce215fc31710710a4e10482fc82530ae4080813b0252181c17e405f908a017a12ec1ad07cd017e2b382f9088608d40bb86950526017c184861f0fa2158410183f280bf159c0bb831305f21f8c15f88290d2a0a4c41d805f0bf2163c311813b0572080c17d861f04e6219c428825c8527159c17c86030885017e0bb831305f21f8c149829702820cbc02f428b827621f202fc05f02ba108c1e1405f82ee0c4c17c87e3052620a42218141065e0894182828b077a017c2b042f9908a0be42b3c165112d0be617c8447089205dc0a0856704720f9405380b70176038423d861380ae00422b3c5670612184a2b3c31302820cbc415861287cb1f0c3f4882c85f313dc2b380e1016e02b400842d785720b6417c41c585ae07120a7c09907c9006e00d8019029d20b6416822c8fa3110c11c86188ac3110c11c85608c2f029c06a458b909e08ec448425d86120ac412e434385760d0a02fc17702821a5422183f704720c4c2c586190c2e017c09d889f0fa1049e08082d90276049a14ac3c7089e0f141b8823906a60a54116489786260c1c19b484f859a08ec1a94839859a08f41a94337828205dc44b426f85a609ba145c83905160a4c4278336913f03a40a44895855a0cda414c17b1129055e3e1836f1052055a41cc3290842108c223843b10711f063e08816907b05e416780fd107920e641c8336913b05e444a489b816e02f402480b2878305b41e0489982e6225244bc87f10a9207e11c881f0451225616787e291270b0c15687c8909f213c21a48918f8210423fac2e30fe9070e0e187d483db060412281ec85d704d417542c5826a0b12424c3ed0f950b1616282ec8f7b05fc3de480585c606041ae47cb86260c921bbc2d903110a360b2832902d2050418f828d0f960ce20a6c023004a09c20a1c7bd0a5903be0a5814d0286006c1bb80ee874b0e9406d415b82d603f40ad41f180b207c43f743f381c2094a14dc22b0536056a143c26d050e09c211fc0e9100a0642103c059047e081a14cc32f07e60fe421183c70532057205cc057017108fe071888e840f081c42441d7847e07b20e0c1c103ad223e02c80bc911b15cc29880eb0a490bae16282ea81af008400f80d68ad308dc30d4161815e0582201c171080510e640b82390872111a143c1b3050d105e15c82fc84f70c2c13d8417110d09ee13d85689117016407080b88c1f0c643dd87c70fc60a5c4014303903610d43e387bb06160abc307815b06060a5c3f14889855e0c2c12e488784f6219a442c30d060e0f341e5836f0f7620e419c4569858a15a2441c2b9041201640e181d690cf0c4c191420b815e040a103c20b040d216e0b280fd1036201c401427781d60eec13b82ca90ab059419c84350f8e05b418c8803052e1f220cec1b3033920ee0ff883a8f931f243f14607841a181a425c2810079088604e8220904b0c34412479d8136219a1dfc319077d15a6156856888630c343ce442f859a2152201c2c31095067e0d7819e876303dc1d8430f861e10c21f5c363064d033e067842e86d30b2420141e583620792133c31504cd099618a826480f30da442d4017802e0faa031c07900c521660d7819c877f05dc42c83be904f04ec41340dd81be037401e48818f820d4a43fc289052220f210fc307064505d62dc85eb02ea164a10dc421076e0522017c21b005e087a1bdc01901320dea43ec2b905f50136027804d055120860ec882090f70acc0de822f039921e6171818106ad15a609a82ea8ac7158c2ad82370ad1216e15a8340853b096c160829c8f5310f420382608f3b0c1c42d46b58d6a1ea40ee879c90bf0b4c1354843812a210a1c4c1cb00a70104033805281a7034c42f41eb83d6032c03042218712088243ac217043902fe04d8874811f02fc047405d8082019c02e487786c2205243ac08110cd11f623e803c85bb003c01e419f833e067416e826c90e7046402d4871802a0df2437c015013a06a41be43a985720ea2436c07b007907b6170835c83d30c1c19c412583d207b4154411f823e049415440cd819a023a435c09d010e10cc10e442f83d610ba434c0950655219e06d83a5010d21960d7886383d606721fec3fd08152186021805080170dec0198381071e)) (q (ReplayFast.packedGroup 6 0xe940454009813a06b4045800b072600242fc422185ce04bc33f85e901d908160378204841f093437b420590c2020c1c083910111080636482fb0e0102ae02280aa83eb052c04c8324839f0d9c028407f814a01fc1ae400b802a002a0cdc217010208820a8c1510caa01bc366415180e201dc3274143840a080401e40ed8e661ce4173873a81bb0a8414f85e481530c640a4405d8c2a158a014c36b0c42083c0a84027860e0a1a003c171063205940a0860f10fe10d42ba400580ae02ea001c05d00820dfa000c0dd04be09a415a8001000a09cc0018281004e0c5401484430896001c2038889096100a61b58001000e114c2538203041e095c071803c804f000400384c10ace1192003c36b041e161407180e108a200f2001c00309fa116c13f81650162127a002c2b50006001427e82af0616098420087bb07d6144c18a82c707ee16540b381710286127a002c2b506d6001410482f705462002002c00109620abc13084010f760fac26084ab058e205a001c2b500020ab4001840104c2115c258800502ca02c424e40058026005402c865080070ad4172800307d606dc141400387c21eec1608001000a000c40b8507066e20ec269400389c61eec201800304ea1232002c4c1096209d4001c7bb0582100c1f087bb000e00140148027062a110c40b889904ce09940cd83ad01d9000619482b3037a073c1ea82ab05820a7415981cf07aa1eec11783d9087a15d444a82ff037a0fbc1158227000208d41ed841d056207d42714001800a000c0008899015203fc1cf41f586c60c041f5842d04e60bac17481f509050ac60de822f0566073c1ea83ef07b210f4115857507ae0f8c13083db083a001400180010c3e02a41d0837905d609cc1f5850685570acc0e783d707c609841ea83ef045e135c187841b046a08e428383010bb61322134c26901b9083e107844484d3115427382af04c20f8c21d881b02ca02c424c425f81ba117412f81650162128a12fc27f0a010376422851709be0374180851b056a097c28784f5058e205c22584070a060aac1b0425f89ea0c0428d82c7062a0dac15c88110fb6140c139813b091205cc26f823906a6112c158849082f705c41fb40dd856a133c06e825f09be124428182750a1e0dac1f5851b02f60b5c244425f81ba133c15a86210a1e140c155826904bd037606e84788563101c207825f05960aac15884890a1e12f416c813b06d60a4a06ec50304e6133c15a80dd04d310041f0836909bd0376139845f04be0aac158850f097a0dac140820901ba095a0bdc17b04d1073e00981bd045e073a1b0c27504bd0ad615a88450a150ad622c82b5016209ea15ac16509f609fe157881b101e0986185826080970264025418984fe01ec06182b50b32062215ac0c306ee09fc03f8361075109fe13f82b506c20c9a15ac0c3031202d42cc427f84fe05460a8884a84ff030c15a827f04e602d41b5859903121054239847b08e211ac1fe846c84d303ac134437785aa0dda027c04f038d09a6134840d057d0f7e04c821703ba0f7a2fec01d0bf9057618b815c84530c5c11445e38626052a1a3c2af068d0c760b885e284ef0c7413b460f82e2183a2fec0750bf902c608180b1002118d604f83248c671c740ee87228c5f18bc33d81a50ced18be0d181a90cf1157611e855c87fb22241fe8368878b0f141e38371088208ac147833c86030d8c20a42d381d609a20bcc16502f20c02135c2d304d50c0607e83008c5309fc31042fb80320bea310c36b064d187e0de822f08710a9e0b8819080b70104033837f00b504b6011801f054e0a8c096461588d608ec2374607835e065a301c215029d17f60d187fc87cf069c3fe43df835207ec1ef821c8097085c1f34047808e012c05d414f810a053a2fcc38300a10bee04a82fa81430284047437f86fe0142046c085011917a6021806f00a1179e0e580548b0305c42c045e5803e008c09645e382d2151a01dc03b02a5178618583bc8b6f0abc18587a9103910ce219822283fb06a40fe457582ca0cf21fac7af0d6e07743d043e585b60532135c27f04d50eee2658010831b063c0c6876c867705040b4831f01d60eec134431b87ea09a214ac0a3019905662ba820b0bd20cec2db81690c6e056415d863482b3082c2f48165041617a42db814101c20c6c14a84350f8e05641a6c0a7016d0c06167830086770d24422836d0c6a082c2f481650f020c6e0708621045e223c2fe4297845e109a14ac33b061618a20aec239052a0f940ae8447052e0d4a134c31b04d10d1e185885486030d341a383010f890d1e3f182ff06990cfe158830b045e0cfa164c2a1068d09a616482688bb70d943fc45d586ca20522e8c2d50ff50be60b282f88b9b090c40245c3886a206a2ccc2b9104d00ce09c80328b2b05940b687c88b1f0fbc3f043ff82e20ffa1a8c16d06a20d3c14b883485330a6411645858412095a2b3c36504861fe22b0c23b0fd90c0e0b68302866f09d41b441e986320cda0adc16502b6201c0f441c3857a070a143c1650675081e07882868387081c0e1453f910a064a221c2cd04760d2a114c239110208a21a0c1bf06810d660bf824306b10ebe02680b286cf20cc421435d837200f213dc53f108a09ea15dc2bb10a50d061668438856b0ad41b3834084f7179407083af0bce090c221836506c6) (ReplayFast.packedGroup 6 0x1f520c5c305034904de09b818b031906ae02a85508123024431341a785b20a2a0d2c5e3029e1f2a066c239019904f60b2813c8007019c00141a382ca0f020cdc31303e9063e11e8239098d046608c8313063215f208cc52f061a14ca082c00f020a0712038c0710ec21d4408c869c80a30064028403f807e076c0ef86a882e705b40b9418d8efa085c388418b842608643874187830e08ec11c8600830f181411e860c82df05bc0c8417382e616020a8c307051904f60b683c5080a1f7414d413981d60c6a09bc7710ede0854385405f8be6017c2cd41298efe1c4c10a8782824706fc1f84121863e0504211411d85b204ec20b411582ca1502021c043008a1922044c089030d044e0c6875f03161d82088c3d103f9042e3da872d042e1e8a07bc1bf089903b629681770a810396184830d08520c8a04dc09b0af5033616187c1045902ce0df83f1109d022e177808a8137151402f8530812316b410d85d881170bcc154403d827a00f2044c11d02460aa2038c1130222045434c405d80e2179a018c2af0061015611d855c80a70594181405181320bf2025c2d90251012638e872f04c61c1201fc03f0f2d011e03580770d3900fe0f086b0805f07841c5402b863a149c0b68532803b0b74059400d879208ca004c0cd0e65000600e814d04c2053400e8009027202ec05080a501ca067c0068001012201240f8813701da065c1c98039070621040084001801a053400e800104bd003600f8047002100060a682e5003a04e4052824d01ca067c09f87bf021e042c07080bb014221140298039034202c400883af007e048409182e306da0c84000800d0056012c028838107d2016c345868d0d0a0854017404b80e2026a015c6570c961954326865b0ca618fc03580f700950036015805500ba073c028838107220eac006827480bb07e403386910d4a066c3574055831e068c045838d072a0e1c1e982230ce20544439866480a7067c0f7810f032e0b7401e87d303922004059812d02fa0db4190802b00ba1bac37286f10d1a196435f807107bd00ae015805300aa0e041c883ab04ea210c006c08b01120274006871b07621c0a029c62f031e022c1ca83d30346088c029867a83471904323819b0c89063e04e80950cc1014e0458393072a0f441e981fb0446077c35a402b805a00ac0458393072a0e0c1e9822302a2014c03886ae82a319ec0358646829b02f409cc059032e00e430940918c9e19ac3338669012203b40d5809d04fa10ca09bc06700e21a6a076c8430116027438340918c9e190c33586670cba01ac048409b80ce1a22048c1ab05f5012636886cd0c9e072c36786cd02a21aec34383df0d9500761728091017a06dc1418049101601f400e813e8123016442b408f81c6039401e400985ca04bc0048049836e215c14180590fde0af4152814d109900ce01b81528063206c1858836803b0b7c0a64015850a0f9401e4009825e074c004801d01da005401882e70dde020c044839307060882018c683040a1be200ac03305ce00740e986ef00621c9c00c801501f2002409780ed0f5a06b409c83308067074c00e86f9001204bc076808301120e541e9804900f602940cf80310f661edc3d38731013a06a443a4031811e012200ec0910092023c03d803101f20b9c00480a503a6067c00e8033002a0254421839301361e5409c82268137210c1ca83d3012a06b4126821d042e08543cc403380f602940cf86c30dd2099412686030dd5007602480a500f6067c07c82e70012074c35e86fb0e421c6400a809d035a211c00e838f006500c60188091801202ea018c049001202440c7808f00f601dc052819f026e068c01880f5034a026c3ad41a5810209344358217042a1e920d1c08100320bec43781a30f3d04de0cf80770dfa1ca4041871f003a04da0cfc025035e00f20c7c08f0d821bcc36281a90c06083a048c00903a61cdc376808301120e4c1c180910bd219f2048c13903a60124047872500f6029437687ab01220bec07a87590137015c1404091834206943e9819f0f35023e05280908013063c04d82e70092029404780b503a604e407c800910860bec1c981ad034e0e0c33d879500a2009401f801080131c84004865e831f026c07c82e70092029404781d3025e02d432a80130d7a054437481ad06f60e04028803f0502067c0c7409b83a60124100807703b2029404780b504ea0e4c1c1809b003202040fb8681026f04dc43741f780ee073c02a803f039607dc14082fb01ea1d7204dc077013508060ec80b5014a19f4047806f0e4a073c01f80410d66007c00841d9816a029409781510cb61bd437681cb00aa0e041c283e9076a023c36086f3013206a410e81fb042e076442c86e68137198c2f3872a8093074c129809b05ce02dc02480bc831f09940a886550dd21af413486e08093012414a8281033e09fc10080f900e6063c3bb82670e1909fe363818f0da9080637f87470fae1d2c040821710d5026e05e81d304fe094c05b80490502067c14a8201050e005413a809b072604dc0c787790bfa1dca143c18f0dad0a06011801084ff01cc03b874c84eb022c421809d0e5109a6009804b8032012a133c1ad05f509960d681a70dc5080639e874f0e92069410041d383a60986127825f814a0c9c0a941d3817a06d40e98196844f00741f3400b8136))) (q (q (ReplayFast.packedGroup 6 0x2bc00f80a700660d2400a800f00aa11ec01084c7045e12a410480010775008601987e50896111c1fd87e9004208b4237402180660b3400a81f3051e06fc0dd84af041213c416282ed090a04bc08387ee803b00840198317014e005401b80350072007407080d702ce010410181ff008a08e41a784470fd208b40de84bf0346124a022c00109e101060c780408043029c0198235004209040578045005e0106023816d034613dc02084d0808f126c07b8494808b005412483428083048c15f40218042007a01fc13309a100be24b81a309c1008600a824900660d24237834508f608bc23381ff048d007e053801f08de02bc022849a803f005400f82490042005400f8249048203440578033008e00cc0b68790803f005401f80d90096007c061824f00430214236401f804a007c01080a30dba1e3c38a87870d420104033802e809700cc02580af02e205b42454047892a0d0424b403f806600fc023804b82e21182023c03f08de00fc053846d0066005418b82290b160b0c235820308e900fe0538033002a035c0578167007e126c24b83170452162c16184950406128201fc0a701ae059c01f80458066211427b805309d100fe0198045108a00fa022c317103d00fe09e84e08067005401b8035003e008401c8033008e092412780450986012c23e80d701aa13e40b380a7015e06f411584a507f20dc41e3843f105e00fa022c047002a0824022404b808e130c27c822f007d011e019803706c6054a019c0330096011c01a80cd027e005401b80390fe208441808152819b05f40664047808e0d0c02580010a21011e025804710f2000423a404787ca008c0238509091e121c25080eb02ca1d4a023c04708fe12040b481650eda1f3c0c1404b8f9e0b5400a82090406003c02581c70319012e1a1804b08f611dc230846d02a2118a025c03710ee012c0c14033802a011410484c300661394042822f09f1034e2758199098d02160128021021500ce1a1851c802b00540198001010a11d2066c12d01ba1fd2019c033030200e40cb408581c2095a01fc8450a39005600a824d007d012628e8505059a0392022c0010a2900fe01c888f032d005601f83e506ca00540008508802b007c01281ef007e011401b803506ca00e41b180150092034c12980e108ea09e423b4049806e00d401f836500720d8c00a801f004a07bc0228049010a07840ef80cd01ce009410a8794810b00dc01a803f06ca00e41b18015003e00940f78045009202140ed80ff042a1a9a07fc01f004a07bc01f8045006e00d41b2803906c6005404281db0d5a039e26d827909b902160128023003e033434b82630d4901260128023003e0084024808503c2076c3484085804a007c010871903be1a3a022c3650002132a01fc03f04a60384236403f908a04ac09a810f037e0cb40128023003e008411b819b007e04ec16687e5062e111c3f4822d010a1ad410b86ab0c7a1d5c022813706660cd40b284210826051c0738145022e03fa09dc253006e00d401c80e108f904d6087851d047606fc00f802109c21f94223847b0fd2038430b822c8257211409584f682670664286412b821e13e426a823d08de007c01080e101aa029c05781a30935043e00f802503de094c070846a81a7009400f87a50d7207743d840cd804a007c3cd81e10d65011e1728035021e04d4023403f807e0fd2055c189004f07b40138001060205643de85eb0b7205040ba859305c202ac1038630815709dc31540278f7a000401382450bae20ec2e282b3045e06f418080e102b20c1c213843d07b2094c0f981cc804f000405580270602056407080cd055e16ba066c34d02b5009e01384ef09da0332013c16510320f1c22080d3004e0c040ac40d3845e20ec25a84b7019b0c040998158815700042c1816902ca163441d8589045e1644185833f087a10d41ec83ef0f8e0a6c0a08165045e05a40ab842b076e0c040ac82f902a2062a030c10102761664030812a81471d0c05a8672814305a42a04087837a0332023c13f001100b61cd839707a600b2004c7670da6011c38480a3010e1cfc12a80d30f3a020c004408781561dac3b480470e1202843998847010608941c6839d0126031c04340ab808e1c240648092810f02ac34e4047835e1b4c0e28733012a02140d58765010e0e341c3876704a206a443582170ec6219442c869d008e20820e2c6d3010202540d580b50cda1d943b4808707260e0c02e41c1907e0e220d5c24b0ed61d9c10a81ab0da506be12a82570ece07943b186d3042e06aa069c07500da01a43b2866d01a61a72082c2b90209066e319869283130d7c3e7418180b20dac2c281810baa062405d418186d6082412882b703821614070824682ff0b8c1ab402d8746087401680da82670544099416f8c6a064a0b0c7c70f76059411d835080bf152c25681610bee082c2de805f000200a42f8416b8fd6206a099c16501fa200c3e383cb07860fb41dc814102d605bc18382f910ce066c099813104b905860b085f306c61f3a0b0c16103021ef42de416182c206bc2de416182fe0b240b041af908a06062fa81c50b0e0b8c0c0859b02d206ba0e2c5f50b36216c2f741af82ca0c1c189814105220edc1e68101047e05220d2c1a50af106ae04c832a834b157c11c856480ab158c0d5856300aa08e42a7418d8572) (ReplayFast.packedGroup 6 0x9c0008554804f022c0138549005e006c01282d5009216140b3812f01b2154c002816b032900be0138549041200a42ab855b061a00bc44c8521034e022c0028273011600c42a9402f805e111c1b7808b1036154a017c0050115009e2a7808b056600a42ab830708d2009c00d855b000a0ce421d843508820ee41f687bb06e614a41888899000a0c1c0bd817110ce1f2c1ff82a7003e05bc0d680f9042a01cc0774027811600a42ab83070aa2107c11a87f900a9007e29f80058066059400280010bae00a4025803b00790016013800102ca00142ee85d306160c5c11c837d00c6016441d888f0176173c07080a701da02ca002c2b9004e00fc0b28011005e041402b801f017a018c002804f0b320134070822f011205cc3c8404b81c6053201ec2b9007a007c0084027800200fc0b285ed0096009c117802f00c5012e01f81650b6e177a01fc01b0f9e05940258063007e02b2025c0470096000408a404b81c2223a023c01b0412011c02540ad83060092051c16501fa05e416782af077e0072012c01b02fe0092050c0a10f6e1cc40a7873a81431e9c20487b6804b006c3e785d5004a00042b24025804a000400d87df03ae01f429185710aaa157c2a0825b01fa028420582d30a5902860df82d1065a104c157856a805b1594117854c804b006c1ba8415004a0b6c078802c804b000400d83590ae2006c20a83590aaa15942af823706ea148c05080250a9a106c09c852c8143006c1ac809b800201f2031c5970002017c04d85c70b8202842e5806302e2058c13d85c5061616fc11c83ff08920fb443382730c0e217a050c0910a69026e01485c48123006c3e74027806602440148026812f01a40a08074812b21143aa408f908a026a045c8450ab1021e4228524810b21142984081908a151203fc8450ae501f6422857680f3211430c4075908a16e2037c8450c1101b6422859280d7211431c4069908a17aa033c8450c450196422863080c721142e4405d80de2032002c00500210146422888c809b0bc417a804c808321142bf40278002189200dc36306be0d94019804100020564013852d014215dc1898141060e05940a882f905220edc1e6842b003605240b781910326219c07a807309b20972013c15900ba01442d385ab00ba0594013843510360072013c0270b46056418383bd0b3e08dc0df83ef07e50176070802702b216e43048623028205a418981bf016e18ac30c80a7061208dc14c405182ca0c1c0a081690626054417c8291076e0f34215814b03260644433807301f206b4028404180660d941af8041004e00042f585cf01c2175c2ee85d3111e17842e240418066010201cc0ad0171003602e81cb001a0e1200ec5a5000216bc03c85b30a56007412185b50482168416685a9000216bc30f802f0b3900762d4852b000216bc00e85670b69007600085af003a08e429580e1000216bc01c85b1084a1fcc2ce403986d6095200ec0790b65005612b801d0072082c00a806304a900e61068038803b082c00a815f05de0bcc02682090406071c00e808a80c7080c123401582060b5400a818c80a70c5c2c78435067a0a24147843880970d942e8404986ca0a4a023c585036e00e2016c271033a09b2010c32f0241003e42e87130db20254040877f001e00843a08047025200b404b4021801e01943bf885d0e26008409482170eea012434f80cf03d602ea024c85d004204a4024800f801e008642e871310d21b62007c77f10ba1c4c36c8081003204a410b8775001e21bc0f2877a801f2174389877f042e1dd4094804b0e820294007878501f21d7c03e819e801f029442e87130db2020404a800f03661dec43180210d3e19bc0e087808097217438980bf0db1011e03a80690ef61a7c0f3807300da01a43af866f0d3e011c03181d103aa047a024c06b04961dea023c1b5032d011640d85fa807f011401f830110f214e429b853b0a7a178415d8544807f211401f88790a7100fe022803f10f2024c0238307009208bc21282970e5a149c21d82151091012643c853a808f21e42a140458b9a01061b280010a8100fe2e68544803f015c00f400f801e01fa01ec00f007900e6007808e806f003c0a14029801e00a201ac00f0ffd00ce00780b0805f003c4414025801e070a011c00f02190086007886c803f003c426401d801e042200ac00f0fcd0046008800f806600540078203003e063c00f801d002a003c1048203004212a40118249010a08bc2634023898e08bc21287b906d61332010c033003e1f9422483ed062e007400a800f041207cc0128023005e12bc0df842f096609ac1378021097500be01987e508920fb422583dd059a0c5c00a820303e6009401181bb079e078c069826b04de13cc010c273043d007e00e8015001e08241018033098a017c1e784d4803b00540078203108a00cc268801f003a0c5c270401f847a138200ec015001e082442284bf040613440dd8033059a0d240f9802500460d2c22583dd03c6007428c84e1007e09bc1398048803b0094135803f09c1003e000800f108a1444019848f068e13fa007c00f02060004250400f908a007c007801d014e00cc26a84c5047600bc057846c803b00540ff84e109aa08bc02f400f803e029c0198015003a02bc007820303fe008427b8511010e12fa010c46f045e000425c400f803a)) (q (ReplayFast.packedGroup 5 0x224c05180070a3d00360018005103610d400b800d0af9005e00180050c1e003429740158006001400e81e90add004e001830b060e15b4006c0010051000e01980010076021418c808102820054001883d010e05c40068185005a01fc16383f7077e03ec01a4003810a003400a8185007605c4009812f002e000a009c013001a00540c2801b0202007c00c802f01e60494010401b801a0204042803b02e20c6404382cf113a112c1d9811b01d2006c02840078046001a01ac03d000d00be0308006805b18a400340298052001a010c26b000d007e09380068037204c00340199012001a00bc36b000d004e15c8006801f080c003400d811e00ea004c171003d001e00b820b0012005c00d80e1001e004c00385ed0b9e174c1208239000a094c02981ff045e018a003c0170036038400682410012094c0ff81f30026001400380190bfe10f41ec887a800f005c070800d0482002412981ff0026008402f822f000e169a010c16d00120014009823900a610dc117844706de0082006c01701c2006c00780130012182c006834d0345006e0488017801e009c01f80130012001400b854d005a20c421a83ef034a106200bc00f1076009a007c009001e00cc00d80130012005c2a085790ad600140b085c2802f005c0098009079e0b3411d81bf006a111c1b7802e806b0b3400988170ac205b42e9402f8042002401a802f0c2100d60098411102d008600480050089005e00d85ed0012001400c843b0012186c31682590616005a00cc009103618b200bc0210b75004e00985d704161592009c0130c4a16ac00483470c39004e0488564801b061c2b4860a801301d4004820b00f90026004807900fa01ac070806902ee025c033834d02b9002603e80ab00de01a403c824300360d6c1aa806d06760192001c0190cea044c3a280a5000a000c0048793001a00dc04a803a801b00140898745003219d4128800984961e44006878a8007002400c867502261d143c680a501be004c3c98003018e030438b8735042a02642f487d90119000e351800300b6077c0f080710f161e240d887d2802719d4009878d014a002406280cb01921cd400b86a300861c5c02d8099026201c402e81a10fa50066089874500120014070807b0f1a029436f80b5013a1e4439a839901060e541e480410f26024c12587170f16006403b81a910de03e401a819f014101061128230807f006c20a403d82e2112422783b906e602a40c880e9025e1fda01dc015008100c604f80db02220e9a012c01b001f00140074015813600a400d80250102208c00a402582aa011c00d802503060b5c08e81b9032d00be002881a804f) (q (ReplayFast.packedGroup 2 0x42000c0e10002001c01985390006001c01980290a860c1c0068547000a149c0c2802b001222140c880730026009c007853b04721094005882500621b6a009c003000e00cc0148543001a151c002823d059a10c4157853c800f001c006c0250005001e0098155000600140158015001a0c8410d81190a66) (ReplayFast.packedGroup 0 0x1980030002226a001c0e10072)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12177 : (runProg 6 (evenMask 217) (s12177,get4 s12177 0) p12177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h86 h90 h91 h96 h106 h108 h112
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u106 (R u90 (R u78 Z485 78) 90) 106)
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u90 (R u86 (R u78 Z1543 78) 86) 90)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u105 := (R (R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110) u122 122)
  have u98 := (R (R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110) u122 122)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u28 := (R u92 Z1394 92)
  have u97 := (R u105 (R u98 (R u65 Z1694 65) 98) 105)
  have u34 := (R u98 Z1712 98)
  have u41 := (R u105 Z2083 105)
  have u107 := (R u121 (R u106 (R u105 Z2112 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2115 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2119 105) 106) 121)
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u86 (R u82 Z895 82) 86) 90)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have good : Claims4 f s12177 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u112 Z2061 112),Z3775,(R Z5721 u107 107)⟩,⟨(R u1 Z389 1),Z2709,Z4200,(R Z6876 u108 108)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R u57 Z2918 57),(R Z4681 u114 114),Z7200⟩,⟨Z1599,Z3375,(R Z5208 u91 91),(R (R (R Z7765 u64 64) u94 94) u110 110)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R Z2266 u42 42),Z3835,(R Z5832 u109 109)⟩,⟨(R u68 Z577 68),(R u117 Z2741 117),Z4408,(R Z7005 u110 110)⟩,⟨Z1162,Z3052,(R Z4926 u15 15),(R Z7278 u108 108)⟩,⟨Z1818,Z3447,(R (R Z5458 u91 91) u114 114),(R Z7827 u110 110)⟩⟩,⟨⟨(R u1 Z176 1),(R u112 Z2436 112),Z3879,Z6714⟩,⟨Z733,(R u53 Z2807 53),Z4509,(R Z7051 u74 74)⟩,⟨(R u57 Z1248 57),(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z4975 u15 15),(R (R Z7452 u64 64) u94 94)⟩,⟨(R u117 Z1900 117),Z3591,(R Z5526 u114 114),(R u117 Z1900 117)⟩⟩,⟨⟨Z329,(R (R Z2585 u18 18) u34 34),(R (R Z4064 u15 15) u91 91),(R Z6759 u108 108)⟩,⟨(R u112 (R u78 Z788 78) 112),(R u117 Z2846 117),(R Z4616 u107 107),(R Z7152 u74 74)⟩,⟨(R (R Z1497 u94 94) u125 125),Z3295,(R (R Z5027 u15 15) u107 107),(R Z7659 u64 64)⟩,⟨Z1995,Z3692,Z5577,Z1995⟩⟩⟩,⟨⟨⟨(R u1 Z8 1),(R u112 Z2070 112),Z3784,Z5748⟩,⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R u53 Z2721 53),Z4245,(R Z6895 u74 74)⟩,⟨(R u117 Z1069 117),(R u57 Z2948 57),Z4696,(R Z7237 u64 64)⟩,⟨(R (R Z1604 u91 91) u96 96),Z3384,Z5254,(R Z7781 u64 64)⟩⟩,⟨⟨(R u4 Z151 4),(R Z2318 u41 41),Z3858,(R Z5857 u114 114)⟩,⟨(R (R Z620 u14 14) u15 15),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4472,(R Z7018 u110 110)⟩,⟨Z1178,(R u57 (R u53 Z3110 53) 57),(R (R Z4955 u15 15) u91 91),(R Z7285 u108 108)⟩,⟨(R u4 Z1836 4),Z3498,(R (R (R Z5482 u91 91) u109 109) u114 114),(R Z7834 u108 108)⟩⟩,⟨⟨(R u65 Z206 65),(R u112 Z2488 112),Z3883,(R Z6730 u64 64)⟩,⟨Z738,(R u53 Z2818 53),Z4537,(R Z7080 u74 74)⟩,⟨(R Z1363 u28 28),Z3211,(R Z4991 u15 15),Z7472⟩,⟨Z1924,Z3613,Z5530,Z1924⟩⟩,⟨⟨(R u4 Z339 4),Z2639,(R Z4077 u15 15),(R Z6824 u108 108)⟩,⟨Z917,(R Z2880 u64 64),(R (R Z4628 u109 109) u114 114),(R (R Z7158 u74 74) u108 108)⟩,⟨(R u32 Z1554 32),(R u112 Z3304 112),(R (R Z5035 u15 15) u109 109),(R (R Z7684 u64 64) u110 110)⟩,⟨Z2016,Z3727,Z5581,Z2016⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z2079,Z3801,(R (R Z5803 u107 107) u114 114)⟩,⟨(R (R (R Z543 u73 73) u91 91) u107 107),(R u53 Z2725 53),(R Z4361 u91 91),Z6911⟩,⟨Z1134,(R u57 Z3002 57),Z4716,(R Z7254 u94 94)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3415,(R Z5299 u114 114),(R (R Z7793 u64 64) u110 110)⟩⟩,⟨⟨(R u4 Z157 4),(R (R (R Z2371 u14 14) u42 42) u48 48),Z3866,Z5864⟩,⟨(R u78 Z633 78),(R u53 Z2759 53),(R Z4489 u114 114),(R Z7023 u110 110)⟩,⟨(R u32 Z1187 32),Z3158,(R (R Z4964 u15 15) u91 91),(R Z7292 u64 64)⟩,⟨(R u68 Z1851 68),Z3524,(R (R Z5496 u91 91) u114 114),Z7840⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R u112 (R (R Z2501 u108 108) u110 110) 112),(R Z3898 u15 15),(R (R Z6738 u74 74) u94 94)⟩,⟨Z747,(R u53 Z2822 53),Z4548,(R (R Z7114 u74 74) u110 110)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z3235 u64 64),(R (R Z5004 u15 15) u109 109),(R Z7577 u64 64)⟩,⟨Z1954,Z3620,(R Z5554 u107 107),Z1954⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z2665 u113 113) u123 123),(R (R Z4100 u15 15) u114 114),(R Z6851 u108 108)⟩,⟨(R (R (R Z964 u81 81) u84 84) u91 91),Z2894,(R Z4636 u109 109),(R (R Z7164 u74 74) u108 108)⟩,⟨(R u32 Z1560 32),Z3337,(R Z5047 u15 15),(R Z7751 u94 94)⟩,⟨Z2028,Z3735,(R Z5676 u107 107),Z2028⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z2207,Z3829,(R Z5812 u107 107)⟩,⟨(R u4 Z555 4),(R u53 Z2732 53),(R Z4389 u109 109),(R Z6970 u64 64)⟩,⟨Z1146,(R u57 Z3012 57),Z4724,Z7272⟩,⟨Z1782,Z3424,(R Z5426 u91 91),Z7820⟩⟩,⟨⟨(R u68 Z163 68),Z2413,Z3875,Z5871⟩,⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R u117 (R u86 Z2783 86) 117),Z4500,Z7034⟩,⟨(R u32 Z1202 32),(R Z3180 u64 64),(R (R Z4970 u15 15) u107 107),(R Z7387 u64 64)⟩,⟨(R u68 Z1863 68),Z3575,(R Z5504 u91 91),(R (R Z7850 u64 64) u110 110)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R u57 (R u53 Z2512 53) 57),Z3954,(R Z6745 u74 74)⟩,⟨Z758,(R u117 Z2836 117),(R Z4605 u107 107),(R (R (R Z7136 u64 64) u74 74) u94 94)⟩,⟨Z1470,(R (R Z3260 u123 123) u125 125),(R Z5010 u15 15),Z7621⟩,⟨Z1977,Z3675,(R Z5565 u109 109),Z1977⟩⟩,⟨⟨(R u68 Z361 68),Z2671,(R Z4113 u15 15),(R Z6864 u108 108)⟩,⟨(R u4 Z989 4),Z2907,(R Z4648 u109 109),(R (R Z7172 u64 64) u74 74)⟩,⟨Z1568,Z3352,(R Z5053 u15 15),(R Z7757 u94 94)⟩,⟨Z2046,Z3741,(R Z5685 u109 109),Z2046⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u112 Z2064 112),Z3776,(R Z5723 u107 107)⟩,⟨(R u1 Z392 1),(R (R Z2715 u84 84) u114 114),Z4209,(R Z6883 u64 64)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R u57 Z2922 57),(R Z4685 u114 114),(R Z7222 u108 108)⟩,⟨(R (R Z1600 u91 91) u96 96),Z3376,(R Z5218 u91 91),(R (R Z7767 u64 64) u94 94)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z2268 u42 42) u48 48),Z3837,(R Z5833 u109 109)⟩,⟨(R u92 (R u68 Z580 68) 92),(R u117 Z2744 117),Z4409,(R Z7008 u64 64)⟩,⟨Z1164,(R (R Z3074 u28 28) u64 64),(R Z4933 u15 15),Z7280⟩,⟨(R u4 Z1825 4),Z3469,(R Z5460 u91 91),(R (R Z7829 u64 64) u110 110)⟩⟩,⟨⟨(R u1 Z180 1),(R u112 Z2437 112),Z3880,Z6719⟩,⟨Z734,(R u53 Z2808 53),Z4512,(R Z7062 u74 74)⟩,⟨(R u57 Z1250 57),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z4976 u15 15),(R Z7457 u110 110)⟩,⟨(R u117 Z1907 117),Z3593,Z5527,(R u117 Z1907 117)⟩⟩,⟨⟨Z330,Z2623,(R Z4068 u15 15),Z6762⟩,⟨(R u112 (R u78 Z797 78) 112),(R u117 Z2847 117),(R Z4617 u107 107),(R (R Z7153 u74 74) u108 108)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R u112 Z3296 112),(R (R Z5028 u15 15) u107 107),(R Z7672 u64 64)⟩,⟨Z1998,Z3696,Z5578,Z1998⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R u112 Z2071 112),Z3786,Z5749⟩,⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R u53 Z2722 53),(R Z4316 u91 91),(R (R Z6896 u74 74) u108 108)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u57 Z2951 57),Z4701,(R Z7250 u94 94)⟩,⟨(R u32 Z1609 32),Z3385,(R Z5283 u107 107),(R Z7786 u64 64)⟩⟩,⟨⟨(R u4 Z152 4),(R Z2320 u41 41),Z3859,(R Z5858 u114 114)⟩,⟨(R (R Z621 u14 14) u15 15),(R u53 Z2754 53),(R Z4477 u107 107),Z7019⟩,⟨Z1179,(R u57 (R u53 Z3116 53) 57),(R (R (R Z4960 u15 15) u91 91) u114 114),(R Z7288 u110 110)⟩,⟨(R u4 Z1837 4),Z3501,(R (R Z5484 u91 91) u109 109),(R Z7835 u108 108)⟩⟩,⟨⟨(R u65 Z212 65),(R u112 Z2489 112),Z3884,(R Z6731 u74 74)⟩,⟨Z740,(R u53 Z2819 53),Z4540,(R Z7111 u74 74)⟩,⟨(R Z1364 u28 28),(R Z3232 u64 64),(R (R Z4993 u15 15) u107 107),(R Z7474 u108 108)⟩,⟨Z1939,Z3614,Z5531,Z1939⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z2660 u113 113) u123 123),(R Z4080 u15 15),Z6827⟩,⟨Z935,(R Z2881 u64 64),(R Z4632 u109 109),(R Z7160 u74 74)⟩,⟨(R u32 Z1555 32),(R u112 Z3307 112),(R (R Z5043 u15 15) u114 114),(R Z7686 u64 64)⟩,⟨Z2021,Z3729,Z5582,Z2021⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z2194,Z3803,(R (R Z5805 u107 107) u114 114)⟩,⟨(R (R (R Z545 u73 73) u91 91) u107 107),(R u53 Z2726 53),Z4376,Z6914⟩,⟨Z1135,(R u57 Z3003 57),Z4717,(R (R Z7256 u64 64) u94 94)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z3417,Z5308,(R Z7795 u64 64)⟩⟩,⟨⟨(R u4 Z158 4),(R (R (R Z2374 u14 14) u42 42) u48 48),Z3868,Z5868⟩,⟨(R (R Z651 u73 73) u109 109),(R u53 Z2761 53),Z4496,Z7025⟩,⟨(R u32 Z1190 32),Z3177,(R (R Z4965 u15 15) u91 91),(R Z7342 u64 64)⟩,⟨(R u68 Z1854 68),Z3540,(R (R Z5497 u91 91) u114 114),(R Z7842 u64 64)⟩⟩,⟨⟨(R Z250 u14 14),(R u112 (R (R Z2502 u108 108) u110 110) 112),Z3926,(R Z6741 u74 74)⟩,⟨Z749,(R u117 Z2833 117),Z4549,(R (R Z7117 u64 64) u74 74)⟩,⟨(R (R u92 (R (R Z1445 u84 84) u91 91) 92) u96 96),Z3237,(R (R Z5006 u15 15) u114 114),(R (R Z7596 u64 64) u94 94)⟩,⟨(R u98 Z1963 98),Z3651,(R Z5555 u107 107),(R u98 Z1963 98)⟩⟩,⟨⟨(R u4 Z351 4),Z2666,(R Z4104 u15 15),(R Z6852 u110 110)⟩,⟨(R (R (R Z967 u81 81) u84 84) u91 91),Z2899,(R Z4640 u109 109),(R (R Z7165 u74 74) u108 108)⟩,⟨(R u32 Z1562 32),Z3339,(R Z5049 u15 15),(R Z7752 u94 94)⟩,⟨Z2030,Z3737,(R Z5677 u107 107),Z2030⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z2263 u42 42) u48 48),Z3830,(R Z5813 u107 107)⟩,⟨(R u4 Z557 4),(R u53 Z2735 53),(R Z4392 u109 109),Z6976⟩,⟨Z1151,(R u57 Z3013 57),Z4729,(R Z7273 u108 108)⟩,⟨Z1787,Z3430,(R (R Z5445 u91 91) u107 107),Z7821⟩⟩,⟨⟨(R u68 Z172 68),Z2415,Z3876,(R (R Z6565 u64 64) u94 94)⟩,⟨(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),(R u117 (R u86 Z2788 86) 117),Z4504,(R Z7041 u74 74)⟩,⟨(R u86 Z1212 86),(R Z3181 u64 64),(R (R Z4971 u15 15) u109 109),(R Z7397 u64 64)⟩,⟨(R u53 Z1874 53),Z3577,(R Z5505 u91 91),(R u53 Z1874 53)⟩⟩,⟨⟨(R Z302 u15 15),(R u57 (R u53 Z2518 53) 57),Z3958,(R Z6746 u74 74)⟩,⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R u117 Z2843 117),(R Z4608 u107 107),(R Z7139 u74 74)⟩,⟨Z1471,(R Z3261 u125 125),(R Z5011 u15 15),(R Z7625 u108 108)⟩,⟨Z1982,Z3677,(R Z5572 u114 114),Z1982⟩⟩,⟨⟨(R u68 Z371 68),Z2677,(R Z4116 u15 15),(R Z6869 u108 108)⟩,⟨Z1023,Z2908,(R Z4673 u114 114),Z7182⟩,⟨Z1571,Z3353,(R Z5054 u15 15),(R (R Z7758 u64 64) u94 94)⟩,⟨(R Z2052 u48 48),Z3749,(R Z5694 u114 114),(R Z2052 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u112 Z2065 112),Z3778,(R Z5728 u109 109)⟩,⟨(R u1 Z398 1),(R Z2717 u84 84),(R Z4224 u109 109),(R Z6884 u74 74)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R u57 (R Z2929 u41 41) 57),(R Z4688 u114 114),Z7224⟩,⟨(R (R Z1602 u91 91) u96 96),Z3380,Z5230,(R (R Z7768 u64 64) u94 94)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z2299,Z3841,(R Z5834 u109 109)⟩,⟨(R u92 (R u68 Z589 68) 92),(R u117 Z2745 117),Z4420,Z7016⟩,⟨Z1165,(R (R Z3075 u28 28) u64 64),(R Z4935 u15 15),Z7281⟩,⟨(R u4 Z1827 4),Z3470,(R (R (R Z5475 u91 91) u107 107) u114 114),Z7830⟩⟩,⟨⟨(R u1 Z186 1),Z2447,Z3881,Z6724⟩,⟨Z735,(R u53 Z2810 53),(R Z4520 u107 107),(R Z7066 u74 74)⟩,⟨(R Z1256 u26 26),(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125),(R Z4977 u15 15),(R Z7460 u64 64)⟩,⟨(R u117 Z1913 117),Z3595,Z5528,(R u117 Z1913 117)⟩⟩,⟨⟨Z334,Z2634,(R Z4073 u15 15),(R Z6813 u108 108)⟩,⟨(R u112 (R u78 Z799 78) 112),Z2859,(R Z4620 u107 107),(R Z7155 u74 74)⟩,⟨(R u32 Z1504 32),(R u112 Z3298 112),(R (R Z5032 u15 15) u109 109),(R Z7677 u64 64)⟩,⟨Z2008,Z3725,Z5579,Z2008⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u112 Z2073 112),Z3787,(R (R Z5792 u107 107) u109 109)⟩,⟨(R Z515 u15 15),(R u53 Z2723 53),(R (R Z4345 u91 91) u114 114),(R Z6898 u74 74)⟩,⟨(R (R u86 Z1126 86) u94 94),(R u57 Z3000 57),Z4704,(R Z7251 u94 94)⟩,⟨(R u32 Z1614 32),Z3412,(R Z5288 u109 109),(R (R Z7790 u64 64) u108 108)⟩⟩,⟨⟨(R u4 Z154 4),(R Z2321 u41 41),Z3860,(R Z5859 u114 114)⟩,⟨(R u78 Z627 78),(R u53 Z2755 53),(R Z4480 u107 107),Z7020⟩,⟨Z1181,(R u57 (R u53 Z3122 53) 57),(R (R Z4962 u15 15) u91 91),(R (R Z7289 u64 64) u110 110)⟩,⟨(R u4 Z1838 4),Z3506,(R (R Z5487 u91 91) u109 109),(R (R Z7836 u64 64) u108 108)⟩⟩,⟨⟨(R u65 Z218 65),(R u112 Z2490 112),Z3885,(R Z6735 u74 74)⟩,⟨Z744,(R u53 Z2820 53),Z4544,(R Z7112 u74 74)⟩,⟨(R Z1366 u28 28),(R Z3233 u64 64),(R Z4998 u15 15),Z7477⟩,⟨(R Z1945 u34 34),Z3615,Z5537,(R Z1945 u34 34)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z2661 u113 113) u123 123),(R (R Z4088 u15 15) u107 107),(R Z6828 u64 64)⟩,⟨Z938,(R Z2883 u64 64),(R Z4633 u109 109),(R Z7161 u74 74)⟩,⟨(R u32 Z1557 32),(R Z3312 u96 96),(R (R Z5044 u15 15) u114 114),(R (R Z7740 u64 64) u94 94)⟩,⟨Z2022,Z3732,Z5583,Z2022⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z2196,Z3823,(R (R Z5806 u107 107) u114 114)⟩,⟨(R u4 Z548 4),(R u53 Z2728 53),Z4380,(R Z6916 u64 64)⟩,⟨Z1137,(R u57 Z3010 57),Z4720,(R Z7261 u110 110)⟩,⟨(R (R u32 Z1630 32) u64 64),Z3420,Z5312,(R Z7818 u108 108)⟩⟩,⟨⟨(R u68 Z160 68),Z2401,Z3873,Z5869⟩,⟨(R u78 Z680 78),(R u117 Z2781 117),Z4497,(R Z7028 u108 108)⟩,⟨(R u32 Z1191 32),Z3178,(R Z4967 u15 15),(R Z7369 u64 64)⟩,⟨(R u98 (R u68 Z1857 68) 98),Z3559,(R (R Z5498 u91 91) u114 114),(R (R (R Z7845 u64 64) u108 108) u110 110)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R u112 (R (R Z2503 u108 108) u110 110) 112),(R Z3942 u109 109),(R Z6742 u74 74)⟩,⟨Z753,(R u117 Z2834 117),(R (R Z4592 u107 107) u109 109),(R (R Z7131 u74 74) u94 94)⟩,⟨Z1447,(R (R Z3258 u123 123) u125 125),(R Z5008 u15 15),(R Z7604 u64 64)⟩,⟨Z1966,Z3671,(R Z5561 u109 109),Z1966⟩⟩,⟨⟨(R u4 Z352 4),Z2667,(R Z4108 u15 15),(R Z6855 u64 64)⟩,⟨(R u4 Z976 4),Z2900,(R Z4641 u109 109),(R (R Z7168 u74 74) u110 110)⟩,⟨Z1564,Z3341,(R Z5051 u15 15),(R (R Z7753 u64 64) u94 94)⟩,⟨Z2033,Z3738,(R Z5678 u107 107),Z2033⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z2264 u42 42) u48 48),Z3831,(R (R Z5824 u109 109) u114 114)⟩,⟨(R u4 Z561 4),(R u53 Z2736 53),(R Z4397 u114 114),(R Z6981 u64 64)⟩,⟨Z1157,(R u57 Z3014 57),Z4732,Z7275⟩,⟨(R (R Z1813 u97 97) u107 107),Z3441,(R (R Z5448 u91 91) u114 114),(R Z7824 u108 108)⟩⟩,⟨⟨(R (R u68 (R Z174 u66 66) 68) u84 84),Z2418,Z3877,Z6641⟩,⟨(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),(R u117 (R u86 Z2789 86) 117),Z4505,(R Z7047 u74 74)⟩,⟨(R u86 Z1224 86),(R Z3182 u64 64),(R (R Z4973 u15 15) u114 114),Z7421⟩,⟨(R u53 Z1879 53),Z3579,(R Z5523 u107 107),(R u53 Z1879 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z2582 u18 18),Z3962,Z6752⟩,⟨(R u78 Z785 78),(R u117 Z2844 117),(R Z4612 u107 107),(R (R Z7141 u74 74) u110 110)⟩,⟨Z1473,(R (R Z3263 u123 123) u125 125),(R (R (R Z5021 u15 15) u107 107) u109 109),(R Z7628 u110 110)⟩,⟨Z1984,Z3684,(R Z5573 u114 114),Z1984⟩⟩,⟨⟨(R u68 Z377 68),Z2684,(R Z4120 u15 15),Z6872⟩,⟨(R u53 Z1038 53),Z2909,(R Z4677 u114 114),Z7186⟩,⟨Z1594,Z3355,(R Z5055 u15 15),(R (R Z7760 u94 94) u108 108)⟩,⟨(R Z2056 u48 48),Z3756,Z5702,(R Z2056 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u112 Z2067 112),Z3780,(R Z5730 u109 109)⟩,⟨(R (R Z462 u14 14) u42 42),(R (R Z2718 u84 84) u114 114),Z4240,(R Z6889 u74 74)⟩,⟨(R u117 Z1064 117),(R u57 Z2947 57),(R Z4689 u114 114),(R Z7233 u108 108)⟩,⟨(R Z1603 u96 96),Z3382,(R Z5249 u107 107),(R Z7778 u110 110)⟩⟩,⟨⟨(R u4 Z150 4),(R Z2316 u41 41),Z3854,(R Z5836 u109 109)⟩,⟨Z599,(R u117 Z2751 117),Z4469,(R Z7017 u108 108)⟩,⟨Z1177,(R (R (R Z3099 u108 108) u122 122) u123 123),(R (R Z4952 u15 15) u91 91),(R Z7282 u64 64)⟩,⟨(R u4 Z1828 4),Z3472,(R (R Z5477 u91 91) u107 107),(R Z7832 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z2453 u107 107) u109 109),Z3882,(R Z6726 u108 108)⟩,⟨Z736,(R u53 Z2817 53),(R Z4524 u109 109),(R Z7076 u74 74)⟩,⟨Z1355,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125),(R Z4978 u15 15),Z7468⟩,⟨(R (R Z1919 u97 97) u109 109),Z3596,Z5529,(R (R Z1919 u97 97) u109 109)⟩⟩,⟨⟨(R u4 Z335 4),Z2635,(R Z4076 u15 15),Z6823⟩,⟨(R u1 Z825 1),Z2878,(R (R Z4625 u109 109) u114 114),(R Z7156 u74 74)⟩,⟨Z1553,Z3301,(R (R Z5034 u15 15) u109 109),(R (R Z7681 u64 64) u108 108)⟩,⟨Z2012,Z3726,Z5580,Z2012⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u112 Z2076 112),Z3789,(R (R Z5794 u107 107) u109 109)⟩,⟨(R (R Z540 u73 73) u91 91),(R u53 Z2724 53),(R Z4356 u91 91),Z6910⟩,⟨Z1129,(R u57 Z3001 57),Z4713,(R (R Z7252 u94 94) u108 108)⟩,⟨(R u32 Z1620 32),Z3413,(R Z5290 u109 109),(R Z7791 u110 110)⟩⟩,⟨⟨(R u4 Z156 4),Z2356,Z3861,(R Z5862 u114 114)⟩,⟨(R u78 Z628 78),(R u53 Z2758 53),(R Z4484 u109 109),(R Z7022 u108 108)⟩,⟨Z1182,(R u57 (R u53 Z3123 53) 57),(R (R Z4963 u15 15) u91 91),Z7290⟩,⟨(R u98 (R u68 Z1848 68) 98),Z3522,(R (R Z5495 u91 91) u114 114),(R Z7837 u110 110)⟩⟩,⟨⟨(R u65 Z219 65),(R u112 Z2500 112),Z3886,(R Z6736 u74 74)⟩,⟨Z746,(R u53 Z2821 53),Z4545,(R (R Z7113 u74 74) u108 108)⟩,⟨Z1367,(R Z3234 u64 64),(R (R Z5003 u15 15) u107 107),(R Z7481 u108 108)⟩,⟨(R Z1949 u34 34),Z3619,Z5538,(R Z1949 u34 34)⟩⟩,⟨⟨(R u4 Z346 4),(R Z2662 u113 113),(R (R Z4092 u15 15) u109 109),(R (R Z6847 u64 64) u94 94)⟩,⟨Z940,Z2893,(R Z4635 u109 109),(R (R Z7162 u64 64) u74 74)⟩,⟨(R u32 Z1558 32),Z3331,(R (R Z5046 u15 15) u114 114),(R (R Z7749 u94 94) u108 108)⟩,⟨Z2025,Z3733,(R (R Z5674 u107 107) u114 114),Z2025⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z2198,Z3828,(R Z5809 u107 107)⟩,⟨(R u4 Z551 4),(R u53 Z2729 53),(R Z4388 u107 107),Z6965⟩,⟨Z1141,(R u57 Z3011 57),Z4721,(R Z7264 u64 64)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z3422,(R Z5419 u91 91),(R Z7819 u110 110)⟩⟩,⟨⟨(R u68 Z161 68),Z2412,Z3874,Z5870⟩,⟨(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),(R u117 Z2782 117),Z4499,(R Z7031 u110 110)⟩,⟨(R u32 Z1200 32),(R Z3179 u64 64),(R Z4968 u15 15),Z7386⟩,⟨(R u98 (R u68 Z1860 68) 98),Z3574,(R Z5503 u91 91),(R (R Z7848 u64 64) u108 108)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R u112 (R (R Z2506 u108 108) u110 110) 112),(R Z3950 u114 114),(R (R Z6743 u74 74) u108 108)⟩,⟨Z756,(R u117 Z2835 117),(R (R Z4597 u107 107) u114 114),(R (R Z7135 u74 74) u94 94)⟩,⟨Z1469,(R (R Z3259 u123 123) u125 125),(R Z5009 u15 15),Z7615⟩,⟨(R Z1974 u110 110),Z3674,(R Z5562 u109 109),(R Z1974 u110 110)⟩⟩,⟨⟨(R u4 Z353 4),Z2668,(R Z4112 u15 15),Z6863⟩,⟨(R u4 Z980 4),Z2906,(R Z4644 u109 109),(R Z7170 u74 74)⟩,⟨Z1566,Z3351,(R Z5052 u15 15),(R (R Z7754 u94 94) u108 108)⟩,⟨Z2042,Z3739,(R Z5679 u107 107),Z2042⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z2265 u42 42) u48 48),Z3833,(R (R Z5826 u109 109) u114 114)⟩,⟨(R u4 Z564 4),(R u117 Z2737 117),Z4405,(R (R Z7000 u64 64) u94 94)⟩,⟨Z1158,(R u57 Z3015 57),(R (R Z4922 u15 15) u91 91),Z7276⟩,⟨(R (R Z1815 u97 97) u107 107),Z3446,(R Z5450 u91 91),(R Z7825 u108 108)⟩⟩,⟨⟨Z175,(R u112 Z2435 112),Z3878,(R Z6713 u74 74)⟩,⟨Z732,Z2806,Z4508,(R Z7050 u74 74)⟩,⟨(R (R Z1233 u84 84) u96 96),Z3183,(R Z4974 u15 15),(R Z7433 u64 64)⟩,⟨(R u53 Z1885 53),Z3589,(R Z5524 u109 109),(R u53 Z1885 53)⟩⟩,⟨⟨Z327,(R (R Z2583 u18 18) u34 34),Z3966,Z6758⟩,⟨(R u78 Z786 78),(R u117 Z2845 117),(R Z4613 u107 107),(R (R Z7144 u64 64) u74 74)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R u112 Z3293 112),(R (R Z5025 u15 15) u107 107),(R (R Z7651 u64 64) u94 94)⟩,⟨Z1986,Z3691,(R Z5576 u114 114),Z1986⟩⟩,⟨⟨(R u68 Z378 68),Z2697,(R Z4196 u91 91),(R Z6873 u64 64)⟩,⟨(R Z1044 u22 22),(R u57 Z2914 57),(R Z4680 u114 114),Z7196⟩,⟨Z1595,Z3373,(R Z5056 u15 15),(R (R (R Z7762 u64 64) u94 94) u108 108)⟩,⟨(R u112 Z2058 112),Z3763,Z5704,(R u112 Z2058 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12177 ok12177)
