import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s38328 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2089211) (lf 8191246184813662093372) (lf 90117)) (node (lf 55528894341157) (lf 8043555122140730982430) (lf 55528894341157) (lf 55528894341157)) (node (lf 516157) (lf 139652607492186) (lf 516157) (lf 516157)) (node (lf 1567303803656110156) (lf 8191345237617185357836) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 9961376916589078724614) (lf 3227925) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318390292621) (lf 9371909854331165917228) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777861) (lf 1022431474152505358) (lf 1777861) (lf 1777861)) (node (lf 65427989127239) (lf 7305703368091958116372) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 2214797335) (lf 3211591) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025196665124454420) (lf 8486484158687564480566) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8781650092566125297862) (lf 1022420480244023328) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389501005) (lf 8560289131788860375062) (lf 8389501005) (lf 8389501005))) (node (node (lf 52229017165851) (lf 3441003) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124558541550665770) (lf 9372081008709192351820) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232641372183) (lf 1022425979681292348) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 8117396144929766834212) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335443) (lf 8523604031) (lf 8191345265104976052286) (lf 1335443)) (node (lf 10846928731713944436742) (lf 113260301500446) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 401441) (lf 138555109113976) (lf 401441) (lf 401441)) (node (lf 69825364451415) (lf 8559964868217642598414) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 5435957261) (lf 3244321) (lf 5435957261) (lf 5435957261)) (node (lf 12819243175) (lf 7822257255745224917044) (lf 12819243175) (lf 12819243175)) (node (lf 14698537163) (lf 1022425976996937748) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642341) (lf 7231817313704694988822) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10404368998033136959498) (lf 3260753) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 31339772698647) (lf 9298077849736501100602) (lf 31339772698647) (lf 31339772698647)) (node (lf 131955422773452) (lf 1022424878559035428) (lf 131955422773452) (lf 131955422773452)) (node (lf 8523751535) (lf 7010609509406131847194) (lf 8523751535) (lf 8523751535))) (node (node (lf 52231030431759) (lf 3424633) (lf 52231030431759) (lf 52231030431759)) (node (lf 9224227823600260169882) (lf 9150611994532729618510) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135804653068439) (lf 1022439173955239998) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564533) (lf 8191201136722760400934) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 335889) (lf 1024121) (lf 335889) (lf 335889)) (node (lf 7046766629) (lf 8486529181489698734110) (lf 7046766629) (lf 7046766629)) (node (lf 11953940561512599404548) (lf 1022398488668962828) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140202699579599) (lf 8117288046444081840142) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 14161240211) (lf 3440941) (lf 14161240211) (lf 14161240211)) (node (lf 3288703017) (lf 9298113875234985246772) (lf 3288703017) (lf 3288703017)) (node (lf 121509793849541) (lf 855766399216762902) (lf 121509793849541) (lf 121509793849541)) (node (lf 893003) (lf 6936723451720333836310) (lf 893003) (lf 893003))) (node (node (lf 120409073901723) (lf 3342681) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802102669463) (lf 8486529196882861523002) (lf 135802102669463) (lf 135802102669463)) (node (lf 8043744303020015894674) (lf 1022438072832983078) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856913489) (lf 7969786161343779700768) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 105014032031887) (lf 3506559) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021037) (lf 126458065109076) (lf 139100906021037) (lf 139100906021037)) (node (lf 14564384981) (lf 1022439175163199568) (lf 14564384981) (lf 14564384981)) (node (lf 16712130775) (lf 8117504237917893689392) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 13624369291) (lf 3293449) (lf 13624369291) (lf 13624369291)) (node (lf 12550758539) (lf 7600896322462261133356) (lf 12550758539) (lf 12550758539)) (node (lf 12027736546106338197510) (lf 1022438071088152588) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892579) (lf 8117504219226196017166) (lf 1892579) (lf 1892579))) (node (node (lf 30238650343447) (lf 3440955) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 9372080995515052818484) (lf 12282388643) (lf 12282388643)) (node (lf 61029271347279) (lf 846761398985261082) (lf 61029271347279) (lf 61029271347279)) (node (lf 2056431) (lf 8117414151631694954518) (lf 2056431) (lf 2056431))) (node (node (lf 14832377997) (lf 3424613) (lf 14832377997) (lf 14832377997)) (node (lf 3825655849) (lf 9371927886321861476428) (lf 3825655849) (lf 3825655849)) (node (lf 119311307415701) (lf 1022421581366280248) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367650955440) (lf 7231979448788838760480) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1319070) (lf 14362001413) (lf 1319070) (lf 1319070)) (node (lf 69823216705567) (lf 138552827412566) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610379350171) (lf 7674584201973245181964) (lf 122610379350171) (lf 122610379350171)) (node (lf 66527500640313) (lf 8191237175415384080440) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 90119) (lf 8389566557) (lf 8117540273311982485564) (lf 90119)) (node (lf 99517413499043) (lf 9371756724247253647390) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228259873) (lf 126459138850916) (lf 4228259873) (lf 4228259873)) (node (lf 139103053766869) (lf 8191020979543525720078) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 9961593097067773902854) (lf 3211543) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103915728511117) (lf 131952938975276) (lf 103915728511117) (lf 103915728511117)) (node (lf 1908953) (lf 1022399588717477908) (lf 1908953) (lf 1908953)) (node (lf 108203214782563847118798886) (lf 8560117993903508357140) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3825410069) (lf 3342663) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447589) (lf 136351656640566) (lf 103916265447589) (lf 103916265447589)) (node (lf 8781650092566125265038) (lf 1022431475360464928) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980517101) (lf 7010483408616565243930) (lf 16980517101) (lf 16980517101))) (node (node (lf 34636831121423) (lf 3285391) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124557991190806554) (lf 8043744299713359953998) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038389123694614) (lf 1022435875286089788) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 8117423166527531106340) (lf 1859795) (lf 1859795)))) (node (node (node (lf 106501) (lf 1148555360443678942) (lf 8191345268403510935620) (lf 106501)) (node (lf 10847144912192639614982) (lf 8043744273325080887326) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13356277955) (lf 9298194966416557129828) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451359) (lf 7010456380421731205134) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1204243) (lf 3424547) (lf 1204243) (lf 1204243)) (node (lf 16040468623) (lf 9371864822732938641460) (lf 16040468623) (lf 16040468623)) (node (lf 8043708269824413548682) (lf 1022439171136667668) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13282196226605860028456) (lf 6125039690877872898070) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 10671579275) (lf 3473749) (lf 10671579275) (lf 10671579275)) (node (lf 93696104730989123407855654) (lf 8412643141396086767674) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107619411) (lf 1022438072698765348) (lf 6107619411) (lf 6107619411)) (node (lf 8523735119) (lf 8191210137324945391642) (lf 8523735119) (lf 8523735119))) (node (node (lf 88521357615247) (lf 3375485) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389107771) (lf 9372026966613175435342) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571222) (lf 1022431477776384068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 7010591507102250238000) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1006739467) (lf 3195139) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 9372026940224896368670) (lf 1400875) (lf 1400875)) (node (lf 14295802051) (lf 1022407284762116108) (lf 14295802051) (lf 14295802051)) (node (lf 1144036915530088654) (lf 7674638246268285353998) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 46732801155093) (lf 3424565) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 9371909858729212428340) (lf 16174686381) (lf 16174686381)) (node (lf 121510062301325) (lf 1022425977131155478) (lf 121510062301325) (lf 121510062301325)) (node (lf 909387) (lf 7969786155846221561878) (lf 909387) (lf 909387))) (node (node (lf 12684894363) (lf 3473755) (lf 12684894363) (lf 12684894363)) (node (lf 105015642742935) (lf 9372080998813587701818) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133264076821) (lf 846773493613166640) (lf 51133264076821) (lf 51133264076821)) (node (lf 7583965233) (lf 7010591498306157215776) (lf 7583965233) (lf 7583965233))) (node (node (lf 122606218043535) (lf 12080021511) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980091061) (lf 139652204838996) (lf 16980091061) (lf 16980091061)) (node (lf 136354006221012) (lf 1022439175700070488) (lf 136354006221012) (lf 136354006221012)) (node (lf 17114783927) (lf 7674692312553558081592) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 42334217707533) (lf 3244301) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538124898317) (lf 112161729380396) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430101703) (lf 1022399588314824718) (lf 14430101703) (lf 14430101703)) (node (lf 59930430971973) (lf 8560289127390813863950) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 84023517546404981246148614) (lf 3350935) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6863008549520194945170) (lf 112162400469046) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644900102929465358) (lf 1022425977399590938) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859755) (lf 8117423158830949711894) (lf 1859755) (lf 1859755))) (node (node (lf 14832607381) (lf 3359079) (lf 14832607381) (lf 14832607381)) (node (lf 3825639449) (lf 136353133035596) (lf 3825639449) (lf 3825639449)) (node (lf 972894631594852500) (lf 1022435875017654328) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958547) (lf 8117450185926272122912) (lf 958547) (lf 958547))) (node (node (lf 11476967587) (lf 16107044869) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866551) (lf 9371972927815693402198) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610245001371) (lf 7969786150348663422988) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775325369) (lf 8191345261806441168952) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 548875) (lf 114852565098911132447113276) (lf 8560280145480326545468) (lf 548875)) (node (lf 98967590576290) (lf 102265185058846) (lf 98967590576290) (lf 98967590576290)) (node (lf 4094107681) (lf 139653278580836) (lf 4094107681) (lf 4094107681)) (node (lf 16980353243) (lf 6789077437138304417806) (lf 16980353243) (lf 16980353243))) (node (node (lf 13892837519) (lf 3326231) (lf 13892837519) (lf 13892837519)) (node (lf 6936768500368374268044) (lf 9372026947921477763116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107553867) (lf 1022408384810631188) (lf 6107553867) (lf 6107553867)) (node (lf 9076870068535266394278) (lf 8560145015501272629268) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5973155865) (lf 3490125) (lf 5973155865) (lf 5973155865)) (node (lf 846777897163571348) (lf 9371972910223507357750) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 44535523155985) (lf 1022439171941974048) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906676941) (lf 8191075029336124031002) (lf 15906676941) (lf 15906676941))) (node (node (lf 34636696870935) (lf 3359091) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399648923) (lf 119860592590926) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610110881943) (lf 1022439173821022268) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389599349) (lf 8560280132286187012132) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 122887) (lf 9408965512754617893054) (lf 122887) (lf 122887)) (node (lf 15503646887) (lf 119857371365406) (lf 15503646887) (lf 15503646887)) (node (lf 14161600707) (lf 9372081021903331885156) (lf 14161600707) (lf 14161600707)) (node (lf 69825364353055) (lf 8191048001141289992206) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 10134659219) (lf 3260709) (lf 10134659219) (lf 10134659219)) (node (lf 16040583311) (lf 8486430114392524308532) (lf 16040583311) (lf 16040583311)) (node (lf 44535388872717) (lf 1022405086409916438) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 7010483406417541988374) (lf 16175145191) (lf 16175145191))) (node (node (lf 14698111123) (lf 3473751) (lf 14698111123) (lf 14698111123)) (node (lf 105015777091763) (lf 117660227125306) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698586323) (lf 1022418281623388198) (lf 14698586323) (lf 14698586323)) (node (lf 1974511) (lf 8117306070738196004896) (lf 1974511) (lf 1974511))) (node (node (lf 105014166282391) (lf 3473789) (lf 105014166282391) (lf 105014166282391)) (node (lf 4094074925) (lf 117661971955796) (lf 4094074925) (lf 4094074925)) (node (lf 1777753) (lf 1044959921273897028) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 7231970450385677025328) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 2885902347) (lf 3416479) (lf 2885902347) (lf 2885902347)) (node (lf 1417387) (lf 7822230229749414133804) (lf 1417387) (lf 1417387)) (node (lf 14295867589) (lf 1022418279878557708) (lf 14295867589) (lf 14295867589)) (node (lf 1144036915261587614) (lf 8560117990604973473806) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 10182981059645083369476) (lf 3408183) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959857203) (lf 131953475846196) (lf 3959857203) (lf 3959857203)) (node (lf 8117504253868195217548) (lf 1022438071759241238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 614443) (lf 7010591492808599076886) (lf 614443) (lf 614443))) (node (node (lf 14832328853) (lf 3277149) (lf 14832328853) (lf 14832328853)) (node (lf 9076653869361651925158) (lf 7896161338824648720460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 1022425978875985968) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856721) (lf 8191183119025716002848) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8191075032088930599054) (lf 13690830855) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341815) (lf 9372081013107238862932) (lf 4228341815) (lf 4228341815)) (node (lf 52232909905947) (lf 1044959923018727518) (lf 52232909905947) (lf 52232909905947)) (node (lf 2039929) (lf 8560136028093227171896) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9887797121270329483268) (lf 3162383) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538124849165) (lf 8412643133699505373228) (lf 33538124849165) (lf 33538124849165)) (node (lf 127007486173379) (lf 1022408384407977998) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280644) (lf 8191029990041315360788) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 118209782145171) (lf 3490115) (lf 118209782145171) (lf 118209782145171)) (node (lf 29140480991253) (lf 8043735279319965663286) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609573945543) (lf 1022439171539320858) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941613) (lf 7674737329858134196246) (lf 1941613) (lf 1941613))) (node (node (lf 990895282853200020) (lf 3178857) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12416630964) (lf 8855464088253328293964) (lf 12416630964) (lf 12416630964)) (node (lf 52232775721043) (lf 990893081346408504) (lf 52232775721043) (lf 52232775721043)) (node (lf 974899) (lf 8191291205416773091360) (lf 974899) (lf 974899))) (node (node (lf 12013887651) (lf 16912449541) (lf 12013887651) (lf 12013887651)) (node (lf 12819292319) (lf 9372026971011221946454) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 7674692288364302270476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905708208312) (lf 7969849227131725791292) (lf 136905708208312) (lf 136905708208312))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104999932092) (lf 8191246185913173721150) (lf 77978150488493595035746308)) (node (lf 125356406571173) (lf 9298077834343338311710) (lf 125356406571173) (lf 125356406571173)) (node (lf 499745) (lf 139653412798566) (lf 499745) (lf 499745)) (node (lf 16980353229) (lf 7674521152677973508110) (lf 16980353229) (lf 16980353229))) (node (node (lf 3288473615) (lf 3490079) (lf 3288473615) (lf 3288473615)) (node (lf 8707709974640019669132) (lf 100067638165556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980291) (lf 846758100450377748) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243941) (lf 6493947550754970746902) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 50031738740763) (lf 3539279) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 9372062982216054931510) (lf 1499191) (lf 1499191)) (node (lf 1513271052884082704) (lf 1022418281489170468) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 15906480301) (lf 8560081968405024210970) (lf 15906480301) (lf 15906480301))) (node (node (lf 52231030431771) (lf 3506547) (lf 52231030431771) (lf 52231030431771)) (node (lf 9224227824150620029098) (lf 131955220676686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122609976631447) (lf 1022425979815510078) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566565) (lf 8117396146029278461990) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 139271) (lf 8523817073) (lf 139271) (lf 139271)) (node (lf 3825541159) (lf 131951999451166) (lf 3825541159) (lf 3825541159)) (node (lf 55530505150531) (lf 9372081028500401651824) (lf 55530505150531) (lf 55530505150531)) (node (lf 122610245099679) (lf 7010483402019495477262) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 10403111059) (lf 3227943) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176731369614) (lf 8043735278220454035508) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100344827939109294114947140) (lf 828744801452490774) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712081641) (lf 8117288050842128351254) (lf 16712081641) (lf 16712081641))) (node (node (lf 102815008776339) (lf 3211609) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 131953878499386) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134467) (lf 1022424878693253158) (lf 14430134467) (lf 14430134467)) (node (lf 17114718415) (lf 6936768493214165762080) (lf 17114718415) (lf 17114718415))) (node (node (lf 122608365609119) (lf 3383707) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665325) (lf 119860995244116) (lf 103916399665325) (lf 103916399665325)) (node (lf 1549287205854937112) (lf 1022439174492110918) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 7986667575) (lf 8117414165925346115632) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13624254603) (lf 3178761) (lf 13624254603) (lf 13624254603)) (node (lf 1400995) (lf 9371756731943835041836) (lf 1400995) (lf 1400995)) (node (lf 1026937276964839618) (lf 1022424876948422668) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 843875) (lf 8117414147233648443406) (lf 843875) (lf 843875))) (node (node (lf 117110136283283) (lf 3178809) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 8486529193584326639668) (lf 12550840499) (lf 12550840499)) (node (lf 8707854109071898083468) (lf 1022407285701640218) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056429) (lf 7010609507207108591638) (lf 2056429) (lf 2056429))) (node (node (lf 10805747853) (lf 3318163) (lf 10805747853) (lf 10805747853)) (node (lf 1515577) (lf 117661435084876) (lf 1515577) (lf 1515577)) (node (lf 119311307530389) (lf 1022439173015715888) (lf 119311307530389) (lf 119311307530389)) (node (lf 1085498367919587536) (lf 7305757417884556427296) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1318945) (lf 1144027563506122757) (lf 1318945) (lf 1318945)) (node (lf 8523341879) (lf 125358687682646) (lf 8523341879) (lf 8523341879)) (node (lf 104576584816600607743361050) (lf 6493974566855176880140) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 66528305946681) (lf 8117423177522647384120) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 112161729912970) (lf 3293455) (lf 112161729912970) (lf 112161729912970)) (node (lf 90673421238057828838834188) (lf 7896161321232462676012) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712327) (lf 1022420479036063758) (lf 1712327) (lf 1712327)) (node (lf 1062977070778040516) (lf 7969714097152671875092) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 117659959222418) (lf 3260741) (lf 117659959222418) (lf 117659959222418)) (node (lf 33538661720085) (lf 8486466144289054965814) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609439695047) (lf 1022413883174158368) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194605) (lf 8560226081394077073430) (lf 7584194605) (lf 7584194605))) (node (node (lf 1302559) (lf 3309929) (lf 1302559) (lf 1302559)) (node (lf 16644513972) (lf 9150621000632472748108) (lf 16644513972) (lf 16644513972)) (node (lf 52232775720983) (lf 1022421581634715708) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 8191345248612301635616) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 55528894275619) (lf 1144039658134208517) (lf 55528894275619) (lf 55528894275619)) (node (lf 1144019321196298398) (lf 126458467762266) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 51133398294605) (lf 8191210129628363997196) (lf 51133398294605) (lf 51133398294605)) (node (lf 1040507) (lf 8117450201319434911804) (lf 1040507) (lf 1040507)))))) (node (node (node (node (node (lf 155653) (lf 2056411) (lf 8117504244514963456060) (lf 155653)) (node (lf 88253503491431971867082756) (lf 94568603549726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228325425) (lf 8486529214475047567450) (lf 4228325425) (lf 4228325425)) (node (lf 1567320846287716428) (lf 5534689832924518449166) (lf 1567320846287716428) (lf 1567320846287716428))) (node (node (lf 81605370651179753903570950) (lf 3277077) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915728511141) (lf 119858310889516) (lf 103915728511141) (lf 103915728511141)) (node (lf 1908933) (lf 1022435872199081998) (lf 1908933) (lf 1908933)) (node (lf 65427989127207) (lf 7674638249566820237332) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 3825410071) (lf 3227975) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447603) (lf 125356540198966) (lf 103916265447603) (lf 103916265447603)) (node (lf 8191291231262545068174) (lf 1022421579755667488) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389500973) (lf 6493974574551758274586) (lf 8389500973) (lf 8389500973))) (node (node (lf 18144022421519) (lf 3457387) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 116562057658446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151174) (lf 936852083230507068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 7231970443788607258660) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597587) (lf 115457101795695841518534718) (lf 8560289153779092930622) (lf 1597587)) (node (lf 10847144904496058220550) (lf 9371873817837565493278) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11806195463340117327904) (lf 139654620758136) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 52232909938719) (lf 5903651735997144842254) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 3288604689) (lf 3277089) (lf 3288604689) (lf 3288604689)) (node (lf 11879637135) (lf 102266661453876) (lf 11879637135) (lf 11879637135)) (node (lf 13893197963) (lf 1022431474555158548) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960349040680) (lf 7674539171474529533974) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10404369013426501148690) (lf 3342673) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 34638307581975) (lf 9371864826031473524794) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 1022425978070679588) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 7674692296060883664922) (lf 7584211023) (lf 7584211023))) (node (node (lf 86441664369572614550798358) (lf 3449251) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548349) (lf 9298185947122674466894) (lf 1548349) (lf 1548349)) (node (lf 135804116066455) (lf 1130525565012131902) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852433461) (lf 8117423167627042734118) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 335897) (lf 1024113) (lf 335897) (lf 335897)) (node (lf 3825606697) (lf 9150611968144450551838) (lf 3825606697) (lf 3825606697)) (node (lf 11953940565910645915652) (lf 1022399588180606988) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 122609976598687) (lf 8191075022739054264334) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 7748434236364146507923) (lf 3457325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288702993) (lf 9371900851529957670964) (lf 3288702993) (lf 3288702993)) (node (lf 112713566560397) (lf 1022421579084578838) (lf 112713566560397) (lf 112713566560397)) (node (lf 892971) (lf 8117315072439892623382) (lf 892971) (lf 892971))) (node (node (lf 8043618172539877081226) (lf 3359067) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015642841255) (lf 9298185936127558189114) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 1022439172344627238) (lf 1744981) (lf 1744981)) (node (lf 7584161873) (lf 8117360113933724549152) (lf 7584161873) (lf 7584161873))) (node (node (lf 122606218076303) (lf 3539327) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091067) (lf 131955623329876) (lf 16980091067) (lf 16980091067)) (node (lf 136903762043093) (lf 1044959922079203408) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712130743) (lf 8560280138883256778800) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7453250302387237781643) (lf 3326217) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 12027736550504384708614) (lf 1022439170599796748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1859779) (lf 8560226076996030562318) (lf 1859779) (lf 1859779))) (node (node (lf 47832447049751) (lf 3473723) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388627) (lf 7896044233139708969014) (lf 12282388627) (lf 12282388627)) (node (lf 52232238784527) (lf 1022420479841370138) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958091) (lf 8191201127926667378710) (lf 1958091) (lf 1958091))) (node (node (lf 14832607393) (lf 3457381) (lf 14832607393) (lf 14832607393)) (node (lf 3825655833) (lf 125358016593996) (lf 3825655833) (lf 3825655833)) (node (lf 121510330671253) (lf 1022424879901212728) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085497268139327664) (lf 7674701306558673305632) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2617548835) (lf 1144031961552699399) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672799) (lf 139652339056726) (lf 69823216672799) (lf 69823216672799)) (node (lf 121510733439131) (lf 6936768482219049484300) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643491687329514818043960) (lf 8560172056890246201400) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 548871) (lf 8389566525) (lf 8191327249606954909756) (lf 548871)) (node (lf 125905692565667) (lf 7527091324072197799966) (lf 125905692565667) (lf 125905692565667)) (node (lf 516145) (lf 131956697071716) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 5682272792713718054926) (lf 14832853205) (lf 14832853205))) (node (node (lf 10671480971) (lf 3227927) (lf 10671480971) (lf 10671480971)) (node (lf 130304812916909) (lf 136350985551916) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 1022401787740766228) (lf 1663051) (lf 1663051)) (node (lf 108202919607636519910162470) (lf 7010609506107596963860) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 5972893717) (lf 3375437) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447573) (lf 138550679928886) (lf 103916265447573) (lf 103916265447573)) (node (lf 8781650092016033906830) (lf 972865487086747680) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177933) (lf 7231844337501482516506) (lf 16175177933) (lf 16175177933))) (node (node (lf 52229017165839) (lf 3408241) (lf 52229017165839) (lf 52229017165839)) (node (lf 105016045559987) (lf 117661569302606) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610110882003) (lf 990895278759051324) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 8191210142822503530532) (lf 1859763) (lf 1859763)))) (node (node (node (lf 172037) (lf 1148555360443678910) (lf 8191345275000580702288) (lf 172037)) (node (lf 12282290339) (lf 117658348077086) (lf 12282290339) (lf 12282290339)) (node (lf 13624713411) (lf 9371981942711529554020) (lf 13624713411) (lf 13624713411)) (node (lf 69825364418639) (lf 7231817309306648477710) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1543675923) (lf 3178789) (lf 1543675923) (lf 1543675923)) (node (lf 12819193999) (lf 8043708256622689763380) (lf 12819193999) (lf 12819193999)) (node (lf 1679437) (lf 1044959918052671508) (lf 1679437) (lf 1679437)) (node (lf 132506789404901) (lf 6493974572352735019030) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12550660251) (lf 3490133) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730989123407855638) (lf 9298086856935755857978) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107586627) (lf 1022439172210409508) (lf 6107586627) (lf 6107586627)) (node (lf 16175194343) (lf 8117504225823265783834) (lf 16175194343) (lf 16175194343))) (node (node (lf 105014166282395) (lf 3391869) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504365) (lf 9298276019115222040654) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076770979996205891734) (lf 1022435875822960708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 7969822198936891752496) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1812045835) (lf 3227907) (lf 1812045835) (lf 1812045835)) (node (lf 3020251171) (lf 6862999537914772619308) (lf 3020251171) (lf 3020251171)) (node (lf 117111747289283) (lf 1022408384273760268) (lf 117111747289283) (lf 117111747289283)) (node (lf 1004422578034032798) (lf 6936804512115580141582) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 10182836929063844724740) (lf 3473717) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16107577516) (lf 119858847760436) (lf 16107577516) (lf 16107577516)) (node (lf 121509793800333) (lf 1022431474689376278) (lf 121509793800333) (lf 121509793800333)) (node (lf 909355) (lf 8117360108436166410262) (lf 909355) (lf 909355))) (node (node (lf 14832378011) (lf 3490139) (lf 14832378011) (lf 14832378011)) (node (lf 135802505322663) (lf 113263388508236) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972254741) (lf 1022420481317765168) (lf 48933972254741) (lf 48933972254741)) (node (lf 111225344864161882050265136) (lf 7674674284960909033504) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 122608365592727) (lf 1144014369366392839) (lf 122608365592727) (lf 122608365592727)) (node (lf 16980091053) (lf 9298185950421209350228) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 1044959922616074328) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 7969840217733447778360) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9887652990688889487364) (lf 3260685) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538393350181) (lf 8855355984270085161004) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503843527) (lf 1022401787338113038) (lf 15503843527) (lf 15503843527)) (node (lf 59930430971941) (lf 5903633724897170210836) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 84023517546408279848181766) (lf 3522881) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 9371864823832450269238) (lf 1482805) (lf 1482805)) (node (lf 100949364644899552838074382) (lf 1022431474957811738) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056395) (lf 8191210135125922136086) (lf 2056395) (lf 2056395))) (node (node (lf 14832607373) (lf 3408231) (lf 14832607373) (lf 14832607373)) (node (lf 8120639541) (lf 138552156323916) (lf 8120639541) (lf 8120639541)) (node (lf 990909030104334484) (lf 972878682836893752) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958515) (lf 8191237162221244547104) (lf 958515) (lf 958515))) (node (node (lf 12013838499) (lf 16107044871) (lf 12013838499) (lf 12013838499)) (node (lf 12819325087) (lf 9150621006130030886998) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 7969822179145682452492) (lf 120410684874907) (lf 120410684874907)) (node (lf 136904835801273) (lf 8560280143281303289912) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 286739) (lf 139104127525053) (lf 8560289152679581302844) (lf 286739)) (node (lf 125355869642914) (lf 8855274911780210950174) (lf 125355869642914) (lf 125355869642914)) (node (lf 499769) (lf 131956831289446) (lf 499769) (lf 499769)) (node (lf 139103053717709) (lf 6936651389728249266190) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 113260302033034) (lf 3162395) (lf 113260302033034) (lf 113260302033034)) (node (lf 8707709976289488486564) (lf 9372062976718496792620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107521091) (lf 1022413882368851988) (lf 6107521091) (lf 6107521091)) (node (lf 9076843046387410583718) (lf 8117450179329202356244) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1269787) (lf 3408207) (lf 1269787) (lf 1269787)) (node (lf 828761849185206420) (lf 9298194941127789690934) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1513254010252525584) (lf 1044959918857977888) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 15906676909) (lf 7674638252865355120666) (lf 15906676909) (lf 15906676909))) (node (node (lf 52228882915351) (lf 3391859) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399583387) (lf 9298140911126400680014) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441649815) (lf 1044938474623098940) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 6789194543922755797030) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 188423) (lf 8523849849) (lf 188423) (lf 188423)) (node (lf 126456052375714) (lf 9371927861033094037534) (lf 126456052375714) (lf 126456052375714)) (node (lf 14161633475) (lf 9372026979807314968678) (lf 14161633475) (lf 14161633475)) (node (lf 12913288357382309134366) (lf 6493974567954688507918) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 10403094675) (lf 3309861) (lf 10403094675) (lf 10403094675)) (node (lf 855780697633505422) (lf 9150512901047276126260) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 51132727140365) (lf 1022407285433204758) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712016103) (lf 7231844335302459260950) (lf 16712016103) (lf 16712016103))) (node (node (lf 12550627467) (lf 3490135) (lf 12550627467) (lf 12550627467)) (node (lf 101717107957927) (lf 119859250413626) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916739) (lf 846767996055027750) (lf 14295916739) (lf 14295916739)) (node (lf 17114718439) (lf 6789149504627947126816) (lf 17114718439) (lf 17114718439))) (node (node (lf 122606352326807) (lf 3506557) (lf 122606352326807) (lf 122606352326807)) (node (lf 8389107765) (lf 8412679184486756958292) (lf 8389107765) (lf 8389107765)) (node (lf 66526426882133) (lf 1022431477910601798) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800631) (lf 7305757426680649449520) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 11611234467) (lf 8043591158634331406380) (lf 11611234467) (lf 11611234467)) (node (lf 15369609413) (lf 846753702403866636) (lf 15369609413) (lf 15369609413)) (node (lf 9371950412022486253726) (lf 7010609502809062080526) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 10182981059645284720644) (lf 3424567) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3557187619) (lf 136351522422836) (lf 3557187619) (lf 3557187619)) (node (lf 8707800064226900869260) (lf 1022439171270885398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 109412288176133264657432618) (lf 7969822184643240591382) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12684845197) (lf 3342685) (lf 12684845197) (lf 12684845197)) (node (lf 9076653869361651925142) (lf 116561923440716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726246480931749908) (lf 1022431476434206768) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856689) (lf 8560118000500578123808) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8191210140627843104918) (lf 1035940071326973957) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341791) (lf 119861129461846) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961290) (lf 6493920523659648335884) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147497) (lf 7231979461982978293816) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 11610988683) (lf 3211535) (lf 11610988683) (lf 11610988683)) (node (lf 90671650296583557193433100) (lf 8486430109994477797420) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127008023109831) (lf 1022413881966198798) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280612) (lf 8559964871516177481748) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 118209782210711) (lf 3178821) (lf 118209782210711) (lf 118209782210711)) (node (lf 33538930286629) (lf 116560447045686) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858267791) (lf 1044959918455324698) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194661) (lf 7969930271034297679894) (lf 7584194661) (lf 7584194661))) (node (node (lf 990895282853200012) (lf 3211625) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 136351858475188) (lf 9150611993433217990732) (lf 136351858475188) (lf 136351858475188)) (node (lf 48934106587207) (lf 1044959920468590648) (lf 48934106587207) (lf 48934106587207)) (node (lf 811091) (lf 8560226086891635212320) (lf 811091) (lf 811091))) (node (node (lf 8338730055520019054755) (lf 16912449543) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325175) (lf 9372062999808240975958) (lf 17114325175) (lf 17114325175)) (node (lf 9224362949183415074970) (lf 8117414146134136815628) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1121531562716496056) (lf 8117423179721670639676) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1204363) (lf 1139548160517701820) (lf 8117504245614475083838) (lf 1204363)) (node (lf 1368103) (lf 9371864810638310735902) (lf 1368103) (lf 1368103)) (node (lf 3825606689) (lf 136355548954736) (lf 3825606689) (lf 3825606689)) (node (lf 1135028616763703500) (lf 7969669057857863204878) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 5435957263) (lf 3522847) (lf 5435957263) (lf 5435957263)) (node (lf 8707709976289488437388) (lf 9297978767246163886132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698520779) (lf 1022420479438716948) (lf 14698520779) (lf 14698520779)) (node (lf 66527500755045) (lf 6789095455934860443670) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 50031738707987) (lf 3178833) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638441930791) (lf 9372080996614564446262) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595533) (lf 846766896543399972) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007367613317292) (lf 6936804518712649908250) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 34636696838159) (lf 3539315) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227824150620029082) (lf 136353267253326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 118211661586583) (lf 1022431477373730878) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 8560118003799113007142) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 204807) (lf 1040505) (lf 204807) (lf 204807)) (node (lf 7046766631) (lf 136350046027806) (lf 7046766631) (lf 7046766631)) (node (lf 55531042021443) (lf 9372081032898448162936) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699612367) (lf 7231844330904412749838) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 12013723795) (lf 3309863) (lf 12013723795) (lf 12013723795)) (node (lf 1071961176731336846) (lf 116560312827956) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100344827939107644646129676) (lf 1022418280549646358) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117024664621465828) (lf 8191075027137100775446) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 120407194820755) (lf 3227993) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505339063) (lf 136351925076026) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134419) (lf 1022425978204897318) (lf 14430134419) (lf 14430134419)) (node (lf 2089199) (lf 7010555469509138186272) (lf 2089199) (lf 2089199))) (node (node (lf 87421577519247) (lf 3408255) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685107381) (lf 8412697198885266473044) (lf 12685107381) (lf 12685107381)) (node (lf 12691900403601495457816) (lf 1044959921408114758) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 113039213253971785714155574) (lf 8191201142220318539824) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 10403045515) (lf 3211529) (lf 10403045515) (lf 10403045515)) (node (lf 1532075) (lf 6863008545114027376684) (lf 1532075) (lf 1532075)) (node (lf 1630279) (lf 1022425976460066828) (lf 1630279) (lf 1630279)) (node (lf 811075) (lf 8191201123528620867598) (lf 811075) (lf 811075))) (node (node (lf 14295670933) (lf 3277113) (lf 14295670933) (lf 14295670933)) (node (lf 12148170915) (lf 9371972909123995729972) (lf 12148170915) (lf 12148170915)) (node (lf 1695823) (lf 1022408385213284378) (lf 1695823) (lf 1695823)) (node (lf 1941707) (lf 7231970436092025864214) (lf 1941707) (lf 1941707))) (node (node (lf 12684894357) (lf 3514795) (lf 12684894357) (lf 12684894357)) (node (lf 3825655861) (lf 9371909871923351961676) (lf 3825655861) (lf 3825655861)) (node (lf 121510330785989) (lf 1044959919931719728) (lf 121510330785989) (lf 121510330785989)) (node (lf 1085498367919587504) (lf 7969840204539308245024) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214846489) (lf 1144027563506122759) (lf 2214846489) (lf 2214846489)) (node (lf 8523341855) (lf 126458199326806) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825607806998102042) (lf 7231844329804901122060) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121032793) (lf 8191210153817619808312) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1171471) (lf 3326223) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307602444) (lf 116559775957036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1777863) (lf 1022421578547707918) (lf 1777863) (lf 1777863)) (node (lf 1062977070778040484) (lf 8191075026037589147668) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 117659959279767) (lf 3293509) (lf 117659959279767) (lf 117659959279767)) (node (lf 93089501971846011145191444) (lf 9298122883533751631926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609439694991) (lf 828750299010629664) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389501029) (lf 8191327228716233981974) (lf 8389501029) (lf 8389501029))) (node (node (lf 18144022454295) (lf 3342697) (lf 18144022454295) (lf 18144022454295)) (node (lf 1531963) (lf 9371981929517390020684) (lf 1531963) (lf 1531963)) (node (lf 48934106488855) (lf 882808887701962812) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 8560280130087163756576) (lf 2056439) (lf 2056439))) (node (node (lf 29140078370853) (lf 1144039658134208519) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228358201) (lf 131956025983066) (lf 4228358201) (lf 4228358201)) (node (lf 68725718605909) (lf 8191237151226128269324) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007707) (lf 8191237177614407335996) (lf 1007707) (lf 1007707)))))) (node (node (node (node (node (lf 286725) (lf 2056379) (lf 8191291220809935880252) (lf 286725)) (node (lf 88255274378863047984037892) (lf 9371720695450234617886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228325409) (lf 9372026973210245202010) (lf 4228325409) (lf 4228325409)) (node (lf 1567320846287667276) (lf 5903624714399380570126) (lf 1567320846287667276) (lf 1567320846287667276))) (node (node (lf 9961593089371192508422) (lf 3326229) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318390243469) (lf 125355869110316) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777873) (lf 1022438071222370318) (lf 1777873) (lf 1777873)) (node (lf 57731273252903) (lf 7969786154746709934100) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5972893719) (lf 3260743) (lf 5972893719) (lf 5972893719)) (node (lf 101716973740181) (lf 126456051843126) (lf 101716973740181) (lf 101716973740181)) (node (lf 8781587041621250719886) (lf 1022424878290599968) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315497005) (lf 6789122479731647971354) (lf 7315497005) (lf 7315497005))) (node (node (lf 34636831121431) (lf 3506539) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178124558541550600218) (lf 8486457150283939741774) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038939215151126) (lf 1022431477239513148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 7674692301558441803812) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597603) (lf 140204310257855) (lf 8117504248913009967172) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 8043735266125826129950) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4765294659) (lf 139654889193596) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451407) (lf 6493947546356924235790) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 5436088337) (lf 3326241) (lf 5436088337) (lf 5436088337)) (node (lf 12819243151) (lf 9371783757939645825076) (lf 12819243151) (lf 12819243151)) (node (lf 14698504387) (lf 1022435872601735188) (lf 14698504387) (lf 14698504387)) (node (lf 13282196222757368004648) (lf 8117261029244364079126) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10404369013426501148682) (lf 3375445) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 65425170161703) (lf 8043708259921224646714) (lf 65425170161703) (lf 65425170161703)) (node (lf 5839167571) (lf 1022431475628900388) (lf 5839167571) (lf 5839167571)) (node (lf 8523735143) (lf 8117414153830718210074) (lf 8523735143) (lf 8523735143))) (node (node (lf 86441664369572614550765582) (lf 3187075) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4094124085) (lf 9371972923417646891086) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061571270) (lf 1044959920871243838) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 8191210143922015158310) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9740061028098951397380) (lf 991345) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 7046832169) (lf 9298185920734395400222) (lf 7046832169) (lf 7046832169)) (node (lf 97926681115943859833552900) (lf 1022401787203895308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140202699579551) (lf 8560009904213916385294) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1220629) (lf 3375413) (lf 1220629) (lf 1220629)) (node (lf 7583703085) (lf 117659824472116) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323589) (lf 1022424877619511318) (lf 130306155323589) (lf 130306155323589)) (node (lf 909411) (lf 6936768487716607623190) (lf 909411) (lf 909411))) (node (node (lf 10805797013) (lf 3391835) (lf 10805797013) (lf 10805797013)) (node (lf 105015642841239) (lf 9371972912422530613306) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972369429) (lf 1044959919260631078) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584161841) (lf 8560081971703559094304) (lf 7584161841) (lf 7584161841))) (node (node (lf 122608365592731) (lf 11543085061) (lf 122608365592731) (lf 122608365592731)) (node (lf 12685058221) (lf 136353669906516) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 990910671921840216) (lf 16711885015) (lf 16711885015)) (node (lf 17114783975) (lf 7010609525898806263864) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1155085) (lf 3178765) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 9371783753541599313964) (lf 26941055131661) (lf 26941055131661)) (node (lf 12027736550504854511622) (lf 1044959917515800588) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1859747) (lf 8191327224318187470862) (lf 1859747) (lf 1859747))) (node (node (lf 84022336846697872777953286) (lf 3506491) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824099) (lf 102266795671606) (lf 12550824099) (lf 12550824099)) (node (lf 52232104501263) (lf 1022421579353014298) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958059) (lf 8560136009401529499670) (lf 1958059) (lf 1958059))) (node (node (lf 12684796045) (lf 3506533) (lf 12684796045) (lf 12684796045)) (node (lf 8120639543) (lf 126457528238156) (lf 8120639543) (lf 8120639543)) (node (lf 990910679573217476) (lf 1022431476971077688) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974965) (lf 8117423164328507850784) (lf 974965) (lf 974965))) (node (node (lf 87650737709102135901454371) (lf 15301640197) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819325111) (lf 8486529212276024311894) (lf 12819325111) (lf 12819325111)) (node (lf 121510733373595) (lf 7305703363693911605260) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456473) (lf 8560226100085774745656) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 155659) (lf 8389501021) (lf 8560262131081817030716) (lf 155659)) (node (lf 125906229436579) (lf 100066161770526) (lf 125906229436579) (lf 125906229436579)) (node (lf 516129) (lf 136354743648356) (lf 516129) (lf 516129)) (node (lf 139103053766861) (lf 5903633721598635327502) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 113810124955787) (lf 3277079) (lf 113810124955787) (lf 113810124955787)) (node (lf 130304007577741) (lf 138550008840236) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 1022405086275698708) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563297027211302) (lf 8191201126827155750932) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3825475609) (lf 3440973) (lf 3825475609) (lf 3825475609)) (node (lf 101716973625493) (lf 139650191573046) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 1022435873407041568) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 7674566195271317061658) (lf 16175177901) (lf 16175177901))) (node (node (lf 52231030448159) (lf 3441009) (lf 52231030448159) (lf 52231030448159)) (node (lf 105016045559963) (lf 8412679181188222074958) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311441748119) (lf 1022438074309378108) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 8560226089090658467876) (lf 1728691) (lf 1728691)))) (node (node (node (lf 303109) (lf 1148555360443547838) (lf 8560280156475442823248) (lf 303109)) (node (lf 15503515811) (lf 8412679154799943008286) (lf 15503515811) (lf 15503515811)) (node (lf 14161584323) (lf 9372026978707803340900) (lf 14161584323) (lf 14161584323)) (node (lf 52232641437727) (lf 7674539167076483022862) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1812111379) (lf 3195173) (lf 1812111379) (lf 1812111379)) (node (lf 12819161231) (lf 113261777895476) (lf 12819161231) (lf 12819161231)) (node (lf 51132458688525) (lf 1130531059751780372) (lf 51132458688525) (lf 51132458688525)) (node (lf 136904835916005) (lf 6789122477532624715798) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14698143899) (lf 3408215) (lf 14698143899) (lf 14698143899)) (node (lf 93696104703966975552176150) (lf 9371873833230728282170) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6107586579) (lf 1044959919126413348) (lf 6107586579) (lf 6107586579)) (node (lf 17114734831) (lf 8560226083593100328986) (lf 17114734831) (lf 17114734831))) (node (node (lf 122606352326811) (lf 3416479) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860085) (lf 9372081009808703979598) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076798002144061472918) (lf 1022438074846249028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 8560118009296671146032) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2885787659) (lf 3260675) (lf 2885787659) (lf 2885787659)) (node (lf 3959791659) (lf 7527082324569524437036) (lf 3959791659) (lf 3959791659)) (node (lf 125907840311491) (lf 1022413881831981068) (lf 125907840311491) (lf 125907840311491)) (node (lf 1144036915530088606) (lf 7010591488410552565774) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 10182981044251920580612) (lf 3522869) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466419) (lf 125356405981236) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 972859989528608790) (lf 130305886822541) (lf 130305886822541)) (node (lf 811083) (lf 8560081966206000955414) (lf 811083) (lf 811083))) (node (node (lf 10403094669) (lf 3539291) (lf 10403094669) (lf 10403094669)) (node (lf 135802505322647) (lf 8855365009061525962828) (lf 135802505322647) (lf 135802505322647)) (node (lf 64327672045637) (lf 1022421580829409328) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192074417) (lf 7969822190140798730272) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 122608365592719) (lf 12482723845) (lf 122608365592719) (lf 122608365592719)) (node (lf 1135011022429913260) (lf 9371972926716181774420) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 52233044189211) (lf 1022439175968505948) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577781943) (lf 8117414170323392626744) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9887797105876965343236) (lf 3293453) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941055082509) (lf 9371864818334892130348) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503909063) (lf 1022405085873045518) (lf 15503909063) (lf 15503909063)) (node (lf 57731139018789) (lf 6493929535256949604372) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 100615985488019) (lf 3547567) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638579221) (lf 113261912113206) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609573945547) (lf 1022435873004388378) (lf 122609573945547) (lf 122609573945547)) (node (lf 1663147) (lf 8117450180428713984022) (lf 1663147) (lf 1663147))) (node (node (lf 846764701211852940) (lf 3424615) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 94300641405253634983526424) (lf 139651667968076) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 990910679573102740) (lf 990893079735795768) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 974947) (lf 8117459193125526880288) (lf 974947) (lf 974947))) (node (node (lf 11476983971) (lf 16643981317) (lf 11476983971) (lf 11476983971)) (node (lf 17114325179) (lf 9298194958719975735382) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 8560117989505461846028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905708339416) (lf 7231979464182001549372) (lf 136905708339416) (lf 136905708339416))))) (node (node (node (node (lf 548883) (lf 139105000063196) (lf 8117450202418946539582) (lf 548883)) (node (lf 125356406513826) (lf 9371783745845017919518) (lf 125356406513826) (lf 125356406513826)) (node (lf 4094042145) (lf 136354877866086) (lf 4094042145) (lf 4094042145)) (node (lf 14832804045) (lf 7010438366023221690382) (lf 14832804045) (lf 14832804045))) (node (node (lf 1140973581) (lf 3277083) (lf 1140973581) (lf 1140973581)) (node (lf 8707655931444491223180) (lf 9372080991117006307372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107521035) (lf 828743701940862996) (lf 6107521035) (lf 6107521035)) (node (lf 9076870067985174806694) (lf 8560226080294565445652) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 50029859659795) (lf 3440975) (lf 50029859659795) (lf 50029859659795)) (node (lf 846776247694688404) (lf 9371981917422762115126) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12396716465226540220432) (lf 1022408385884373028) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16980484301) (lf 7969786158045244817434) (lf 16980484301) (lf 16980484301))) (node (node (lf 34636696870927) (lf 3424627) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015911276699) (lf 9371927887421373104206) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804250415255) (lf 1044959920737026108) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131093) (lf 8560081975002093977638) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 319495) (lf 8523849841) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 125354929586206) (lf 2751782949) (lf 2751782949)) (node (lf 8338874188302428700867) (lf 9372063008604333998182) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099727) (lf 6789122473134578204686) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 12013707411) (lf 3162407) (lf 12013707411) (lf 12013707411)) (node (lf 1071961176731369638) (lf 9298086853637220974644) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 51132458639373) (lf 1022408384944848918) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803301) (lf 7674566193072293806102) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14698111115) (lf 3539287) (lf 14698111115) (lf 14698111115)) (node (lf 101717107957911) (lf 125356808634426) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916691) (lf 1022420480646676518) (lf 14295916691) (lf 14295916691)) (node (lf 16040911055) (lf 7010510433512864399392) (lf 16040911055) (lf 16040911055))) (node (node (lf 105014166282383) (lf 3539325) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389107757) (lf 8855401042256591503444) (lf 8389107757) (lf 8389107757)) (node (lf 48934106603545) (lf 1022435875957178438) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798679) (lf 7674692308155511570480) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 10403029131) (lf 3547567) (lf 10403029131) (lf 10403029131)) (node (lf 12550774955) (lf 98967589650476) (lf 12550774955) (lf 12550774955)) (node (lf 15369674949) (lf 1022420478901846028) (lf 15369674949) (lf 15369674949)) (node (lf 1859683) (lf 7674692289463813898254) (lf 1859683) (lf 1859683))) (node (node (lf 12147925139) (lf 3473719) (lf 12147925139) (lf 12147925139)) (node (lf 3959873587) (lf 138550545711156) (lf 3959873587) (lf 3959873587)) (node (lf 8707854109071898132620) (lf 1044959918186889238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958125) (lf 8117396137233185439766) (lf 1958125) (lf 1958125))) (node (node (lf 14832328845) (lf 3162463) (lf 14832328845) (lf 14832328845)) (node (lf 9076626847213796245654) (lf 9298113888429124780108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510599237843) (lf 1022435874480783408) (lf 121510599237843) (lf 121510599237843)) (node (lf 132507057660081) (lf 7010609512704666730528) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8191210140627843104910) (lf 1144026463994478597) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341883) (lf 8855419057754612645974) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357961242) (lf 7674512144379207122956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440295513) (lf 7305766438277950718008) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 13758472331) (lf 3244303) (lf 13758472331) (lf 13758472331)) (node (lf 90673421238059478307651620) (lf 9298086849239174463532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575865442498) (lf 1022418280012775438) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 107598678076771388835266596) (lf 6493947549655459119124) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 100066162565266) (lf 3195205) (lf 100066162565266) (lf 100066162565266)) (node (lf 33538930286613) (lf 9371900852629469298742) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609573945487) (lf 1022407286104293408) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389533805) (lf 8117504223624242528278) (lf 8389533805) (lf 8389533805))) (node (node (lf 990895282450497676) (lf 3228009) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 136351858475188) (lf 9371972922318135263308) (lf 136351858475188) (lf 136351858475188)) (node (lf 52232775721031) (lf 1130531062167699512) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 8117540257918819696672) (lf 811059) (lf 811059))) (node (node (lf 1351717) (lf 17046683653) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 9372081014206750490710) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956382669815962) (lf 8560136003903971360780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136904768684216) (lf 8191210156016643063868) (lf 136904768684216) (lf 136904768684216))))) (node (node (node (node (lf 1335435) (lf 1139548160517701820) (lf 8191291221909447508030) (lf 1335435)) (node (lf 30239321546787) (lf 7896134291938117009438) (lf 30239321546787) (lf 30239321546787)) (node (lf 466993) (lf 138554572243056) (lf 466993) (lf 466993)) (node (lf 1826911) (lf 8117243010447808053262) (lf 1826911) (lf 1826911))) (node (node (lf 2214731789) (lf 3178785) (lf 2214731789) (lf 2214731789)) (node (lf 12819243179) (lf 9371765743541136310324) (lf 12819243179) (lf 12819243179)) (node (lf 13758980235) (lf 1022421578950361108) (lf 13758980235) (lf 13758980235)) (node (lf 57731273498665) (lf 6936669408524805292054) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 50031738707979) (lf 3211601) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638441930775) (lf 112162668904506) (lf 34638441930775) (lf 34638441930775)) (node (lf 16174948559) (lf 1022420480512458788) (lf 16174948559) (lf 16174948559)) (node (lf 1957999) (lf 7010591495007622332442) (lf 1957999) (lf 1957999))) (node (node (lf 52228882882575) (lf 3252619) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224227824150619963546) (lf 138552290541646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804653068487) (lf 972881979761164350) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566517) (lf 7010609516003201613862) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 204805) (lf 1040497) (lf 204805) (lf 204805)) (node (lf 3288670245) (lf 138549069316126) (lf 3288670245) (lf 3288670245)) (node (lf 55531042086981) (lf 138001326563388) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245034143) (lf 7674566188674247294990) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 14161207443) (lf 3326247) (lf 14161207443) (lf 14161207443)) (node (lf 1071961176328683662) (lf 8412670159695316156468) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912724082885) (lf 846759199962005526) (lf 114912724082885) (lf 114912724082885)) (node (lf 893027) (lf 8560009908611962896406) (lf 893027) (lf 893027))) (node (node (lf 102815008776331) (lf 3277145) (lf 102815008776331) (lf 102815008776331)) (node (lf 101717107859607) (lf 138550948364346) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569923) (lf 1022431475763118118) (lf 14698569923) (lf 14698569923)) (node (lf 1958095) (lf 7305703374689027883040) (lf 1958095) (lf 1958095))) (node (node (lf 105014032031895) (lf 3441023) (lf 105014032031895) (lf 105014032031895)) (node (lf 139100906021045) (lf 9298140914424935563348) (lf 139100906021045) (lf 139100906021045)) (node (lf 1549304248486510616) (lf 1022435876628267088) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 17114800375) (lf 8560136023695180660784) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 13624270987) (lf 3227913) (lf 13624270987) (lf 13624270987)) (node (lf 1400971) (lf 100067101294636) (lf 1400971) (lf 1400971)) (node (lf 56630687948871) (lf 1022431474018287628) (lf 56630687948871) (lf 56630687948871)) (node (lf 811043) (lf 8191210130727875624974) (lf 811043) (lf 811043))) (node (node (lf 116560313360530) (lf 3359035) (lf 116560313360530) (lf 116560313360530)) (node (lf 12148170899) (lf 9372026952319524274228) (lf 12148170899) (lf 12148170899)) (node (lf 52232238784583) (lf 1022413882771505178) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941675) (lf 7674692293861860409366) (lf 1941675) (lf 1941675))) (node (node (lf 14832378005) (lf 3375461) (lf 14832378005) (lf 14832378005)) (node (lf 31339772813353) (lf 119860458373196) (lf 31339772813353) (lf 31339772813353)) (node (lf 117112149942421) (lf 846777891659677752) (lf 117112149942421) (lf 117112149942421)) (node (lf 8892402629997261095088) (lf 8117414157129253093408) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214846481) (lf 14227767301) (lf 2214846481) (lf 2214846481)) (node (lf 34638576148511) (lf 131955757547606) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610379350227) (lf 8191075021639542636556) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121032761) (lf 8560145035292481929272) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 43432789811215) (lf 3178773) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318390292645) (lf 9371900847131911159852) (lf 97318390292645) (lf 97318390292645)) (node (lf 1908935) (lf 1022424877082640398) (lf 1908935) (lf 1908935)) (node (lf 1044961022799544484) (lf 6936768486617095995412) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 963870386419851410) (lf 3342661) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 93091568025198314593337380) (lf 9371909859828724056118) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609439662223) (lf 1022418281220735008) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693645) (lf 8191345243114743496726) (lf 7315693645) (lf 7315693645))) (node (node (lf 18144022454287) (lf 3359083) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638710399003) (lf 9372026965513663807564) (lf 34638710399003) (lf 34638710399003)) (node (lf 65426915254295) (lf 1022424880169648188) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023651) (lf 8560289137286418513952) (lf 2023651) (lf 2023651))) (node (node (lf 55528357437477) (lf 1144040757645852679) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228358193) (lf 136354072559706) (lf 4228358193) (lf 4228358193)) (node (lf 68725718605901) (lf 8191291194421656813580) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007675) (lf 8560172059089269456956) (lf 1007675) (lf 1007675)))))) (node (node (node (node (node (lf 548869) (lf 2072701) (lf 8560226102284798001212) (lf 548869)) (node (lf 88255274414891845003001860) (lf 98966650126366) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516153) (lf 9372081016405773746266) (lf 516153) (lf 516153)) (node (lf 121510733455565) (lf 6493920524759159963662) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 9961593097067841052678) (lf 3162391) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 130304007577765) (lf 126455380754476) (lf 130304007577765) (lf 130304007577765)) (node (lf 1908945) (lf 1044959917650018318) (lf 1908945) (lf 1908945)) (node (lf 108203214782563847118798918) (lf 7969822183543728963604) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214797333) (lf 3293511) (lf 2214797333) (lf 2214797333)) (node (lf 99517816152213) (lf 131953610063926) (lf 99517816152213) (lf 99517816152213)) (node (lf 8781650092566125297806) (lf 1022425977802244128) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177957) (lf 6936696432321592819738) (lf 16175177957) (lf 16175177957))) (node (node (lf 52229017165847) (lf 3539307) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178115550791936065562) (lf 9298113889528636407886) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103367511432038939215052822) (lf 972880880249536572) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056371) (lf 8117414159328276348964) (lf 2056371) (lf 2056371)))) (node (node (node (lf 106663500726410) (lf 140203773386943) (lf 8191291225207982391364) (lf 106663500726410)) (node (lf 10847144912192706764806) (lf 116558836432926) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 97322144410151951708749891) (lf 9150621013826612281444) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 52232909873183) (lf 6936669404126758780942) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 5436219409) (lf 3359011) (lf 5436219409) (lf 5436219409)) (node (lf 16040583345) (lf 112162266251316) (lf 16040583345) (lf 16040583345)) (node (lf 14698504331) (lf 1022438071625023508) (lf 14698504331) (lf 14698504331)) (node (lf 13282196226605860044840) (lf 8191048005539336503318) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10671579283) (lf 3424597) (lf 10671579283) (lf 10671579283)) (node (lf 93694038668630720082395158) (lf 113262180548666) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6107603027) (lf 1022435873675477028) (lf 6107603027) (lf 6107603027)) (node (lf 7449927759) (lf 7674701303260138422298) (lf 7449927759) (lf 7449927759))) (node (node (lf 88521357615255) (lf 3219847) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094124077) (lf 9298194954321929224270) (lf 4094124077) (lf 4094124077)) (node (lf 8191327264458147414166) (lf 1022425980218163268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523817079) (lf 6936804530807277813808) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1138699) (lf 3162371) (lf 1138699) (lf 1138699)) (node (lf 7046897705) (lf 9371972897029367824414) (lf 7046897705) (lf 7046897705)) (node (lf 11953940565911115702276) (lf 1022405085738827788) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 140202699514015) (lf 6936768483318561112078) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 46732801122323) (lf 3391797) (lf 46732801122323) (lf 46732801122323)) (node (lf 7583703057) (lf 8855401024664405458996) (lf 7583703057) (lf 7583703057)) (node (lf 114912724033677) (lf 882787998591647766) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007727) (lf 7674638250666331865110) (lf 1007727) (lf 1007727))) (node (node (lf 10805797005) (lf 3440987) (lf 10805797005) (lf 10805797005)) (node (lf 100617327796375) (lf 9372026955618059157562) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133264076869) (lf 1022418282294476848) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129454063665) (lf 6936804522011184791584) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 105014031999119) (lf 12080021509) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100905971885) (lf 138552693194836) (lf 139100905971885) (lf 139100905971885)) (node (lf 16711885013) (lf 1022438076188426328) (lf 16711885013) (lf 16711885013)) (node (lf 17114783959) (lf 7231970454783723536440) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 42334217674763) (lf 3195149) (lf 42334217674763) (lf 42334217674763)) (node (lf 24741897609229) (lf 7822338316140471222316) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430036163) (lf 1022398488803180558) (lf 14430036163) (lf 14430036163)) (node (lf 1876069) (lf 8191345238716696985614) (lf 1876069) (lf 1876069))) (node (node (lf 84023517438318590189256710) (lf 3522875) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 9297996782744185028662) (lf 12550824083) (lf 12550824083)) (node (lf 100949364644900102929465414) (lf 1022424877887946778) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859787) (lf 7674701301061115166742) (lf 1859787) (lf 1859787))) (node (node (lf 14832279693) (lf 3539301) (lf 14832279693) (lf 14832279693)) (node (lf 3825639465) (lf 131955086458956) (lf 3825639465) (lf 3825639465)) (node (lf 990910679573217428) (lf 972878681226281016) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 958563) (lf 8191210140623480274976) (lf 958563) (lf 958563))) (node (node (lf 11208532131) (lf 15435874309) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309471) (lf 9150611998930776129622) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245066907) (lf 7674638245168773726220) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775456441) (lf 8117540271112959230008) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 286731) (lf 8389369917) (lf 8191345264005464424508) (lf 286731)) (node (lf 125906229502117) (lf 9371765731446508404766) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094107697) (lf 138553766936676) (lf 4094107697) (lf 4094107697)) (node (lf 14832853197) (lf 6493929531958414721038) (lf 14832853197) (lf 14832853197))) (node (node (lf 13892706443) (lf 3293463) (lf 13892706443) (lf 13892706443)) (node (lf 130304812884109) (lf 139649520484396) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107537483) (lf 1022407285298987028) (lf 6107537483) (lf 6107537483)) (node (lf 9076870068535266394310) (lf 8191210134026410508308) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5972959257) (lf 3457357) (lf 5972959257) (lf 5972959257)) (node (lf 846777897163571364) (lf 8486529194683838267446) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 62127843434573) (lf 1022438072430329888) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484325) (lf 8117288053041151606810) (lf 16980484325) (lf 16980484325))) (node (node (lf 17044242358287) (lf 3482023) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399648939) (lf 9371909873022863589454) (lf 103916399648939) (lf 103916399648939)) (node (lf 135804653084887) (lf 999902478013808700) (lf 135804653084887) (lf 135804653084887)) (node (lf 1126035161941164210) (lf 8191345250811324891172) (lf 1126035161941164210) (lf 1126035161941164210)))) (node (node (node (lf 565253) (lf 1148555359906676926) (lf 8560289170271767347292) (lf 565253)) (node (lf 127005875298467) (lf 9371909846634584522782) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624729795) (lf 9372063007504822370404) (lf 13624729795) (lf 13624729795)) (node (lf 69825364418591) (lf 8117261024846317568014) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1812127763) (lf 3227941) (lf 1812127763) (lf 1812127763)) (node (lf 16040386703) (lf 8412643138097551884340) (lf 16040386703) (lf 16040386703)) (node (lf 51132727140421) (lf 1022401787874983958) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803303) (lf 6936696430122569564182) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12550627475) (lf 3424599) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730988573316399126) (lf 116560715481146) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430150867) (lf 1022413883576811558) (lf 14430150867) (lf 14430150867)) (node (lf 16175194319) (lf 8191345245313766752282) (lf 16175194319) (lf 16175194319))) (node (node (lf 88521357582479) (lf 3441021) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860077) (lf 8043744303011894837332) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076798001593970114710) (lf 1022439174357893188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800679) (lf 7010609521500759752752) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1812062219) (lf 3326211) (lf 1812062219) (lf 1812062219)) (node (lf 3020251147) (lf 7600869300864496861228) (lf 3020251147) (lf 3020251147)) (node (lf 125908377182403) (lf 828739303894351884) (lf 125908377182403) (lf 125908377182403)) (node (lf 1144036915530023070) (lf 7969822180245194080270) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 83418980840614172431630340) (lf 3359031) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3691421747) (lf 126455917625396) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1022435872735952918) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811051) (lf 6936804516513626652694) (lf 811051) (lf 811051))) (node (node (lf 12684845205) (lf 3244381) (lf 12684845205) (lf 12684845205)) (node (lf 135801968320663) (lf 9371873843126332932172) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995510293) (lf 1022424879364341808) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507191877809) (lf 8117396142730743578656) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7010483411371519295630) (lf 13690830853) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564735) (lf 9372062998708729348180) (lf 1564735) (lf 1564735)) (node (lf 51133398278171) (lf 1044959922884509788) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577650871) (lf 8191201146618365050936) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 9887797121270128132100) (lf 3326221) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538393350157) (lf 113261241024556) (lf 33538393350157) (lf 33538393350157)) (node (lf 118211393151171) (lf 1022407284896333838) (lf 118211393151171) (lf 118211393151171)) (node (lf 64328208785445) (lf 7969669061156398088212) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 118208171532435) (lf 3359043) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538661834773) (lf 9371873831031705026614) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858300559) (lf 1022438072027676698) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023323630321834) (lf 8191237156723686408214) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 990879889287708812) (lf 3457383) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 136901614297269) (lf 8486529206778466173004) (lf 136901614297269) (lf 136901614297269)) (node (lf 1761367) (lf 1022438074040942648) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 8117504229121800667168) (lf 974931) (lf 974931))) (node (node (lf 12013854883) (lf 16643981319) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866527) (lf 9150666042126304673878) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224371956933029675162) (lf 7010609501709550452748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905708339384) (lf 7674701321951836094524) (lf 136905708339384) (lf 136905708339384))))) (node (node (node (node (lf 548899) (lf 139105000063164) (lf 8191237178713918963774) (lf 548899)) (node (lf 1026919682631049378) (lf 112160789856286) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 499761) (lf 138553901154406) (lf 499761) (lf 499761)) (node (lf 16980353237) (lf 7231799294908138962958) (lf 16980353237) (lf 16980353237))) (node (node (lf 2214731791) (lf 3408159) (lf 2214731791) (lf 2214731791)) (node (lf 8707709976289488486540) (lf 6863008549512073887796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893214411) (lf 1022418280415428628) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 5903651740395191353366) (lf 1908841) (lf 1908841))) (node (node (lf 50029859659787) (lf 3457359) (lf 50029859659787) (lf 50029859659787)) (node (lf 846777897163456660) (lf 9372026953419035902006) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1513271052884099088) (lf 1022413883442593828) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980484269) (lf 8117360110635189665818) (lf 16980484269) (lf 16980484269))) (node (node (lf 52228882915343) (lf 3473779) (lf 52228882915343) (lf 52228882915343)) (node (lf 105015911211163) (lf 125358150811726) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976631495) (lf 1022424880303865918) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 6936804525309719674918) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 581639) (lf 1040509) (lf 581639) (lf 581639)) (node (lf 3288670247) (lf 126454441230366) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 9372081023002843512934) (lf 1613893) (lf 1613893)) (node (lf 140202699612375) (lf 6936696425724523053070) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 14161191059) (lf 3211559) (lf 14161191059) (lf 14161191059)) (node (lf 1071953479747289230) (lf 9371873829932193398836) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 59929625468941) (lf 1022413882503069718) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712016101) (lf 7969714098252183502870) (lf 16712016101) (lf 16712016101))) (node (node (lf 14698373275) (lf 3178841) (lf 14698373275) (lf 14698373275)) (node (lf 105015777091751) (lf 126456320278586) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698602707) (lf 1022421580158320678) (lf 14698602707) (lf 14698602707)) (node (lf 1958119) (lf 6789194540624220913696) (lf 1958119) (lf 1958119))) (node (node (lf 122606352326799) (lf 3359103) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570810925) (lf 9371909876321398472788) (lf 68723570810925) (lf 68723570810925)) (node (lf 1549304248486510676) (lf 1022438074980466758) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 7986798647) (lf 7969840213335401267248) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 8855247897879028072492) (lf 11611234443) (lf 11611234443)) (node (lf 125908377247941) (lf 1022421578413490188) (lf 125908377247941) (lf 125908377247941)) (node (lf 827491) (lf 7969840194643703595022) (lf 827491) (lf 827491))) (node (node (lf 14295408787) (lf 3522871) (lf 14295408787) (lf 14295408787)) (node (lf 12282405043) (lf 139650057355316) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 1022405086678351898) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941731) (lf 8560117995003019984918) (lf 1941731) (lf 1941731))) (node (node (lf 14832607387) (lf 3244383) (lf 14832607387) (lf 14832607387)) (node (lf 9076653868811560468630) (lf 9371900864724097204300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307530437) (lf 1022438073504071728) (lf 119311307530437) (lf 119311307530437)) (node (lf 132506789224625) (lf 7231970441589584003104) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8191210140077751713934) (lf 1144026463994478599) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 9371927891819419615318) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608357357895706) (lf 6493929530858903093260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440295481) (lf 7969849224932702535736) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13758734477) (lf 3260687) (lf 13758734477) (lf 13758734477)) (node (lf 90673421238059478307651596) (lf 9371873825534146887724) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630405) (lf 846754801915494414) (lf 1630405) (lf 1630405)) (node (lf 130307766132901) (lf 6493974571253223391252) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 117658348609682) (lf 3227973) (lf 117658348609682) (lf 117658348609682)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405666967695) (lf 1022408385615937568) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194637) (lf 8191291199919214952470) (lf 7584194637) (lf 7584194637))) (node (node (lf 990895282853150860) (lf 3260777) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 16644513974) (lf 8855473095452583051340) (lf 16644513974) (lf 16644513974)) (node (lf 65427317923927) (lf 855787289937690684) (lf 65427317923927) (lf 65427317923927)) (node (lf 679987) (lf 8191327234213792120864) (lf 679987) (lf 679987))) (node (node (lf 29140078338083) (lf 17046683655) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114325151) (lf 125358956118106) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 8117423153333391573004) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 7674728343549600366652) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597579) (lf 2089087) (lf 8191327250706466537534) (lf 1597579)) (node (lf 56628540153895) (lf 8043708244528061857822) (lf 56628540153895) (lf 56628540153895)) (node (lf 466977) (lf 139654083887216) (lf 466977) (lf 466977)) (node (lf 52232909938767) (lf 8191029986742780477454) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 3288473613) (lf 3211553) (lf 3288473613) (lf 3288473613)) (node (lf 11879669903) (lf 7600896326860307644468) (lf 11879669903) (lf 11879669903)) (node (lf 13893198019) (lf 1022424877485293588) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642343) (lf 7010456384819777716246) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10404224882845061103626) (lf 3244369) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 65425170178103) (lf 8855355991966666555450) (lf 65425170178103) (lf 65425170178103)) (node (lf 16174948557) (lf 1022421580024102948) (lf 16174948557) (lf 16174948557)) (node (lf 7584211047) (lf 8560117997202043240474) (lf 7584211047) (lf 7584211047))) (node (node (lf 52231030431767) (lf 3309943) (lf 52231030431767) (lf 52231030431767)) (node (lf 9224218816401005428890) (lf 139651802185806) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976533143) (lf 1022435875420307518) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564565) (lf 8117414160427787976742) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 204817) (lf 8389599345) (lf 204817) (lf 204817)) (node (lf 3825541157) (lf 139648580960286) (lf 3825541157) (lf 3825541157)) (node (lf 11953868503918561476612) (lf 1022395190134030348) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 140202699612319) (lf 7969714093854136991758) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 12013756563) (lf 3375405) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 8855392017465150701620) (lf 1450033) (lf 1450033)) (node (lf 121510062301387) (lf 1022420479572934678) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007725) (lf 8117306065240637866006) (lf 1007725) (lf 1007725))) (node (node (lf 120407194820747) (lf 3293529) (lf 120407194820747) (lf 120407194820747)) (node (lf 135802102669479) (lf 139650460008506) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569875) (lf 1022435873809694758) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 7674638256163890004000) (lf 1974385) (lf 1974385))) (node (node (lf 122606218076311) (lf 3473791) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685107373) (lf 125358553464916) (lf 12685107373) (lf 12685107373)) (node (lf 1549304248486494232) (lf 1022438075651555408) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 16712130791) (lf 8191210149419573297200) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11476885643) (lf 3260681) (lf 11476885643) (lf 11476885643)) (node (lf 12550758563) (lf 9371765739143089799212) (lf 12550758563) (lf 12550758563)) (node (lf 12027664488512300269574) (lf 1022435872064864268) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876195) (lf 8191237152325639897102) (lf 1876195) (lf 1876195))) (node (node (lf 1237015) (lf 3391803) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 9372062981116543303732) (lf 12550856883) (lf 12550856883)) (node (lf 44535523106831) (lf 828747000475746330) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958115) (lf 7969840199041750106134) (lf 1958115) (lf 1958115))) (node (node (lf 12684894349) (lf 3391845) (lf 12684894349) (lf 12684894349)) (node (lf 66524279136309) (lf 9298140910026889052236) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510599237781) (lf 1022420481854636088) (lf 121510599237781) (lf 121510599237781)) (node (lf 1085498367919390896) (lf 8191201133424225517600) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1297054836638023696) (lf 14227767303) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216705591) (lf 136353804124246) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610379350219) (lf 6936714439023520940044) (lf 122610379350219) (lf 122610379350219)) (node (lf 8120901689) (lf 8117450199120411656248) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 43432789794827) (lf 3195157) (lf 43432789794827) (lf 43432789794827)) (node (lf 103915728511147) (lf 117659287601196) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712325) (lf 1022425976594284558) (lf 1712325) (lf 1712325)) (node (lf 1062975421309026468) (lf 7231916391796985692180) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1677910037) (lf 3162439) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593337364) (lf 119858981978166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131406606491791) (lf 846764697520144416) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315693613) (lf 8560280124589605617686) (lf 7315693613) (lf 7315693613))) (node (node (lf 34636831121435) (lf 3391851) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064487979) (lf 9372062994310682837068) (lf 33539064487979) (lf 33539064487979)) (node (lf 65427317907527) (lf 891816086956720188) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023635) (lf 7010591500505180471332) (lf 2023635) (lf 2023635))) (node (node (lf 55528894308389) (lf 1144052852273938439) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228358177) (lf 138553095848026) (lf 4228358177) (lf 4228358177)) (node (lf 68725718556749) (lf 8560226075896518934540) (lf 68725718556749) (lf 68725718556749)) (node (lf 2072827) (lf 8117459208518689669180) (lf 2072827) (lf 2072827)))))))
set_option maxRecDepth 524288 in
private def p38328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x263c48b51a9840246a28d7c2d105f946b6174878ea35714c42b551a98dfe195c3d083b1059e0d6c33991a785fa258e4b1898f1195469612683a7222d468e4b089a311814686167835b065141be8378778a33f0b5c1b78312a33b08d46a25177a2ee01128cdc29f054a0e828ccc72d1055465e3958690a32b191487e51938cbe1ad433c51918b8616928c7c98f12c546361f88b0c810b00c404240878062021a42ec99d10ba01128c5c5172287450c022514f808a453c101518992c2268c4d75187906e28fa8c2c937110f26944434993935a264c3bc518383be45568aa888aa30300bc2a585bf019a45fe49c887f934e21fa8bec837179145ee60085fd16d945e652c83ad14c945de8a9885aa2eb2ee42ff8b5ca2e717f42fd8b52a2e302ac073516f88ba30628b6d16d173e187c5f1516d8c4218945c5516b980245a65c8862b17a5459e5ff8b6b0bf22f1a433cc2517fe18845f04125824a219a8b2c3d11635458e3d787b716352a6e16882d5153545864d188d2a2bf186c0bb515d8f4226564d189950ef1231e4d688c69277267449d515b913a21c64d28870a2b3077c8abc93b22ab26744504ae787aa0f64573491d923a454e4d388668dc31dec37086b90eb2454624287ec971b18843128b8ca29f22b442d514d906e30428a5c8df11a145262df885f808a217c49e5143a28621728a3c10f0b7e14648a2c93b2287267448f48af933a22ba4a5c7b10c4214a42ea894b12b623944e083850d96208a8a0c24d075e0e1289fc2c9227b1cc415c513b870a44a42ed513986ae44de05c80f6a237200c2f885ef0dc6446a89ad1130be61bbc29f853d2267095c1298026a26310c42148564a25f04ac822c3bf208944b617382e521814336400873b219944ae3fd82d50232414c2ea912991ce23b44a6512790021f14399882aa2231ee488850a79006429a892c7ff0c2e205287fd0ff105524be4d1892e92ff1c8c28786d312fe139a891c8ed11cd25be4c7896ea1571ff41ef90aaa2431ff416a83dd0701447e239868ea23b41a44d4511b8efe20c288cc6d90daa0fd481851178ffa0f4485550778ffa0f4c08c911507061b4483b511587a640f2346c6590d19444e37387890be54446071832e8d0f1174343510f8896009a886c709102d442e24d85310c0e17ca884c80520720e7c81d82e505ce4312883c1df023e2274449c9a51125441642f8044a0732014376825f04c240e24bfc97f135a244a881c5290b09215e42b88bea2031c2c3ac50ff8f020e624c1c9830da543f63968828a1f71c3487cc4a121a9430e39882b4935720143c682e505ce430c2fa485190a226aa87bc25b0ddd43d6402825b07da1cec4188781074143ce24b90f18122141a877c12b21b943ae38c90eaa1db09541df90eb80ee0a5a4a1c9b9128543a6239858ea1cf185c40c50e58786201438a86191035438e396882ea1c31cbc84650df817203f286ec80505be0f9c1cd50db8a6614d401350d9900a0fbc41850d7900a050485d45ad8f9e03cc1ab45a78b5a1dfc2d350d58e5e1bba869c4a3093e009a868c4730f961a54156850aa173125c85c50cf8f8e20a2866c3ed1055432e1f9882a92fb215c4be86d290a7214c4a550c980ee0a62863c9ad1289431625390c3894a009a860c49d0932009a833d067128942fe4b689bca17b198c3328026a17714dc31c85f4921f263c48750b98e32423285bc5270bf2174a85ac65f0e1e19ea859c80502560e82858c09104b60fac15c50af8f9e03cc1a9496d934625b2820d0410da51a3622e868c926325bc4c78930a15b1b4c4a4898f130542ae16a8380a15314dc3e7863901e616ba853c609102942964a189b91351428e39b8232a14302c406e509f8e6e41f242fc98910bd42760f38214a1370ce41b8509990fe04964d3889e824714dc2f740b7824a003409140b5816e02d43c7509785b20e6284ac0f50f9e03da849c25d0ddd40ce16b83528b1f1f34819458b8b16163c3c7509183ce084a27cc4f9211f11dc23c84ce89f313e4217508d900a0954377508b8e760fe2844c5e90ddd421e12887190b3b126c37745978b3a165c3c74f738e8a1d247b9508585120b2a841c66110021f143c75081862a0dc283fc15902be0c52456c9a7115941f60f38232800300440048001008a117c42c88ff934a23fa83dc7f720f2175c1c189430ed6215c4d48810a0f31fdc46e88e510ae214c4d4894b0baa175c3b486c1102141de3bb85d8a0eb1ffc3878816a0e71fe43d983e3104541c683888111352215c46e899107021b3c3bc50718d7a1b0c3bc838120df26544d188e0a0db1cf4285506b827604fc013506993722372833c851137540de81b85f49fdb3fb46f784b11fdd411e32b87a10dfe411a832c2d90629418e0e982a503a1418632f8678a0bf222c4ce8874a0bb1f3c3c7505b83ea0afc13a5059857e09da82bc803093617ca475c0db02e120763ff87151039215642a88eaa0ab12043f6505382320e22828c0e30345413e40185370c6a12842f6504d900614dc31a84a10be9412e32f84570cfd41264dd88df935a237a823c2010ce9411612a839ca08721c44d2891aa08326b44bf503f8ff6149c2fd85d2a07b1fec08c8384936f26e44db503b8be61e341cf50398be640de29e90358a7e009a819c6610e6e08c434a442f885e11d2818c7c91061) (ReplayFast.packedGroup 6 0x44d621e9134a4731fbc91bc4890fe148d612a839ea4670eec1cf523190b622ec110522f84762172916c25b073148ae85285d6a4530f844739208a44f080482952258a5e115c30a8564a1971bf486551358bf244d44ba52239376431c4ba50a5a14a2042910c7031021487e38a8814a43b016c049521b8e7648663de88288c0f181c90bc5310bd9485639d90cea42719c4908c55123af24ac4b2460d8e2a183440a51cd922e25228e5c739219d46c638a86131029207630c881ca3371c548cac6191029462e29485fd22e3123c2e951478dc620a28a0c527227712442e951358aa2249c4a3512b817203d287fc48f0bad434629b85eca19710f433850c98df6204285bc7bd20e31ce441445038dc6140a4bac48f12e9414e3d091caa0771cd48685037806e462a4dcc803226926b63fe913a92ff12344bf49a78fee41c24d2c3dd2255252e3fe894a9347200c81b46798cbe19e24d0c0a5228d1a1e3da8686933f200487f499d900a40ea4cdc7fd20a526663bf91cc932f200c8eb4991900246c24c7c80121952626402919a930f00cc8b84985900246524c1c7fd228125de38c90c892eb1fec85b468b8cb21a2a1c2c7fd070919c632b8670819700ac0654205805a0812103c02d040d080e0168202888b00bc2224441805e110221fc02f087d110e017844280df00a4037406b805201aa036c02900d901c6014807081d300cc07440e78066039a075c03301d5039601980e4819f00ac067408180620202041c031010502260188088844700d41114225806a0892110c035044108a601a822881a700ac0694447805e111a113c035044d034601580d0819b00ac0664461806e1182231c03708c5117e01b845e88cb00dc23246898cb21a224afc9ad12bd23be4dc88ee90c726e44314861937221824b4c9b912d1233e4dc88ce909b262442648f9931223e2458c989116121ae4c4886a92b726244bb4877931221da490c989124124164c48904909726744254903933a25d247bc99d11ed22e64ce88b8911726744454881933a2202476c99d1205235e47688d6919b23b4466489b91da226a213c95b084d24ce4ad89329257256c495491192b6244244cc95b113125ee4c7898283cb268c0f2496193462682464c9a31191249e4d1892692a7268c4b048e991d2254a47ec8e911f92566474897a928323a44a0492391d2248a484c8e912111eee4ac87ba92f325644bc48bb92b222ea459c959116521264d3884891eb269c47a4847934a211a4aac9a512a922d64d288b48f77267c3dd477993361de24c0c9990ef123c64cb877891df26443bc46d3930e1b4a454c9850da5229e4c086d2884f23c4213486391de109a0f2c8a903c9218645381e4808b218c022485b90c2011242cc85b0089213e42c80448033213c00c484d909a0062425c84b003121264248018a41f10f437e879f0976019414c920d83ea19d2473c8e711da482e4e18822a41318a41f0811907061ddc3fc83850da21dc43658823128b26ec4d689450bb50e063fe838087131ff41c443838ffa0e0a1c3c7fd070d20463fb881090471fe441145d78ff6175a2edc7fb0bb5174e3fd85d28bab1fec2ea45d98ff61762339c6570ce519d632b8674a3bf198c8ef51c39002470a8ccc8012331465e3309196a3b3146c8ec51d38e16474a876c71921d941164029044a25f2014897513f84a244fa871c80121c544363ff910ca1fb200487e50cf9002433a873c7ff21cd42c639e90b0a177200c85d41239006048a84bc805212d20b6400882c90572004415482f900220ba414c801105120c64008830a063200481845f1900617c22f7c8030bdd0e8640283a08beb200c2fa45ed900617b22f9c8030be520663ff881883e719940f944358cc610d234ac6610d2919ee32f867a8cfb197c33e46938cc21a4a348c6610d211a3e330868e873320141cc439b900a0e6a1cec80507390e7e402839e8cff197c33f481b8ffe206a40bc7ff102d20563ff8814a3df1fdc8f7510b9006442a8c9c7072325444e4019112908f211c00c520780ba1bba902c045019621fc42d52038f1e030c8ff52018dd2098412f878f0a7714e429d8026a3ff1ba48ff5181821646028ffc6e700c642f27d3cfa71e8e107479c4fa7883e10847d351fd82ee05c48fdc05500f113be27791f6a3f31df43f651f780ba024a8dbc661046246da8fac6b50fd947ce37f820104e947c65ff8629147947be3fd87f9180d447e3e0872f0cc21abc88f51ed8cae19646144bed8f5e1ec45f651eb973a18ac5f0502fa05e3e3c33690288cf3415433c51e98f82170c3f84f319ed219b479851e784aa0efc0a38296a3cb14bc2b451e3973a18945ff51e18946023403151df88f6120421a51dd8f02476e1b887eea3b31cbc24b8506a3af14c43c74f0b9c763acc0c78f0aa3ab3c3c75c818f1c81474e397851b0ebd47462e387eca39f1cbc35c851d0eb1237615f876290af215c46e51cd8b1a1fc28e5c65712ba231433982fd0d2e47261ac87eea38f1e6437d86570fee257446289a90cea0c042a78810a38b19848db51c38f7a46628d9c6610f7e46ca469c8e11346234c19551c18f7a43328dfc2fd04ea46f646588c3931e230a8d9c7310d5e1a4415091b2a377124481f51b98842352a8dbc6af0f7e465a8dac27f0ddd46ce357872b0eb546c61f49198922f)) (q (ReplayFast.packedGroup 6 0x7a41095395815a03329c9c889272321fc066538f844a22d4455538780924e1a9c6d15310e54e2e065931701cd4e2616e8026a70f020c439915300d94e16025806b0242224c432538380a6024a9c0c78b0efa0d529bfc4a10c7a17d29bec0db26f7084c18a5379859e0d6c17e53778f860d429bac1b903c14dce0298078a6e302441fc536f94c60ed459e536da1b615a29b5c62117ed4da63d687ab15f54d9e3dc82d5134d4d9605780e4a6c7026404b8f3ea6c30c2c1bc535f809e020a9aec0a5013638ca9adc31906ed4d666da8d3f0d0a372a9abc8b310b54d5619c80fa8d53216c4bc86a8a6a70ce41bb53518a7616a29a7c78d0b514d3606180268407078c101534b850a084a535ccab05f234b2525c3b507520ecc5254a5794d6295c3089349a666307282ec80505be41729a3c2d303ee0c0299fc2df267d4c9e39a822f0d294c8e065931790fe2222535ca6b0c22295a963c18f1c7140de46482fe957f0f5c81b4a6b94ae183c30586370bc230749638b070bee1fdc1f69127208a4a9c1cd8a6b157e0e8c40889af17ba2f0c6098ad10a4a4c2e16792a8a60b0e8417380fc94af295c5fd52e184b64b8295bc79b256d4b3e1f6825b257f43343c083a0a443149495a4b4d8f36488258fc2df07d24c8c992439b87360e743c086e51055295e2fb92cf169a185c30c8b1f169a4afc4a69123259e186430b8b4d0b9605e452b864d16724c2c83a9304a6170e8c1e583c924124c5a982c949231e4c2a52bd327259e2d3452b9304a68b1bf4973534390d6220a52bc94d22464b3c5a683cb07922ce41c2934114ad4c164a6912316720e149828816a6830b441d28382a64f0f5c993533f87ca4cee12d83a0a63b123c25d4b4d969a4b3c2e581790c9a185c30c931d178625d45b3531d9292463c1e186190c2e41d4985cc1f10762f0c5b38c0b1836149c37e879f087a44d43e0931ca51f2b446058201151140de07187b926612ed61f6928e969b4b1c96785f7206e185c30c8b4d0c822ed42e9848f16cd2d365a6930b0ba540de96790370226185c1e18947125e458458383d7267619045da8bdd01c61ee42c285b1267e1ef43f8881706b21b7419582cd073d40de58392cf0bee185c30c83c32676136c3209036a67f2f0c95a8c1aa06f2ed44a6889b128e24bc4a4890f231e0f5c83a8bdd01c61ee42c481a303ba076c4f48bc316ce302c24786fd0f3e10f425c86710cea090481b533d8f7a1fb299dc1790b964b5c32553398e2e0f0440b52fd8f864bf299bc2df07ca4cb299ac23106ad4a5e08c9296a66720dc60f52cfa5b24b3a998c35b265f0b3c195532d84b64b12995c36f260d4b6641b8c1ca59f307c96c92bf259d4ca6071832aa59f17dc9679327a6062c1a967c3d716724b3c60e529787520f4c94b53258f920fa441553238dca0e82967c3a9259d4b6696c8c1ca6431c5c40b531f85be1e3a98ec671263716c49305319886e19fa58fcbc30a4e25d458f85d4a62f2d1c56e8a9105a2093497753158e6a1f2c239868ea62708043d08672a6231f043f6530f859e2652986c6d107114c2e2938bc2a6131dc4411530785ae0c42982c7171511267e4cf8816a6071f2439d898ea6031ea44ca52ff8dde08ac86052fd86de1fc297dc6c310214be616b836f061d4bde1288296a5eb094415c52f384a21bba978c09d00e14bbe08c8386963f046458f52ed8a5e1e3a975c20105f94b1e1f482df0f924b1c4154a6b8e0229aa974c5270ba94b9e21e8674a5cb083c18a52d9a5b2307a971c3bb05b249c2970c3bb212d4a9e1dd92a6a5bf0b649009096a5bb036c18852db8e661a5296cd0cd0f7a210460d52d78f8e433296ac3910f1d4abe16a83dd255d4b4e86986eea5a3235c3bc52cf85aa4a5a966d201073d4b2e3e5878ea5931b342e952ab8f3a1c0c95552c78dca4b161d0815707314b0e3de882ca583014c01352bf82322ce295ec725255226f48394abf8f3a1e6c55f52bb859e1e7495452b98e5241ca95bc70110214ad607185b30b094ace38090a4a563038c22e8588a55f253442991231382266c3659072a55b083c33d4a6b8e0629aa419c83318354aae1db8810a55319643db8994a54f0b641cd52a5983620cc60f52a381b615a25a6c491091e2d32950c24d075e448294fc85d10e9444616a9110a53b49342c2510381c6440a5dac5290a4e2ed294dc0e30f72440a94cc2d507054a5e83c8382a52b0bf4949c8cd0ef14a4624b864a933f1b5436e899ea51f1cec12d899ea51b036c2b3528b8da2176a944c52f0acd4a1e2258564a46b0b641884efb877e48d2732cefb03063992942c20f0e2619fa941c49b24cd4a0638b927f8796206a1c2c3a7049a0e1293ec73d0ddd49ee2928550a4f312042b5527784aa0e6293ac49b0c1e17ca939c2d90f1d49c612d839ea287450c28a526f84aa425a936c25f04c3098486d526b84120a4a92fc7bf24bd49a63e287331051499e38c807709a949963d18994a4c723b448f52618d2e1fb292fc6ad24b149762988564a4b704dc88452598e6e1a3a92bc1eb042149560bd8584a4a7036c16d910f0ad5494621e85510972493e4878928a49b24cc4c0524b8f2614a42d99134a4931ccc3e2847b09121a3a923c52f0ac9491621f88fd0089490e3878814a4831adc33c523f8e22114c830523d90a6260291dc70f20c1) (q (ReplayFast.packedGroup 6 0x10949d19473088550f6a1e85b8aa3b1fac1ba551b88c653742215043a086145aa1cd43903bd5466108944104294e463a185188b7716ec9c88938aa2f06dc0f05515814212c403655138f924f72a88c04b00d9543e3e3864129b5460e080817b2306039aa86c60b295714c42f9539381fe4e4ca55550b8c96193439c95098f9220aaa83c1a7226d54160d681e0aa07012404a8082aa0305e40f054ff8d6a1c1c3ad54fda7ba03daa7dc345069a1e3aa7cc58108bd53de19d83310f1d53d629885eea73300dc42e46019106221443f886b11d2227c036860103be011c2e59398a737454c9cd54f3896a01b2a78c037084a4912a77cb6317ee17f460754ed81ba0c143c754eb8e6a1a42a74c1072729015e02b80590ddd539e26f8082a9cb063c04054e3831e4d7a9e1c02b27855386015810b2785537e212868508c113de27b86eea9bb23d448054db8e7220c29d2c73d0a01472e32091caa2eb0f1c9d25173885a11628b3d17322ea459a8b9d17322cd536631e85eca9af0a7c15486ee90db06fc89b427b8af6039a037c06f10da080a139c2730d8609ea8abc1df22ae16e2a6ac59101ed534e45d8224a9a30404057817b23060392a67c10b0a925336066917f0b7116662cc80bd817a03daa65c23503c6081aa64c4fd2439531e29785c30ad1001e4829105000e117a91ed23d0bb153160ef90990199530e0278080a9831c5ca5fc3cb102d52f66488685194152ee2bd8cd492bf257c4b554b988120ffc6a554b780b642f2a58c6e9296152d61b79466a92f022c0314c97a92e34646af82f9192d52ce04b8c80a963519c14c54af91fe1182a56c0ff295702ac07254a98efa1e2c0da81af06ad525634c8b78a33b52548ce8d2ca94f0be410154a5821e041c65254a3867a08caa50c8830199527e04e949d809601aa5f7c0a7013232025f5c65f0cc22fbc5f58be6a93706dc15e549985f22af2a4bd49719360bcc647549785ea0bdc68e5495848208ec68a5493805e00b4690514f83c6453aa48c09d014a31729cdc87f2735523e2b184cb08b15236015802f193d522e18694669a8b522c6ad82371a89522e122823b1a5d5226650857b1911520e04e804b2905521e0569180a90b25ec4718386a30b039c8c285b8a90701ac092c12503bd5206257854716a551fe1b28a98a8fb51f460486a1182551f634d869f181551ee83488c4a8f335946b184b118a151de3368d04a8eb0404073547391f22232a38c03700663322a37c54f157951b6a3687db0fba35a2a36cd730fbe372aa35c77d0f161984332823307e60d4aa34c6d10bb1519e32f86650429484e37e843d2425519627a938292f325e442d54638a524aa2a30c1af06a5517e6e187491ab526364c6874aa8bb1ae43ac545b8efa121c8a8413f8c56288209dc13f027642f25c5c631171551663d0866d05f945a640f916d22d1515ea2b8cfd083a33e2a2bc41f0842351aa2acdb91b9215ec6695453907a2ce2a28c2c90eb5513e059944d80aa42f2a25c94d22460e0aa24c1350262009aa23c7390c8e40c2a22c6211661217e42f85b8a887241449e54418e264182a1fc59301f150f647c893ca877166c2d1878ea873227c43f80caa86f079c108543585ca097c1cc54338e22113433f54318e320a62884c1370c1e44223a7c7550e9e1bba4d5c78d135550be21e9400a85b126c2f6542b80420852a14c72b0d5e1d62a13c1c50c9d509643b8894a8471c24a10c3bd102d4ace8c585fd25651d8e10092928ec31d8c36a87608d0f1964343541f833638daa0ec74309cd506e16787b911dd26ae2fa84a71355506623987cb0b49505e2f39108a63f1f0c98f50d7a1ae050437683a0a82b10dc338531f900a4c7a9c4c25304ae4e22a09c64301e6169aa08c2c504e946be1b591aea81f1f2c347540d85be0e6246ec705121e230c25c82750a1a2372a05c4b90a1a1d62a04c72d219d501e4bd88f0a5274de41679292a80b1f0435b87eca807463c4a454018ce212e49ffc91112c941562419054a7fb0b3c47753fb8efe4fe624187eca7ef04649a047658ed61d943b49161125e0cac2c283590b621fc29fac8010f924fce16b878ea7e309341c053ef88ae464a130c78d279e09841cf53ed841e1c4c14953eb85ba035418853e985360a5c1048257004d4f9e298860b251940ce3e1836f20654ab638992aca5bf201496f53e1a7c203dc07a858d068a1f929f2c0f707ea03e29f1ca7b150617ec54653e1817602f43f2c7e50f1d4f7e07c93dd817a02ec3c753db892e1cf497953d988be4f5e484887aa7ab00840d7822b01e94f4e2c980f689b31b5437184d289a3136436d84d0a7a30b6c1708370a79f0b9412f839ea79b109406693ad087d4f2e3428222a7931a141118465121222f29e3c8b504414f1604e8029006602ac9e1d39110b14f0618680dc8a13242444845038a0614229dfc73310614ef621f88fd10dd4eee24384850fda0dda9dcd3ad01994ede09685ee8c0f126c30353b58efe159a9d9c73b07ee20ba9d8c6d50dc613529d7c6150acd4bce38c92f2a75b23f44424beb8d322faa9bbc2d726ed4eae3e4882ca7531f3439b82310d214e9e36d86ed05254e9638b881aa747042c055857b01d14e8605f878ea73f02ac066539d83d608529cdc0cb001a01aa9ccc179028522ce1a083350f1d21b6459886ca72f) (ReplayFast.packedGroup 6 0x572611582b6ab8f007c2a055c58ff6149c4c941d581220752ae1c2110cfd570616f83e7074156fe16490b0a1e31cf487855bd84b60fac1d055bb8e1a1d7a935c25324d556e616b82092b5d56de4208837179d56d612d9096ab6702c407b55b185aa0464294906f253119ce39882c90e1a1d6c149869703ea19caad7c259045607ca339c6fb0f3219caad6c78d05ba43142fa55abab4e5124ad4c5ef0be214fc2538026ab4f14f425285ecab47126c03b871909ad56861bb830eab3b08240f9559985b23beaacbc70d04aa0a4aa42c7fd2909564e1d28201259a51ec33c556b874a1bccab58857259955d699286e5235d55ae100824d2821557e128870d0ddd163e2c794c588fa4ea2870c70d09424382a18c215286148ae24785fd24554fc609685f4a59b0b441d593f0a077201496646eb8cc240ea030c6eb00c10aee0c482ba8b77042c2dd406f846a01ba003c037000d4fee08394c48aaf155c9fd52b58f724ad295ec7f925794806402920092ff1bdc4bf5533812a55d25cac79b1729460e0579182aa5f026ca9754e5809e5392a22d44516654f1608093c4a82f1774a0b52218f724882914c629245144d63cf9134a5ef0b5497b527f8e1249faa73c09b2a65536604d94e684f7041413d54a7846a529aa66c10701994e1e04a9386a79708ec9e54a578c3a295a999c84326654abe31492ae906720d441948638cb6218a0f2c65d03c9218632e8860884f196c213536d8792557a06cc0d926d9532625094d8840708d410154b18dae52c2a23c1c329914dde1b793768d0f1c9c34353278f9a4c9a9b1c09b26c54d76053935ca57318c495c498781fe261a4c2c7c7130926463e48990a77f0fd4a2346e18f8a4efa36cc6d90dc150ce39e809105794bde12683df070101869d08061028546be1f4940ca2eb0b74ab54977a18244b4097839e8deb20f45e4425791ca214c2ec420b8de2082c5e186f914f61bdc5a986f504ae2f1a33cc797235d095e30c927e8417082cac98257165e0efc3788bbf0dfa1bec5a9955f178d082eac98257165e0efc12a88050de2197c33c8bc90e5a1bbc83a8bc70e022d4c4bb912d04163bec09790c08cf319e441d8bc48cf3564c12b8b2f0de24ce45e386fb0cf22efa12bd5930de2095c1e58bc70df62efc8ba86798cf245f28bad59304ae0f2c7f4d595178d1afe08594cc8b9f0b2497b4257ab261bc412b85cf179249fc5e386fb177e565433cc7bd0d6a19e212bd59915760b4412b861d0bee1afc5e386fb0e022efc5a9860f17724a5c5138841106e2f145e487bd23861ad41fa91da8d7f1864ad08b5284af564c37882572b2e2aea12bc6bf04ae2ee4307861116a61c045e342578d7e17dca1982572682239442986c10bb214a45d89409179220dc5e386192b451afeac986f10b9e2f2493f95a9178d173eac986f10b9d095eac986f12b4e095c5e485cf906e49fc5e34257ab46569c12b8abb05a2044cace8bb92b5656942e74257ab260f148ba8257178e1bec5df45cf8232289ca1986c3074a173c47083808b9f0bac35f86bd178a0dac3cb89950b9e17448108fe907ea0dcaad5c7a521f956a642090fd0f7a2f12ad3d5a30c322f1c4208837178a2f24ad2c7bd21f950ce1e783d107aa2bcc9d58bc884af083c4bb943304ae094c01382dd01aa0c52ad1cb530e022f1cac983cb2b431bf4acfd075177d5676ac9959b16a61c0437e8bc7177e0f2c3089556ab37126c30785f0ab33564c3789597ab2e2f1c1e3c3c7102d565eac986fb177e4ab435a959590822f12ac9ca7b0dfe2efc3818bc70e0a2d4c30c9242ab2344a41c3558f8f9a1a52ac6c2850595562e2ca80f8ab13264c4688328ab0f15743c7558583764872a21c5752a72510c2dc55398aea54e2ac1c2852696007403c5581a0c2084aabfc7310595081611d866d03c60812157c25d055e481aabec4f52af7070c90e55798e7a1412abbc70d0eb910fe2ba85bc801700bc47b885d001610faabac4b5270d55ce0be94c2aae31b543728292aadf018402f86eeaadb0964013556b85b6009a042c871010955a639784970e161bbaab3d47b05fd5596380848f0bfa12e2197c2d5065e452c1c055638f8e4662939c80524e5558639d83f71055557e30c881aaabb3bec846927b826604bc85e4bd78e16125ca6b91d8972b17fc93d4b8f891a12e2519c77f0fe128be5c78a2f1446187c5194b8f972a2e3c3138bd6972b18b43118b948577025c43a808685670aec37282b2aab7196438f897caab32c342c78c18aaaf1c3c40d483990723072aa8d55101ee14fc2f65555a17a10a43c782e5004d554e16f922caaa3166443685f2aa9f14dc31b85ecaa9b1cac347554b8be606b42f650d18c7243429c9c0ab272555260d581b90be153e621284dd29f14e7e07f939eaa8f0ce407a5545a20a24f42de55438e0e19ea5d9c66d1765550642e887501014f2604984db279154fe4bc86a4aa7b0124a9e504b8e22412aa9ec09500d954ee212845eaa73137422f553783c60882a9ac02f22090496092806caa67013ca7355318fd202d2a97c19529cd54b63ed85bea8cb0724a32552b92120112a94c2cf2499549e88295259146077aa91c73f0a4113de9c184ef09ed54863428226853705e40ef429185221b7414d53a181824e829b6c01b00424db2074c0e92a3f142423154738a96)))) (q (q (ReplayFast.packedGroup 6 0x44561e9960d10825aec88a88410e164c0c8ca96c9a8fe1f441b983d30ffa150c2e4879515aa2f849b48b0b074a16ccb63cd672b61445642083d32d765834385936d17c216cc3d586230e164db40bc93032d5e2c2c5469103074e58e488a56bb8e162ffc9b696baac1b58343e388410e161e54b6096c30ff6149cb62c70b219a4c0c59e8aa315ca18643d6881b248649fc1d18b352bfa298ab61cbff166618641e1881aad831c2c9b696a716795836ab183cf0e5a433c30e91cb10821c2c981960d2d765af430c881b248649fcb5c83a32d7f046429395ed2d4a2534126912326822952b5ec1190a4e1e545ce8b0b153657b43d69610ad772ffc30c924324fe5adab5ccaad14de564c5cb56b795962a0cac98bf6ac1b1c2c9b696af17fe2e74b068a8cabd718dc867550987ea5422992c72d264a1f24af58a10ad631f24af5c3f523314cde31f83ef028257aa97fc775132546be12d83ed0e161cb440081790c46488458591af267e4cdcb58825b267e04cc09795cb217a4bfa9fbc3d327ed5ad61e98380acb30b241289658ad6704ac99f56b182a65802b57c3c521d55ab631f96ab825a566ab54c49b0c1e49d4889956d8a7a14fcab686eeac031c2c28d9600a1e71cb4323851b21e544561269117222a2832953d2a714795a9e16c83bb245943ae164825121d55a96248811907a6189c4d656a38a36125c933503187ea40c2b4fcb6b17c2303c247969f147a0464af18949231e243c128920ead431c045b1569f87ea1914818569d8232578ab4dcb0b07522b92991c0ab01fe4c8ab4cc64729b55a5e1de95b4ac3f1ff43d683d105aa587cb1b569581be1612b49c3c32aa548b61f6922ca7fb1eb49fe568d8f8e1cecb464257849a0e9c1e982568dc30fdc32386e0ad1b1914b46561b8a4e586ab48c3c91545581630e85d2a077197c81d55d7abae5812adac3ed2b694a9e1f792a6a07749cc16c903b2c0a04cc106853aa8ff0daca3f568f8e765a361fb8830abcf33ec7a889930326579a89ac52722695a2e58e85f916654bd612892f52b964e0cb44c1e705295a1e24d84d4ad0b04dc9715683826e0eec0b956818cb21c9c248897aa6031964980505ba0b619eab13c20f0cfe589c972567f8f0a1e24ab4413d827a04e485e567d8f9e4802b3dc881123d4a9e09592a696c317fc2fd8b60acf356b4b3bc6e70f1d595616a879b2ca959d63e082d9240248caad6c2db2b5959ce21e86970aa216c4b3256718e6a1a3ab37d1750f1d59b63cd87f72cd71494b0c47758d9e1dd41c056558a4a5952b34c84710c9598e34b9662accf15dc4ca56658f860dbc3f9566386b21fca1c8c25b07420e7417282e7218a0e42b30c5fb25d157362fd95ccacbf05ec092523385b248cab2ec43d171d1c6e33b871aa6531ee4994565b87d60e72b2cc1f50529595e3df868eac8310f4b2056558f72269ab29c35b05fd59468348943075217ec83b564f8dda0a52b26c62722813af62938ebc923b2474289564babc606044ba40838106456e8ad81de824b012c04e8124a6474c8c0725439815a041ca1c5099a132077ab24c02b005e154ab23c63312aa246aaf6c1192bd9586632c9618ab5f0b84ad751ad8232578c89493408047008c01291acac8b143425c556d84ba55b2b21c50f171d475e8eb8674ac83154c98e80c500ca05b2b1fc7fd05aa46943dc906eac7b10f43cf8657091e17e437b918f121e25ec8658741097158ee25384a522ea009c104830ea66b0fc499a563992662392b1bc3d125314ffe9ff931c930315444958980ac6b1c141d28795040210f433c89630ce958ce29b878eac631c9c4be531d8bf24c72b17c2e3004d58b612683a504ea46f433c562ba86e0b842d656158f2a5852b14c7cd04620d52b13c437018a154ab12c0a52305588e0628174ab235644af15621a6e605bab0fd6112c3b23842ec86cd13293f1e21e8fc6ac375844af156198f6a2652b0bc953114d585632c87a92b89567616d959cac2709244bd56118ffa251c4a6899522461b3c1c455e38bf2578a7bec11913593af624885d89c8b3df4722819d1d795676129959cac1f1b6c3768298ac1b0e9c1268527023212444d6560ba70605cab04c259045a07caae3d5c702850dfe1bf8994ac0f1cec1f9903084af149c08c85f9091e095c81e56058cfe120c33d5603a50a120c9565601892e1352affd3a1028557f632b8762a47b1b6c3ae459d8e1616726b8c0c502d20bfc6b888c499bf1fec66f923cabbf17e4aef530f8f5a4c3aafdc70512f557e610482989c7738ec0ce8eb29c7f3adc0ce8e3eabef38dc757819d1ebd57d605c9546885710ac25455f39c823ae40ce8f78abe357c4771818b1c2557c60c381831cb538167358e7b033a3812937c3b924dd57be0bd8ed0abdb149c31384910bb557ae1d086e50dda20c4af4c77f0be9133626184cd0ddd4cee1f6933aabcf234419555df8f3e10f4aef95e38a4e578aaf2d18f121e483aaf1c48f0bb15786477895cabbf500c33a55dd8daa1b8c26755db88561162aecc6ad0f7e1a42aebc20d004d554e1f29552abab0facada55d382f63d0a33ec6ad24be11dc33e55cf82f633ea56fd5cf15be0d6c58c55d18dc617d299ac7cd266935c66b88d6d11dd30ae34f8c2aab9f0dac1b28a9cab9b149c2ec4433886615021c8c78d072217caae5c0930579) (ReplayFast.packedGroup 6 0x37147f385451ad22ccc301968b0fa21cb41e48aa306d64c0c1b987e30796019a3f1c709163a490cb0d8b35087a3f7a033c79507461f441b9852715460dac57282cf0f5a35c45318603163a123c2a1815702c605ac66f87e3142226142e48b310b663d346f58e87013a041c03380c7220d1f8e5518ae5059e1eb43e8837306d6149c3fd8603163a1e541eb87e3128e25d4b25861d2bcd1f8e5518ae5059e1eb48b093252b9e0caa2a2cfe71b8a1e543fe85450fc64c0c727852712c23eac1688845160e0f2c54491a511c223949808853182654a44ba49618c0621145b347e39fce0f246e245458e1220542a285270c060f24981947f0fa20dcc3fe83a30f2a17dc0ab816302d205ac1e587e3091e25841688c4f0f4a1f1c3e28cdf02322c141e892ff11a20cac06f8bdb11c2251c9668975140618741fb81d297b71f442a185c90f2a4c044ca8bdb0b66359a582c7d10a86172416887fd0f2a297457b8b050b6658647a688e1081a4b32627c7fd21fa466430e83cf0ba6251c4a691230eea4b349878a5c92c31e5430185270fc651fc3e883730ffa2a6452a87ad05aa587c8d2825711c2265464a8c4f19f601a4a1c47e3a8fe1f441b987fd154e2ba453482d10f5a0f44b0f91a525fe046447088d1261e0cac6278cfb020204922a2c70907924c0ca3f87fd07461e5457f8acb0f5a0f4416a83cb2d6e2a0c8d288e11192258433c82ff03ea19ec34b86ab0fc62fe42a292a8a8171bf421e848f0e5a1c2487e861d12ea25248c7890f2816432ab0dc4832c1b11fc3ac540b8d2e502a7f3cdc5102e1c246b488170e2e1c2436a90750f2a1ff47f38845160e2a245fd8c0b0f5a0b548d285270cae41ba7f3c6030f9220ac1fa884515122fec5b38257147137167f396c70c061e546e29303108233345858b6b17fe2cf454d87ad07a2586c08c960d130a28f26e2c5430c06186c8b387950fa24c0c4208ccd16162dac5ff8b3d0f5a0f4416a961b0a4e04641e28a3d151a26142e48be10b663714b1f4fe7ad8e150c301861b22ce1f447f3930306e651fc7e6924bada22a8c1d98b3c9fcf492c66696d50a86180c30d91670f2a1f44420840108262c2c5b58bff167a1eb416a961b023228f44c285c917c216cc1bb8fe6a4973334b6a936f0e1a1cb42a187c90c06580c8b390fd0c3a21045b58bff167a303c925969ea6df5b049b756d58a86180c30d91670f2a5b544208b0b17fe2cf429383d12c3e3fcc08c96d787ee28f2b6ac7c92daa0f3c422884123323072b6ac5430c06186c8b383f31fe558b686392c8aadb1aac33d52ff8ffa237c97f51d9812247625c5d1132ada17ca09fcb8b0c5e04fa5c5cb8b145543964228c1e8c07180c87296d48c075b5438a86032dae20ec59f8ad70c32490c40d8c1107962a3cac986ff0402102cb1656dba0ce44ea849d0c121255b6689485daadaf3674b6ac6032d8d5716ae289baad9b5b34b69d6d30c6218a45c856d39802189c5cf56d187520e9456a56cfad9e2b541d88a8cad9f0ecc1da8a54ad9b28fc518862514415b2e39890f6ad93189459356c790762104612560fab3a079cb0756c5824e030aaafc7312abd5b0e23e85a6ac6301dc0b951d38cb21244b184bd797ae474ab60c3a912a30e9c5464603908a254430188410c1a3072b5fc84116795af63e386371059421e400873b210d5ae631d9070aa531874934536d8c8a20b2992caa3261e2b924a8c9510c0621044228c1d21ca2ce2953c12b0c9535a64228b3892a3180c3ca88411ad24c0c4a887150c32206c92183cb1c9e149c4228a8917ba2c1c60591af8cae58fa6b4cd690c065a3488ac8451471393e4228bfa9ad321046b486030fa2393c8e5930306e651fc88a87150c32206c92183a3108a2c1ca6087d10a8617241e987fd0f2a5adcb0a85b30f565b1a88ad6c917fd3eae4228ad09c9f0f4c4208d691c9e2ffc98196bc9c9f0f4c38a86191036490c1d183cb2d6e5afcb5c4d699ad2367638a936c9ad3180c666c84112a3211460e46038c061cb488a8841100218343078b3d026e40e4889859c8c07445442096ad0c06183451e4603999a445430787d10a861cb4af585c90b96210440084ab07a636742d9930306e651fc7eb8d691fce1674301829d055625447d58e4f10d6108420b953d1e9a3f2c0af8dea9b3b2f84921927f2c29333688a96ad0ffa1f442a1872d2bd61724420870b0f2a4db451e8be107a614942d987ab26062c2c1b282d501c60cac46889931b3a359c9aa8ccca22b4454420870b0e5a1e548d79529264a5b0c3fd8527254e5aec30c881b248649fc1d183c3166a298c5988ae51546195c10087ab25255aee59e8a3d02560fbc41587812b794a9e9b692a7167954a64209115235e1c2ca9491952c1958565628bd92b2629fab06c7d10a86172456a8be1147a0dac2d996b106e62c2c1e883f71fad54a63e88543108244548d785c90e161e549b68bff17c228f429385b30e164db498183f72d5e2c2c54683d11b3a58fa8d7c70b130a558c51e83cf26da1864503881b248649fc1e18a351406564c5085115a22a5834420870b235e5b0a881c5270ff61f442a185c90f2a2b5459e8be106d626442d987ab0c460dcc5858d672a52440a8d7d6bb0a4e1fec420870b0f2a4c0cb6287c5232a2b5459e8be11616305c16791af2c2a24b2b5dc8412d81)) (q (ReplayFast.packedGroup 6 0x5b5e9c1957d09a94c963839324a54b1f4441f92a4adab1284aaf56d18d8a208aa34d4690711267e1e1899ead830f0c095839cabf71ff4126848d2bf55afeaf090caad7744ac2d756b78c3a4ecab54c3dd05aa1ff429381192c22176cb4fc6d10d9a41bc4cd50d7828218e44d590d6905f1ce4323882eac230f7416a81192c2158ae33f962b2b855a6e1de90970dba5082b45c6ff115159c62fb9242ac7342441aa5635a34647cab17c7cd2ce1587e4b18300a8f70b441268201070e51ec18052558c5e4952b0ac3e12c2a4b34362906eac2b0f8431792ff1376208ab09c3c31b89581e1e4881aabcf26544a385d2aae31bf497390cb03ea1a5cab8875aa80f1fe4a0355cf8e1250b2a03c6590e4a501aad1c07b057955d6834895caadb0fd43e4936caab31844a62c3c9103150b61e48816a6d3062c72953258d561d6a980c73110061c2cb544935875e24d45a652b5823217ec81e88e52246214c4da92b4a5df20ac41687390c954ad640886c12b9949fe307942ca49b1c1c83052218e1a0a52907c22b06a146b611595caa15342a423d91aca20f1c3414b4fd78c4228aa769c49b2a9d180e30795a28b6741a497740678c0616cc99c80672d8d342e5b58b9d0a1e3072666ced3154d1e5609b8efa80cf180c2d9825500ce04dc1df83ed073916ce2d98841167a180c0338845241e2ce22d9c6030b665304b6345b3908221143e88543199a1724685860300ce4c0c1b9947f0f2a3f5c1d2924d0b660f2c7e54fd78c06342c91080668f2b342ca3f87d106e6150c2e487952da22c2c54d936917c20f4429285b325fe441c7eb524da41e2f72910cad1241f184493f51af8bfe269a8d6c7cf0a6e03cc31c85a8a20718dcb034ccd80ce180c6668cdf8e2e0f2c66f4fe785c258ba685c603078e180c0338d0b026e5662685d6c71fce440cb4d83650f5a019c3ca87d10a8646b42e496bf0ffa0ea41e882d517c214942d984191ace28f4071832b11a2264c0f08d0aa35b33340335103a2065b1a8a3c12d1929440e30183c51fce1e543e8854322061724b5f884116164da45f0836507a20b5429285b325fe3fc4883c8d10656038cb6b51039fce019c87acb1f2bd604b47d550e5812e077a7f3c603078e4c0cb63467384a219ca1e3c717078d3f1e241847f0eb93eae3718d709da72b442878aac9ad714948d74ccd999a5b1a6b3c63f276533ee3e3878e963f5af484595ea91af128467d47d38e122052301c7d300ce180c46b8b1f078618441e4883b24862cfc5478b6d15ae58d46084cfb8c7a17c264ac63902452c7e46b96c6926b44744c148d780ce235c09b90f50fa2150c46b80670fa60f0c1dd89351f561724a3f83730f2a187431f884116162b545f08a3d26d20b3c29285b3244235ac6b3924c926b235c0338137163d235e3e983a300ce1e543e88543260633ec1b9947f079a18447e385c911ae298c5518b3115ca14942d987ab1ad6359c949820124862cd246bd30319f6019c3e983cd0c221f44a3f8fc711ae150c2e48373126a04b486f8c9514ba280c53f80e30b663b4a49ac0670bde17c43bf914691af51fc033861d0c7e3f9c5088aa316622b941eb80e324420b3c3d5832b11ae24d27f3c0670c7e18743e983a30f2a325452e8a0314fe1eb41e882d52442149497f892c992b1f442a185c90fa60f34a3f83730c061e549218fe70a4a16cc6b38c952c7e2a64b1a8b029fcf2bdc1e896149f8f0f343088d6c99f71f4c1e48cfb0fa60f2498187951f8e5afc3fe8fe7108249a45858be1182e0b548d28525255223827f3c0670c3a18fc4208b0b17c228f48d285252c724ad27e3c3c91f57019c666c63719993d3623f85009d0f237c3ba90409bd717b40ab85f4999b502466647d38fa6019c6e2c611103135c629b86370be935b6aa786e32bd51f4eb638bb50fa533ee4208a8c8fa720ec3e94c9595d22d64292963e8fa721143e996c7221a307a3e9c845192a4c0c3e9910d16711f4e83a884500ce180c3ca87fd19f62a245838b6718161c1416a91a5087a1f4c2928bdd102e1b54af54cfb80ce1c2466fc6111035325642080670f2a1f442a18ccd26de2cf4546872d2bd617245f085250b66361cb1f93031615313e1e88b0c960b41a496640679076019c4228b052d8e307c5edc7090786205a582c84500ce2f6c6278b0519be4ce464a4cdf989e0f0c0334c958a4e1fec3ca957520ea44345838ad118164a3c54487ad0cae0ec49494b05989e2f6c4228b0500ce1f445658bfb06d61cb44c88373192a4ce45414c9587620f0c38490752c363f1c5fb4c4f97b62104582806706f6180c3ca87d10a86459c30d8ccd17fe2b5439689910ff6149c1b58373161635b4987894712ea1874a0491032d752f6eb538066960b019c3018b0510820f0c5b54b058c062db45da80679076019a4b0c90f231e195c37e9613241d19e635593148a8b10f456641d58c5e2f4a033c6030f2a37140338b6d18022cfc3fd85270a8a0e8c1e48ad705a21f8c51f83cb151e0934b1a95911822044c387924302c607545869117108a238460f88c9255219e40fa956d1831075618c8b6d151e1c1460083f103aa3064a62955883ab149c3fd848f0f2a19643d49301280e251c3938975173e18740ea45458a8a205a3e9c65711c623848c789950fa619c23f1c3d32359151638490e480cf) (q (ReplayFast.packedGroup 6 0x195cba28975226a25244a3918f121e25ec49390cb097612e43928553048202840858978a7ff10f49ff9344a0df1fe416a906f21555d564218c1aaea75ae45fe57518d321a1a94ec7fd05aa038c3dc929cae9f188c8c5574d8bfe432c8c48810ac83149cb205565887a432c3a19564a8334c542449418ae971d4c37757498e165b2a133c26709755d1e3de95fe92f325e4353574592ea500c9a257438c1e413aba0c4a10c7617b2b9ec7c10fe5180e2258602ae7315940ae8568abff1c1c920556faade57fa9a1d343273d561e00d80f6ab0b016c0a15531894241b29d5c63f2b494dfe096937ea45f04b4885514f87ea4eaa872c707092e115c28d8615099d408e0f882e89fb70b3c3d1899288d3190c0488fbf08d2504a7dfc47b090a140a7d2c69721953e2e29785c30b51368e32290ce8eaf140428280910c991d5611a914e8b6f012404044f78eaa0de214fc421081a106420f8fbf1fb63fd414f84f70b6e407c0ec810f203a05e405281df114224ec3ab8e8f113e21fc6d182eb01a650e42a48f2902ae40826d1c02b021e077c450893b06e20de418c87d12e8216fc775854b067a405c7d28483006a48bc8114757829e0c2c9b081d30fa242842a185be8b6f368c6d085b71d1e0c2c9b08755aa62171c06e45b7a03a02940bc802b020e077c450848908f6408c80c9399048208ec7c58fa506120a0ca1b44f789ee42141658df904c616dc242901e8b6f02740bc810f2906077c794889f029e454c747806b009239740dd97391dd513de3ab9023090a407c3ed81d902f2147423f901709ee3a3c0a7830b26c2074c1b890a10f86474227bc10f2302152ca4380ab0b7e3ca4775893b2b0a22848728e5c853f103420f8fdb08323fd42108fbf2b0e3a3c083802b1b4636842db82eb078a0c247c5973d06ee5cfc77580330156032c441887f113e0a7c0ef81831cba0a8c7d2823522090a7e6d18da1014a027404b82cb203a37e472e829f0eaa13dab9fc0fb01ea1f049ee573d881a10647fa841f1fb610847df85b707920dbc9d596c7ad8e3084300c837184516deac3837106f216dc6fc90850512054c0b5933f0fa60f322dbc7d10f860c6474781071b46368404e973d02ae40842db8eeb2e7e407c9d097410306397424082a3202e0d5c2a784b505be18049cf5741820e45560ef915529595cfe08385492e774e7c44289410b7d16de04e87d10f86368c6d08335067a44e42b7973f203e15242db893922a621fca66800d29e65ceab9fc58d0f1d5cf604e87c306323a3c6d18da11e52534477583352e7a1e3c9ee858d01ed5cf63e8901f290e5cee9fc9016ab0f368c6d0814f06164d84794837106321f0c0b481651bf20274a688eeb066a56cc85095870a5e170c2b257398156077c9fd889d0a96221c80b827b08ee4062b9bc3bf2cb55cd61e190e6ae67432c21e93feae630ec43b1572f892e146c267572d909a225408f565b84b604acb2d572b8e1656f43c5912d2d9558c695583b7040258c44d754c9826e413291ac3bb01b648d293ec25b24f95056294861f22754e2629894c8a0b31bfc24b851b2c021cbca0a806520b14c9621b80c50ad545de8bb949ea0b71c1c99286ab20b54b961e490e6841f0f1406d9285041e4b942279388ae2702ac9e153ed84a20b241e293ecade7123c4bd55578c2e555a8e9c7fb23a55b2e40296caa5cf1e7c973459d90061672a97c04f2a5d539604c94e4a7931ec4b7952cb90064b2a941c60f25054d163cf9344a6db1f1c9b650cb8f3e432a989c6ff2625267630883c3026e5c4c4ce4601813a1802389c23b2791083e38983c501b64a14107829925ca113c0399174a34f1bfc9898201234d5ca6385875aae4f185c94057258daa433ab91d2a9114d017602e842aae4317fcb2a571b85924bd2964c2d50ffa1494071971a8d83149c2fd92c910221af43608995128e40fa94ac65725295c7e97f88d0ae3b146c280571ba5a20caab8cc53724fd5b9e38196e6ae2f0eac54a482d9052422c416524fa49e12eab8ac857070141b6048906cae271b6c40d546987ba51a294ac20125294e2e055938aa54b04b495257118c22451ab87c2c92aed5c361d282fca61b237c863930ca93706e4a4d54518e1a1cc4a28570b8e5e1412a0ac75d099e1a5ca0a52d38e5e4b4ab84c60b29e946160829184a61b4c342ed54198c865062b83c7fd049a1be44bd5223a446208ab6dd6f50c4a5b6ab82c4370ad55c0e23b85aaae03094439882c905695bfe89189c311ca214c294862110461b242ed56d1a246270c47085290c425b444ca56fd8e620ada5c3c50f170d5bee3849124adf3490c60556f7abf6238a880c72f22015bd6394862510455bce394862b10455bc612882b68f971ac43e5872b08da1a3a4c0c657087a2602997c075093a13521afc35f265d3eae7d595eaaddf1c1caeb56ed894217b2965c6612595587639b940ea8d30b543fd81192c225874a3455e98c761284af496b8817702ec07e56eb8e1a1d6a88ed11d07015ba632f8c10adcf0ebc950911da23a2042992c72b26495aa631196a8ac63232417e52a58c1e58c2237c46f086920e69528839184940de81b89aea59714dc9654f7f84023dfab72c5270a4a2f4ab71d2cd14d14b264d789a9132a250c96451018a364402b70d3dd01f95b7e46f885125f60e02b6ec12d11ad) (ReplayFast.packedGroup 6 0x36c569471d8c4e175a309c80d1842184cbcb46cd8c8e4eca35ecbdf0a524afc429839316760464bb085da8c270e4c59d9059101a308430986cd091e12445b48b9b2362472c5e28bdf0a4e58fcbbd4613a0b21c743098a3b07262cec12687fd0d7a306c37c89ad12f6238c8d28b0907ea4efc8a7912726da2e6c30e8c1512da2f7a4d6c80d18424afc42986570cb21dcc6068c15248649a42fb96048d7b0e4c59d83a7049a41e4b5886570cb21af45848c0d182a469442b905a8c270e4c59d83a7049a04641e9903d11c626b43099707183526b61c98b3b0cb21dcc60a95291359184e4068c2120f228ec30987d2a0f30e4c83c8b3a8e3b1b1482c880d18420e4c59d871d18361f4c3098a3b20f32614b588bdf161214a4b1f4613901a308495f885307262cec08c94090c251c764068c210e3a0e4c59d92bf10a61c7c3708c1514761f1408c8815105218743095059901a410461046e18e461c7c5cd86e118294106a16912515a61e8c5e2496b80ea135a406d059101a28ec872936716d20e4c59d83a90ffa210c820880918362614b588bdf161214a43dc82d525fe25ac1fb90f32ac2449c5cd9463182a238434391a50d2e51445455059901a28ec872936716d24afc4298843183626145ef941521e62e6a406c39316760f4c08c90e526ce2da440083a90ffa4afc429884318361c2c39694092cc22f1483c85f710122034b218a8b049a0e1447188e120b223245cd84912d4a148c3b98777260614a4a428b0917be1c9ca318c150cc2596456992ed05b60b748499252acb34de40fa82012f0141e608c83a920f241dab21c39316760f4c08c90e526ce2da4b118ad326822384464879d00ee210c60d870b07524c0c584965926f1439640396c6a0b3230c8c7870b07262cec12690e520b230329b3c39316760ea42fe848f257e214c1c98b3b26ce28ec08c9642a6cf17f4b5b97550a524d9ab5bc5fd091e4afc42987692d6e174abaad68d17bd4d9e95f885307262ceca0a8b9b105e4efc9b38b08ac875d3c2eb8bdf0c3a189c3e390711735588e1e2881d184243acbaa5551878a2f143cd92bf1256214c38085ff2f323fe423b8fff2aa20194bcd96431736413c5fe85272bc6154c0899622ac874afc48896430b9e306abcdd55100ca1e6c2ff92bf12562f7c2928b950aa615d42bd80c5201e3b844368174aaa317fc38092bf1256244498e84bb17fa122c2468b9b209e2f7c5ca85750af6403c770863d2aa1583e21b9285181a10f45b4871900ee135cb0790c0af3310dc21e928518195e565cd82d7161228ec61192b91376237c1c98b3b0c0230841e391a515155e4e4d8918f262520d641a8c22a57f5e4c61092bf2ea95e4e1c98b3b2f260934bcb5793af32308cbc988e507262cec1ea8381074a0e9cbca8ad2af335dec472839316764694bcbd4c115155e561e38a8aaf270e4c59d82d516125e4c9818c229eff123c2468f7eaf274afc41e8c1aa97f1c34a5f5791900e5e3e98196c6a57f4afcbc6c2c90e621c34bc5d4512f0f121c3af57198dfa1e64b45c5fd1021536e32b87fd049a5a2a95fc8e515160e4c59d91a516124c0c61196c707aa1c24966942d15a53dfeba98b9a905f0f3c4174bb58c6e5c624f7c2e504be0e821c9c9ef07264b3a4f7d6c70786308c41e8c1b221a5b1a1c9c393026e2ff24f6c0e31d5d0e4e4f783c318425d544f783c318420eec569879d07462ed45458703022627b46119787025628eca6d922b16d20e4c0978133217a2014396956917365d945e290bd100a55a456992bf176a2a2c24c95cb004e08ac0f38b0906e6412c1ad8f7f1819536ea6d87c72ec1126624c974893df5e1c4f689ef18455e267298f5503063b624f7d2bf176a2a2cb538ad307620de4aa989ef1f895e1e4f683ed18453b1676281831c8d392e72581831d9d27be1ad8b0893db27b4314812b147527b64f6881f2d8d27b608983c310320f0c3fd92bf176a2a2c4f789ed0bee186430986172f0e2da44a48bc512161c1483a8c0d0f3e10f4ba282672c7a25e2bc3c943136e175c2ea86c90ede208a95fd2bf267e04acbbf8a3aa57f096c1e78b0907b20f5c6118a3b02564afa346c7270d195e1629185daaf0714948a45781a0963032bbfc3db2efe308aa31c7c70f8a2f7ca318c14976b0efc5da577f87ae5dea5dacbb526425b1aa6dc61d0c4e536c5cd54098c3a5024bb046138bee4ba42eb8bc5091e184c5b45633900658caa0ec1f526891de616a87f70ef241bc8918c230702410698183d1161125b6393845d0cb2229c820896d12265074343577d87ba5dee9818b08aef31c541d187a307860f2c59d8a8b259a0b44126956b0dfe080447188e111ca306c8c788c31192214c82c867506022e6c2a79140ada34b3416896d0aeef04ac919577588e641b2bb8c20d2ee15dce25395d6aee3424434a847d0d215c7624b971c8eab00d43aa55d1aba220c2bb7c5290232176a2e7c70d0b9d5db6267816b09a55dae0338bc8aed306a490e57678e5e14025c3c279013e09d25aacb8716a9434624d860f21a15d96313975e84cf1b441335763a3962e6abb0c62317bd5d7e8dd85fb214944a689495ecad531ee4b54575d8f66208abadc12d24e95d66293843d0bf2154a984c7f90e5212344bd88e3137e4c241c05757877657524bcc48f0bf2149c37e843d0ff2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c1e0881a901b0f748884779892250548e684ea8e6705f472e47118a62182cba043898c4214a4b7f930d07121a364dd86cb104519e6168879d223918363d8862f104518063da868c8beb200c37384a72cdd0e4e40196770be9048e40185370c6e1f1cb3c8d70811b02345fe8393167619e451d977f02463084308928124862a2c60686ff0c0218345b4871105a21e84966820111c623848c788c925ce19d41808bc5086e03148d54711811a2ff40918c210c225314569460d82463084046860d17f918061d18818824718040468bfd02462f7c229c6372429048e0468bfd0246183c5b4860b178a17dc33c8a3b2efe114c388873307262cecb2a977a8e670e4c1d48b3a8e232e6c24685250e021e6c1c98b3b0ffa4afc4958c23106a4f243948c1b137e26ec428881107460eb41d78ad315165e5438689612c4e3032229c601011a2ff4091860b178a1e6c2fb867914765dfc1c98b3b2bd218ecba9815702a249a43c087a50f92305458486592caa4b241d6835906222b4a0d1c7af1045048e300812302260e4c59d867914765dfc2298a8b130623848b0808d17fa4afc44c93030e762c24af58bdf01c61c445cd862d03460e4c59d82d50f721af620f832a8d2b1dfc2f3882888a702345fe8123026204d485e880308a62b4c34a86bd2abe306c41a8711ae821dfcba944538246044c33c8a3b2efe02345fe839316760b441d6860107064c0c87a88e116122f7c8b084528d7b2e6c0468bfd024604c409a90bd0cf228ec4019623078a2da434a955f1836148441a850f2a9e4c0c5ef90df1612038c76e880f1de91a561e290c52c7656e41bb41238cf202345fe839316761a5424d8b690d7a2b4c09183c50752554406d86e183c205c235ec6950cf228ec35e8a8b2efe0e4c59d92cd11c24584168808d17fa1b8c87295eb17be4c0c584845381c61ee422946bd8d2a1b8c36d884318360b24bc546958cf228ecbbf808d17fa4afc4998393167617c42f9861d0a4614c429f8537178a2f7c34a8a8b2f222c2407e80e30f72162435e8ad3075a1804b2a95e90bfe2e6c5b4845d0e32305439989b88d7b02345fe8531178a14fcb1183c52c062da4b0791730bfe3bb234ac08d17fa17cc2988bc50f3614dc291867914765dfc13181230d2a2b4c5848bdf07262cec16887fd259a2384b0c858f18291a565ef83931676048c56982d115160ebc126867914760f7489080e30f7223848b0845386b60caa091c67915160e4c59d83af1476093438181230dc2148c5ef86bd08a6303432b979116121ee43bc4123811a2ff41c98b3b0a6e413c09192750be62e6c30e863716d212942538c2322ea0f8496593090cb23052229c6bd07262cec54583af0cf228ec0468bfd0dc214c45e2845316d217fcb7397911611114e33c839316760ebc370808d17fa1c5434a871100ea114c26b4695811a2ff429e853f0efe148c5ef839316760ebc126867914761ff4013820d101a1c44300867f2efa11dc9818b0901fa0b5489080e30f72238419787792c32086c6608c1521161a52406c08d17fa14fc29e8027041a14c45e2877f0f1a1c0c1c98b3b075e09343fe8b692bae5bbc2ff86dd18365b9c5a681f3106a2c244d4822f1efe556c60a47158a7a14fc36d97728dc302345fe911307262cec1268a3b24ea17bc2f98b69094212942538b9b0ca245d49fa90831612305489086590e4e5bda35ec08d17fa1e743cd879915a62f14606853101b611542b54679811a2ff433c8ad30d7a556461046bd8c0202346b38bfc8cf302345fe86791ace308a33cc08d17fa04b41c98b3b103e0f548728c210c225c4494088d717be2a2c5cd8613a59a41249e4450b8a4e4992046c61318462034610808d0e2a2f12046c61318461b843128b9b07262cec1ea86bd17be203461087fd0a4e023428583cb07922a2c56992cd05a21e8c4708995107a195c32c8c1b181a19e460a450b8dc2184c6118625173618a451d861d0d7a2f7c4068c210a163054bba86db102d142e3708613184618a451d8625173602342858b09101a308432c882f07262cec16a85270c26308c4068c210ffa23bc4ca895d11c2469441e8a8b103a41d460d871705922da4ab88c0c905f1e7c83a8c0c8a171af42348bde811b184c6118625173618a451d861d0d7a2f7c3d787b3182a2c2423993270e6a506429d84a3011a142a370c3931676184c61183d5105e1b845e2482f8c26308c4068c210e2b20f4b7d8c1a8dc3203461092bf10a625d45b487151b3a1864569881b24865de460646bd8c26308c4068c21257e214c31086bd15165c9c1e58bc512ea20745b446bd87262cec3098c2307aa203461086bd18361c243d887fd208250b4b688ad28d7b184c41e8c228c272034610839316761ff430986f10e2e1c3c38487151516303460d8b69049a195c247896d173625fc5ef86bd0a5228ec9df882f0dc22c24b8388a705aa1ee44718995259a1e7c56992e5178925febb1896d901a3084309871516d2123c3878c0d0cae0e4c59d8717151609343848c1b0daa4afc42987232bf6238c4b68bdf1b4628ec08c86270bb61ddcbbe838892db184c378880d18421c3c60686570e2a2da4247839316761ff438b8a8b049a1c2460d8723114e254c36a92bf10a6505430f85f70bf225fc5e2845b08ba30543e2868f0d2e120c24493130ada) (ReplayFast.packedGroup 6 0x1984187907d06221b9c37486d7152a01cc8ff8297292e0a942638d611a6e0c84661527b8caa1e2c18880b3217a292c330830f20fa016c52586df0dd249ec09483f905794d661ad8d1984023462067d3590b7e24e443f80cf297a32aab68d6b71b6559deb3b8d06ad6f370c3428d3cacf3197c331860b0c1e1162b3bccf70d0a344ab37c6610cca08cab36cda70cda348ab2cd11322cd590e09e95bc8cab590c32a86d70dbe292c3be93bb0eb1595e3be91db06e5590e60f865514961df436b8843108a3094046942d23b558ee36b954f902e058c40a5421858a2a3a9b3d3671a25506620b841919f14b2e3cf92caa46f48dc6aa514f9926521c66e4c2d985a453c56e4d2f8dd21e2caa7466f838a0e7a32ad4190d72197c330848708fa120c60f964314962c346088c1913ee27d4a0c87eb0fa2199411986df0dd2195436b83712c76084c54782cb058a0adc6a78d511a5e354c68b8d552c4e19bc10f884319f2309408780a52842551459f85732c7d590e52594190cc2199411986df0dd20ad435c82cb2c775304aba5627836a0782b11ca4b161955d69998c24a833292c1bb4c2ba62655d49664a4b98561df491c8c2b2832588c1b78359057e292c36b88170746197c1e18b3f182243cc56b5623949656dea608a8ea81b1b5c40b816b102930ae5258c2b2df63dfaa04c65f0cca084a9dfcd25189212c4690517998b212cc6d44bcf99f209ac6804a6ba2f20edc1d78aa494975b1c61586b9179e50341b78ae1296a292c9df8c2b0dbe1b5ca048a6b2c463652a04cbcf281a0dbc5708a4b277e513c0b286e90f1636541cf9361874a2d225e7ca4b281a4efc61586e90f1656dc5e7836f029a4d84a0494b72c1e36541cf960587660ea455254098a3e50240b38dcea6c3503461593bf149656dc35c8bcfac0a0de42419361091257446c48d7d1082036c5e7854702ce3632b02d36106f23654ae8c6e90f16513c1cf932700e6035485e55b7ad8e56dc525940d18560dbc23f94b72c1e120cb0255b79496503461586df0dae5744b0295b706de588e3ad960f8512054c99f83ccab6f5744b0293bf1b6232ac525878902d615ac6e7854f2b6d581652593bf18561b7c3c5865f0dae19946ca83b307520ed4aeb831526961d6aaebc6df0dce1e2c36b8aa52aba2962ae8c7892ba212242b48f7eaba31ae4615557198aa35f42588d84a64f0ea41da8a649497292cb6352cb8df65d32525d571281a4efc61594b506de292c13183cd25960ed435c8d94949730aca069571296a1ba436b9327281a0dbc9df8c2b079a2a5435c8a4b1b2957068bd8c24ab73311c67c826d19e951b61098309052d5036a06946d28ad56a66578c6b0306335aa3bccd919ba09b4622534d8f121ba43c586d70cca198c14a816500e6054c9a6546da81a51dca3655a380e60a62a36d46d19fa104c680546d883251b2ac4d46d1a0151e61b59478a8ef30ac16494770f1655c41e68313029e03540b2917723fd55c693d933ea81b51dc615941905925034ab88149267d55c63c583cd02b60c4aa06cc2b283255c416482a128ee1ba43c5830f281a4b2c5258d5f080e35e2965c65f152a2b845a483a725963472ab8d41927021df43c5912106a1554654a83a71691553e93d839eaa5310dc2b454b78dbe1b5c3af54779856197c33294190592084a38ec4910e3951b620f8d5ea83330ac36f86d72f0e5062a31c6b90fdd51863be87f09a2b34543368d38a8331b7c36b875aa81317dc8d8917aa77f5b1c61586970dbe1b5ca2d8758a7031df43c5835305424e029b3d47719e94cde0ac814523fd4c9e1648294a5cf1b5c40b52cb9862080454a46898f6a1a224b5c6e70dae25aa8d8c6650cc646c2964d66d11c14afe16883ad05f9499616888eea46f324c2a58d4ea42b1b5c0af8161103547363be87890f161e0c0ae814b240530ae61586610cbe473435d94b506de307c6088ad710863094a608a8f05960b141008d16a39b30ac60f865f0cc2304460c869910862114612808d29820dbca5a8a8f15ae0804696504182c2133a615c77d0cbe19848208c2a985f1df43c4878b0f0606c40d592029857307c3be86d7185e205c3f78815185635cc20f81631a2530ae3308c2aa363512488951ab8efa1e2c0f081b528c140de0a780d702ca47fa615cc2b0d421a6461a4c2b8cbe19846154c2fa06e308a615cc2b185d45de3be878b054a0a8c1a842838cbe19941418212a29f0804548512183620782888c24d05a2106c202971523e543ce16887a1049a08048f991bd05f94396694866d1b59424e37387890cbe1b5c331847f090213542b38458a107341462c8ce7013a041c8bb50798efa41b63f9905ba8da023282cc0b9296d410691b86baa06f1df43f74f7faed602326b8c83b0119330636e86e50eb5308e41c8c229843019c0464c1b906e2f1a60ac52f20b92ff609595c097bf40dc4084bc58b861fb25cdc30b06e12da639786db09da1d6259dc47b090a1402584d0f108f241b2569d5a720d656a2545c6af2cad28ee3d983d9234126b6ad9932a9307210404644b782824cdc3c0878d2ba1124e24985da895b12dc256897a92ff1f0c4cb40838092020a4b6c4b309c64e1a263c0b101e910a624b84c7085214124b0c21b2b4524ce4dd88df114f0f54966483584125dc2417c35b2b1120763d896fe8783)) (q (ReplayFast.packedGroup 6 0x36c43428da708f611e46d58da902164a7c42c54bd90e629941bb8d39006a00ac04a85b702f203ec2e294c2a35752346cb86e90dbe0afc15b81c7235634e411b8035005652f4682810710b152f6a468d970dd21b7c15f82b7038e07828d5c0a323555236a4686df0dd20f3c15a548d94ca34e401a897300560dc41bb948d1b524a7ca5e94c39b56042c21f8858a97b36a43e8847b0fd6369c6d8868504761d0c353548d8efa4eea94fc78b0cbe199405280a11a0a31649a5907e94cb34e43be86df253e0ce46cb948d14c9525e05281dea91b0c6445b948d0086042c6d5847b1b4e5484a49c4891b61523619c8d97063222dc015865f0cca10fca468db1216608840f18d2128ce084c184926f1afa525c63e8099012a524aa4bc6610cc64164673837d166e1a146d384fd0b3e11d2a46c319006a22dca46865f0cca121c6d488590142029ca49cc592696353a21fc65f0cca08d411b823b1a42353c6d88283269610fc62c548daa6e348294fc3191a7200d4444802b0efa1e2c662835701fe52b49188d4f046e05e40f08d050146216291cc5790b0236ac23d8da6a463518c902c179030646ae0f08d04a23b1984332823305420cf415183191b2e331463e819b295942ce01a823b10b12d1601a80331a720cf4662443f818a10fc0328b4506f252c4606c6b905952d163c5865f0cc20dbc18a86bb0592502221fc9391afa1064682837708fa1f443f58da71b5610fc6d785bd0ade15ec66283fb836603ea1b1c163102d0bce0508da8800b107c682836307f642cc5a2823905e600141b6848711b236c445a82270d0a3032859c10d0206341466280b126b24cda455c0351a42524c0f1923087f70d8c11c80350dce1ba432f866506320c8418d8cc51b2e02c426390bd115605e40e381bd00c6341463e8ce72696043485994c329264a7a002cda906b21e2c32f866507f60bac00280a50142341462c934b02be0c3a859c09728c50d8e1b1841f1a090d8e1ac88db193e348417b810906c5236e3c582830622519a1fdc23928ce34840f18221116a524c01a88db193e04241fd884e91b7519c69090b31a0a0bcc11c81e3044222d446c835911b644746628103168a0db288ec4c7016246ac99b48dba8ce42cc682817911b602c40d7933691b7519c69090b31a0a08e40f182211176223c662810301ca02bc46d905319cd42ce6d480a5021a34840f19493047200d491848db85e6236c1b1cb4506c5357e055920485e70baca338d2105ee0bca1b1c3fb06c600125a2d0b309121f7c6d548db8212040c64f8cc502b2051405891fe800b08e401a836d11b2236c45a8221000a44121b1c239006a0c841b188ab198a02a40588c9f291a48121fdc239247234840f1841d1a9e107c1fd8d05116a2d141108cc5063644846cb43fb883e34141fd8c7d012a3164209934c91570c64190831b198a365c0d880f485e70bcc64f815b1af90fee20f8d051156357c46c92391a4200fc11c82a51b2e0c6c1fd836d1afa0bdc0ad8c9e9abf48e4690836b1abe080c66282c31a9e44746828405012e365ca31c2a518f944769ac8c7d013644746d45359835e078291cd2391a9e028c04f840f1a0a31649a6c15f1af948e614184131af9357e1b2836b047234840f182030442098c45d888f1abe341488e8da901423164820809b18f9410637386d720824dca88ec48721671f746d84d5f8822077404e8d7d295a31640b28c9e9a8f0bdc698d4671a413466a459467193e0bac67ec107019532eea04826300d5308eb378d38981b11e46d34b4584720c841104aa5825242f2532cdaf10622966410813c9497025c0518c72948f1ba436b95a2942b20ec6064a098d360232502d11d02f605f46344655996e02c4649413d949659bc52c83cf0dbe1ba409e82bd148e588c32a878b07ae285450483a106b6416465d83231a6104f652c962314ca0f3c523813d0caa292c36f86e90cc20f445528b4907660d6c6af8a05168a0ad415c8d4720fa10249a681af19f9299652c83cf0dd21e2c8594a47827a29641e78a4b0dbe1ba43308a4720fa0ad45329408968b04f4532c2c91845291e525966f0caa1e2c189962314b20f3c36f86e9056a0af4829898901aa42f40458a1587ae0f4450a413d94b2588c09e83d1148d04f6a60962314b20f3c32f86652d36085c1eb813d264e2822523ca59080e588c52c83cf0caa292c36f86e907ae103450a8cfd2cde0af469881af064632ea502ca650cbe2d1432a8665042e3464552413d8dd21e2c52c83cf0742588c32a83d7148e4d6409e8a04948f197c9938a4694b3588c52c86550efa308ca318a592d8d308e32a8c230efa48e2993c78b2c854476658818f18d9414e332866300b602cc0134d79849a4472661d06920a5296652c83c92b6e197ca6086550cca085c56b93592dd1296652c8d791a5e330c65f86551abe292c1fc81b1083e3402661c6551abe292c3308665064208cc69a4a599986296293dca6b16925c5c5704a59a4f653049938a59074e34bc552532787620e946978a64a4f749ec57083a51a5e2d2293dc3b3076a0ea4aeb4d61996a33543428cc8998719543c583110dd249ec1cf8cc307524c9cae885cf168f210c5a34cc38f161ba493d839f0caa0c3c6618d611691330e93d86550f160c3c1d38cc31ac35304a044cc38caa1e2c9f590bd1496) (q (ReplayFast.packedGroup 6 0x460a528ca4d1a0a001464f8a5102d235f420a83ff253e353a528c005193e02c4038816723fd2936002815d193d21de8a9949c8d53520c207c26304e2502469040878b72019c2de4071800a054464f400580e203143c580050626236c6a7841d1ac5001600280871a0900163548ce7015a01c46b1810910ee032c43e88930dbe1b9c20780051a7259bc9c0917703c231f40bc81b301e640c402781211b5e2c248b6440fa8ce34843548ce7015a01c46b1810910ee032c441886b1a9e103c62c826d1429103e6a780711ac6057c2078d7c942b012c04f806a90ef01c46a38d628d5301c46b180871a0a1aa417a81491af91aa60438d0500e2031437387890f161b5c33286630d52316450a8d21062621dc6be94b104e2052ca248dad0ad6135c5298a510bf2293250ac0871a0a1aa403880c50dd2197c36b866511b6285410b8149052d2856038878b018a0c4443bc08710ed1aa604381471a09021e038841f1ac501c63548d4f00e2021a179c6fd280107ee26d845e80e31aa46a781fb00e20bcc8a980c50dce1e2436b8149028e052c6be8c5909ae36b42b5881b04de027c035804918fa55f42f691668d5307ec179887f0cbe19943548c5900aa4d2c0a98d211afa0be40a38cfc8d5307ec179915314ca1aa463e804900d6098ca048d2104e235f443b8a6505e6454c3548c7d009201ac1318071281234842438db104822d1401586df0dd2041c42e910510ea22342db911d23560af2354c6a903f60bcc43f805b142a33f66828107019602a485e4a6583f6027404a8d0518fa28560d481e08d5307ec17594671a420be46be86a9013a21de0a48d048d5301c40fd82f322a61df436f86a900d6012463e957d1b5e20a409e8821253d1aa617594671a420be46be807104c6121c165873f040236c412081fb168a00ac1bc87d10292341408386a883f701c443b848703f636c243bc2f319ce02b4038887f240907ee179915319ce21dc62c8a151a9e01c467e81fa942b027c532949c83f707ec68282eb28ce3484673887718b22d14179915300560de41b887d1142a025463e82a31a3352a40f04a1584825274131820105961cfc35441fb99ce21dc62c80ad168a01c4179887f22a600ac32f8107013a527c68c80cb04c6299469082eb1a9e08040fd8487059636c439f9657260604f450a87d10d5121de6738d3110ed2d1601a8b45184534c6918934d015a0bcc43f80cb05d60be4698523199fa01c2902c0cb19fb042c65dc4851b5521de0388ce7015a0bcc43f8d05020e032c17594671a420be46be80871a9e121cb2b940d2c1d10fe19b966e80e310fc6a78071010f10846824071887e353c17988ad010e34e443b915300e231640af84171af901c60328a65293a01c46739179029636b2532c65f0cca098c13682131a4110fe17988ad010e34e443b9153087e31f467e8c59009232ec682806b04c650245328d20997710fc63e8cfd18b2012417988ad010e34e443b803522a600ac0838cbb1a4208d442e88a103be06246cb91ab82f248c40be8cc52bea339a67ec43f18fa0bcc45680871a7221dc01a802b0cbe19949a58d21046a33f40a98ce7009e057c682810702fa550267ec6650cbe4d2c690843f010e34e417988ad10fe031436f86e90f1635f418a82f9294e098c67e805519ce02b406580ff198a426c15e4cfd8dce1b5c03c84cf02aa05846738d05115702b467e443f85e622b40438d3910ee21fc8d58d21087e341408388ab00a642f405490411afa420e17c80caa0831b9c36b828902d6133c9b948ab8056021c69c82f3115a21dc8d58d21046a00d421f8d05020e454c62c90411afa22ac131908325e245e40ab8dac9157348411a82a50596365c455831906ee470c1ec813ca3570bcc8a9865f0cca519c109934b05d6098c62c939b293a03fc6739059198910fe17988ad010e34e4690843f18b229965328d7d208309c4a534a6598b20bcc45680871a7221dc8a9814902c6339c6d691792a2110fe0af9041087e35f243bcda90cbe1994053809b014202946a78c7d18b234140af934b208235f4690843f84c6529a043cda9010e029c04d8d4f054631f2043c0872cde0cf466280ff066e365c5a2802b220a223488e840b1a9d021eb3783371b2e0cf4662865f0cca10fc446887714ca353c1518c7d033616dc0438c5909be4d2c6d38d2108fa09046d84a65acde0cdc6cb865f047a348484e830907fa35f221fd66f066e365c19e8cc506321b7c374911d295a353c15c819f032209146d78ce71b62511c6d38489274636aa179c02b0dbe1ba444482f32cde0cf419b911d06322d146628d971a9e52b415c80ff033e06446d78ce72afa511c6d48da7014e4e8c42c8dab048a524a179cd392356331407f843f005600d442c8a65018a0bcc62c9463240a36a2a31c78b0cbe199405380a51a9e34149a5815f210148168d58cc51a7222dc480848508f2121c6d58da71b6215ec9e58685002e118a179cd392356331407f843f006a00ac1798d4f013e2162179d1ab198a21cc1798c7d012a48142db42f385e64a7e1528d9685e734e48d58cc501fe10fc01a888900560c8ca568191033e339c6d7957d05e621628d5d48d1b2e46ac6a7929f18b252f4a31529fa356353c532837106ee34e401a88b7018a00ac3c5865f0cca4d2c690908103c608d484282230d72) (ReplayFast.packedGroup 6 0x22248a98c9e85ef1b9c22d86df00f6141437482b91aca328c6e1877d0f16197c33088db1a4a0c4c17b8ab1155e1a6c55984810fe52ad665186e70dbe01ec2828c9705425b443308ca3090236f465d8b850a922ad46174cbb8f12159c0b08c2f985e078264bc02b1b8600c403d8d5317de091464b84811b7a042c42e8869193e31f49e18ccb015206c4aa34c9f8cbe198c2a1854908b236fc25584cb2a7a317264bc41d1ac931f607f971290f322ec43c4b45832a063c62b912118852a7e23f8d0894c30cf4b374085800a0214101c4810906080a042c08514c2001253acdc70af63342530c6e708b61b7c03d850d0a0a026c018877d0dd21e2c32f86650cc62ad45c984810296058c0ae967900c60e7c59584590c2e120c8e680270152293c13181e1224205e407781b3106204f45a2804900d64e34a6c4a4f8a861e2c32f86610cca084c9be8a6114ea34746938a4f29c2325ca51919c94eb2a7c6c48d9504825382530cc411936323c1388a4f14ea0eb45304b2b80f62e4c0a586e90dce018cb3c86650cc6473401384ab0efa1b7c0f0912102f203bc0d98831270e2d1409e4ab58dce1ba43c5865f0cca051c0b0921502be05641cf8d8d194e3164933937b0cbe199410b8a9f1a510216373845b00f6143404d8031000a1b5c2fb808516562e4c0a3815919163164997926718f92a7e17c8a4f953e2ad41d78a4e98fb197c332866309061204013821319e633b40548cd90216152412093c298b31e2432f866308b212042b34b938dce197c36b866309aa116484980d7266d2cae66b8b2b0136311c02484b3123a01b2595c5f70dce1b7c03d850d0a0a1b5c0a9881b173a054c592c80f1a012aae2c8864a810b17dc3c486e7022617cc027845b0dbe01ec28685050136197c33180850956116424184810ace2aaca6c887b1246145c5c885fd0cbe1b5c330903701ae206c99b8ba3174e1a646894aab8bee1e24331865f095611642408567155640dc06b93371a012aae2fb87890dce044c2f986e90f161b5c1d1839f10362aac595811917252aae2fe8b2501b60eb455540858136013c289808512352d7e3ef808c968b45a46314a658af64612529cdcd1b6e16046684a19827a1df43c484770b5e45a24b5d45512d615d42bc8cc892d736d42c08cce882302e4a2642039a2634343be8202881f2d7c59081191431080e3f680718fb60232002c005193e10442b780711b56080c0a8816902ba059c6738d7d1a0a3164087840f293e21a449d80868407001464f8203016201c43c48dad0aca46c44b54203882201c43be86e70f121b5c66285ab040629946d6856514a6206c847916694a701c41018dad000a327c2088a650f1215945a28d050ade053c0b28a5319cd01c620885c100e1294e62c809d230501c620880710b2233141018dad14ca1b9c36b8c7d082201c42c88a5319892d1637386d7168925ae36b90bd01ba25acb03916698fb459c24284ce94a7080c354486594a20232208c005193e1044ad98cc5040636b44328d3914a611ec6d384891b621a145328cbb01ae31f2529c005193e1044ad98cc5040646c45294cbb8dce1b5c24284cf102a459a63ec005193e1044ad98cc5040642f44b58dad0dae198440a8c2397f22d942fe8c1690cb001464f84112b66331403886610cca2994432823294a7001464f84112b6633141018dad0dce1e2436b856514a634145a2c15902b6135c40d916694a71e240028c9f082256cc66282030aca36ac6d680710dae19845298a27146228ac2fc857b142e13e46d34203800a327c0a8820294cb001464f86650cc646c4a24820382ba339c6828a5304052196ad9877d0dbe1934a358337105510460388005193e1b9c3748411016206cc43681cb039242f46828d9700c605941ff8d7c88233314432841119cd21960028c9f01662a92208ca6500e2001464f86e70dae044c208815d02b2056c0db8dad09ae206c8b380d723fd10460898a6502f201c40028c9f0dce1e24374878b0dae19943318d050202080c6d6841102ca35f41cf881b10ca2d146d484cf22ce077c06b8565113a11ec4388da729ce4b0463e4b4588f2369c8c1857b1975219633080a50146025c6d48d4f18fa11e40e68da7090e365c1518db106fa34e43428b36882305e46828203022631640b9809d29a20c642088d630642308a208c0051736327a101c101015e001464f816902ce35f462c804b081e527c4348865111622bc44980e5023e0c641d284112cde358c69c948b04063482532c179000a327c2e5812d19ce444c057816902ba059c6be8d0518b20274207938494a7001464f817b0306339c8298c7c94a3197c330947c949b02c485e46a98dae2052038cdaf00e236b43548ce70b9a1b9c3c485ed0cbe1b5c3328a4d2982581c5294a4d8dce1b5c0388a4d09ae36b43c485ed14a2459a529c2171a422fdc56582011505294603887890aca36b43548ce7149a1b9c36b84d71b5e17342f68b5d090a45e2526cdaf00e236b43548ce70b9a1b9c3c485ed000a327c36b81651afa206c4078bfe8d53001464f86a9029a3162354c005193e1b9c3c480710bda36b436b806509ae053c6be881b22ce036ca5896ce80e336bc0028c9f00e236ac0a8816902ba059c6738d7d1a0a31640c0810f0d5101c62428daf1b52293468280a500e2339c5288cc52472)))) (q (q (ReplayFast.packedGroup 6 0x460c66c40039b9609046934001800a085423f80710cbe198c0008dbd1b9602940018563291e116462f8151095633b4a888ba710dd000e0008beb1b6a41e455a8071000a085423f8dbd014a197c33194a5194a00ac9cc885910d221fc001854308b212ac265891f18bd000e0008ca500e2529483c8beb156a001410a847f1b7a02945d58ced0006055462f4003800201c4002847f294a32946de80a520f22fac55a8bab19da00ac42c887f1b6a4e6445093c5299a077c66780a902f24164aa38c830312367a000d079000a08545f58a1900e2197c3318001095611641018003156a043c2a18359170a2de2001c215000a2fac00084ab0406197c33184590ac6150c83c8ab5143201c4087866102aa05ac30b8d2f1276322c64d89d3000627c44e689e513ce0eb41be869b019e10fc64e49d3956a043c8a4885f0fa252241ff9353193924ee087802b175631f48a48ce3195e1f441ff935319c9080e32f8663000a116423f80710dbe1b9c3c586d70cc202940518ab12922354c9b982a302d6185caae96d11b0a2cdc1d48c168003001410a847f17d601c43308001014a028c55894911aa6132c15196d116c9000610a800520f228645f58001156a01c40878359040624ec5c28c2f10b201148a989232a2211fc9c88ba2927701c408780050cbe1984331948f09962cac65084591142150c49d885d0b7211744e94c2f956a01c40878359170a01144918c2e9657136c002847f00e2197c331948f1946328426f8c6705364e0a101c215000a41e450c8beb156a01c4087865f0cc600ac42c804522a621fc491891f185e132c22c854310be452459587d10a321cfc34f8202985f001423f939118b9247e83c877d00da003406582eb0fda0de2000cab500e2043c1ac800508fe197c331891f0a8611642659491170a216402291531246144c6d98c5d2a2233ac036953d000232042bd905919952e16015802d00522e146204ab5956a2984a38491f80e2043c002847f185e31445958513123e24eca964b2b8ade01c4087800508fe1b9c374865f0cc636cc01b85750af63704665886d19d62eac651948f149a2cac0314c51800a11fc038878b0cbe199405280a3156252446d98d531656132c9a5816b1946349418a8d8505f22a9a617c10f0b7224dc47f8c2f014a028c5588db31aa6119415196b6985f16e449e8a51000e36ca5f5c47700092866002847700e2001423f8dc3014a043c32f86631b7600dc5f58c6500522164022885d22a6248c45081df02f2286422c84ab00da54f42898047190e136c0494a1980e2043c002821508fe2fac6328dc3014a36ec01b802910ba22840ef817910b221fc2a1856310be32ac2b78a19299a02a407b4beb9b7600dc0388005042a11fc6e180a5021e197c331948f099632ac22c802b0a86217c42c8a1910fe1044a748cf2975702b49e14ba792464e425d1cca302a233aa5c9c6610cca522c8ce8d23046615ec19e8cb2970b3124a458c5096f3441449e952c965715bc2bd8575199637040e495b294a3144c8a285b8948f05f4a734215800a120c002847f0429228e051809d189920e60878101199d08560388839156241e40028215148e29446438dcb1a5a356c018810f005a08f488288a3127a10240ef80871b4a05e40c1856f26aa3352528c6df0dae291c3ae877d14a21fb40464a478dae001410a8839148e1b7c3ac82ca96530af419e81ce948f1b9c32f866324ce116462c80d7206e291c85e4839a0f20014038847710712ad601b80351a7529d653a8db690731df436f87890dae47e440a808d0eb230845288839105220ac0e68ab50ace035c8299547153d2ad65e1883f178d085637387890cbe19943318213042a499c9468458956705f48ad957295630294a594aaf97821a6c5df4a9f99e6370c66a96251433372ca5d8dba8407197c3308b7716f21a845b740859a0633d41518cf703c602a464687890f1632c4061832302a64f1c680887d210501c6042800500e2080a419c74328bd01c60028481000a120c0028a9f00e2545c36b86df0eb247e450c877d0dce20a409e84770a0220ccb1d883917552a960d795b2943311fc240848300e21b5c36f875923f2136c23b877d0f122a940f08515036e06bc55785a5105228644b58dc90fb62faa557d67922252a966e18dbb09ba545c6e84071990e47e40388c82810b0214002847f08ee120c55284810dbe1b5c8fc8aab8eb22192552cdc309be36ea54fc47f000929ce1ef813c94e335c409e4a4f8a2a078248dc4db22d1236e62d84e518c50bde0dc882a810b001404282f708ee341a17bc00508fe0bda28ac12715490bde002848300f6236c17b807b0dbe1b9c3c486e90f16197c33084770a0a36ec6508a4f02c23164255814700ee057c90a85f319d236041cf891b0a2a2e9c59b83af14e5246e5d18a71075e2ca228ac02b013600c434c869d0a2a450c48d80ff021621c46648db526be05e40cb8aab1b71293e03d847719421b9c36f850505ee026c018865f0cc6316c0248a9f18b212046da810b239a052c0b191ff19d234bc05484590a86185c9ca8a4f1106098c435806a953f1b9c36f807b0a0a2caa17bc4771b65021603d8005010a2a7c23f82f711b705640ae8b9285ef120c23f845b0dbe01ec3748ca3156a366c17b82bd2cde120418c833d1b7a332c0cd93a32726) (q (ReplayFast.packedGroup 6 0x31ec10a841114c231ac3f98c75024e05fc3f08ba1148611740798be6842b31ec6418c7f03b200043be87890cbe31a42d5857b28e606146338a2d289e073a102c09700e21214641847918fe000405b8487190e199432f934b18de19b43be866118e21a1410287ed184d081624387db190d049e6418c870efa197c33087f318ea1f8461340cf890a01c433280b70cbe4d2c04b8c6f08f2033c20884db18fe00042438c870cda1ba43c586610a3a049c530908518e231e41cf94df0d0a240459b88ad29960eac1024127812e01c42438c870efa1fcc43240cf812e31fc0008487190e19b43be87890cbe31a42428c830b5615ec5ec40cb807e033a038c4790dae02dc065815302aa206c0008437289e1e242b586e72afa17b4208811300a642f405482a3090e199432f934b012e00fc3be86610b5e049c26d8071042a10546448ca9191e3244650866d0d0a16045f2421599a237340c38214882b00fc000865f0a9e033443e888311fe23e420a8bbb179617f42234415800210dcb3694df1a2901c666a8d2d00e232ac6ca8dbb030e160417c938a824f014c85e8127012503be3d982d50711032e02990bd016e0a8c24386650cbe4d2c01c877d0f16105421f8093054a2624264847901de5194065968f1a56296468f40ef8152000437387890f16198465780c3196632d46648d6102ce078c21293cb166e17cc22f88b681970004264866d00a610fc05b8093217a0a8c3be87890f16197c3308a4d28ca03bc1c9968f08f204f40658ca91922158c65040cb80a6024c3be968f027a1e2c3c48393000219b40bc90bd01520a8c32f866101960be42658d911a6a36042b1cb8d0d0a300a265c0010cda014c85e80a9054600fc0b5828900f212ac26588fb11fa22ec44280cd0a9e35046db81e32795132e00084470882153c2128db6819700fc020865f019621f444188931162532c1038cdb1a86003c5c68120899302dc029843f054a024c20a84870efa33546d294652d1e29646e8443f882a014c85e80a9016e121c332865f26961df436f84db09ea13cc21f84c9054a20c452c8da48993199405b865f2696121c02990bd0152105426d84f509e610fc26581810991132e151800119b6336467494df03c6241c45d93ca8993199405b865f2696136c27a84f30f161df41518041000210dc36f86e90cc20a9441883a1012204f42648d150cda59b4a6f8d1f0d0a241c59b88bb07be089a264c65f1469117e000802f0cbe19840f1866d10920474601443f8f161df43c48393016e0a8c01c8001005e1ba432f86611a8634ac6788cd31b7237440f1843f084a19b434294df1482300c48081c710920e8408e8b40887f05fc1528da0882b10540bc817b030e4e0c27a8cf0819f033c0734415816e014c85e87890f16037c06182a5082a02a405b82a3007e039423c843f0646366413d84851b3d10fe0548d3b04f6121469f4415816e0a940b282a30cca197c9a58041111e22ec20a843f1a6e0ffc69a443f8cca197c9a580410646347c0f184870446369423c86851b31105645d841507fe347ca9b8d36882b34d4a9b8d1c842b037c01f800109b613d42798a531b6e039c21280cf911a241422f40b7814602943c4878b1496228c6a98053217a02dc06f80cf1aae05540b380c2819f028c0528d530002033c2a384851aa9033e4518a4b0bee014c85e8001086e1e2406780d70ad5033e0518a4b114602946a980b703ba289c2fb80df00a642f437387890f161b5c0678d4d0382073466e80c30be635642e6816501aa206c6a58ab907662ef2067d4b9019e059464940cf81be1e243c580c52d8902de02990bd000210dc3be87890f16195465b80c50822519466e83931ab2060406794e910fa224c10a856b1aae173451280b701da071c57883d11a9908560ec816b2832352a067ccb708221e2c3be878928ca0e4c02990bd0caa00042a1854f1aae13249b994c10c3501c66798c872afa3742002d4671891000600284810001000e056817d27f5000600284830cbe199483c800100e2372c00182450476355469f934b0ac659ba038c0cf000241e4002821500e2197c3328663082a0914120843f099611642a1847710de59bc19b8a611142519c9a5830929723532450cc8f1a3e32cc69180ab030a2992437c65f0cca35149a5919c887f000420a823b019e41e4038843f019e000420a824120f20914450804114c221ba450c6e90cbe1b5c3328d1728da519a437d66f06320cdc03882a30ac6323c6248d1f196631bc0c285b720be52b22b1c65f0cca084c14194b50b9e219221fc43f0086010432f866519223514625919d196a519c10982eb04c64e6c44f81df0306061463882a51a6d10fe02180410cbe19945308c9118964674a33821305d6098c6a2939b113e077c530919d050634d41ff8d3702f20a84afa8cdb02fa0a946384415819e0004021804120f201c4374865f0dae1994655843f28ce084c175830904c6365420a8c65052e4e6c44f893903be05e41ff8da50ac64d549a9856f0fa216f22b1ccd503060a946434415819e32ac0389079000210fca3383091b2a197c332934b082a356a21fc043008201c48ce966f066e0c6419e8da519aa06148aa4203913a077a067c00120f2001410a847f00e2522c23b919d02a259bc19e8003153e522c8ce966f067a01041208b931966) (ReplayFast.packedGroup 6 0x5546468d0f0ad602ac2a780cd10fa23fc01c8cf90132029c6368d0908f255f428a8d071a224e0c212858103f500e600c8d01191a001400084370f16197c332934b008233d418a807118d9004e009800500321e243c580c300d200e4636809b090a342201cc7890f16030c0098005000210dc0b092150ad600e404d8485019d00e63c586e902be0e7c3c486e702c217cc00084370ad601a432f866518ce00e49a58c73090a2fba01cc00100d20584642854f02be31e490a878b0cca198c83f812718dd004e0028001086e1b9c3c486e90f16197c33286630ad2004c9a58041010a030c05b816102be485483f85f3073e00e46418c67190a31e4637854b024f0be45508ab91582009c1d785fd00e601d453340398f1600140098041010a02dc0af878902c2199432f934b20fe485400084370ad2026c06784870072372c6528d271b12371c33682f928dd033e3c486e70be6000421b86d7099e459c6df40398cca001432f934b0f12000421b8569019e11e42438039194e323ca448cab0a8e2eca01cc001086e197c2a580391b763604691966d293100e60558038816f006401f80011a1a32346368cd70a9602ac04d8a05019a342443e8479110e09ec68340858cca197c9a58789000210dc2b480190f16051c0a98d0d191a33d46368d01062a152c038c2f901362af4684848726cd010633280050cbe4d2c00c803f00821e243c580690186051c1528084802700640098cf91a1a323405380ab1a1211e468380398af600e2009c0050f121e2c0a380c300d2004c05b8c830af601c205bc09b0132354c6aa84790af63542038cc7318fe11e45f740138026026463380ab0072320a034c6650cc64b0201cc0010a961afa009c001086e3554649923701561afa002c019007e000421b87890dd21b5c002809f00e202dc06784790026354467c8cb71aaa15ecb9c803902ba058c6499237052e02ac9e6806914f100e600084370dce1b5c26b80391aad004e05b8071000a025400c812700260c64b378205196231b467b832301d70a946814013816e01c423c8005012a006401f8013054631b46348c8318fe15ec0f0817901d62244074c941010d004e09380b7090e01c423c8019007e010400081dd040a343467b96771a0e10942bd846301d2241c00994d2840b121c3be878b03c247e41bb835707ea29c20eec0b7090e01c40678479000a025400c877d0f1619846588c691ac2589c0f08357036e25ac57c4127816e01c43be848720d9033e3be878908f216aa05bc071000a027c04a80a10032342464080b71aa5032e3f88b5e816f0a8c69e8dbd19961df436f87890dd21e2cb1381e11b360d5c0db81a9064637042d48831074215e457183d5027901c623d8071000a025405084851902006468486df0dce545c2804071890a0014050809f1aa6025464082a31a7a00646848ccb0efa1b7c3c4878b0cc2122423d96d12c4e07845278d9b06ae06dc1c983231b8216bc414916d160100e625a854716a100160028c5b0032311c0388039036e30fc04d847918b900e6038800518b61df43c480390dce1984331847921e211d201cc47b0b510016621877d0f12116c01c8c410156001430e85af00e2160430e8001084a116c00c8c470efa1b7c3c4878b02f2032c46d8c3f036a06a44188393123604f2002c019188e318c0028c3f036e01c600c81e1188d001601c8c41000210946218019188e10dc37387890dae026c04c8c5d189a121c6328071000a15ac26b8c61016e19b46249409050653040f09167025a05d205bc0010a9e110c47e8885273d001600c8c47188200fc0a58163188a31545a2938b05d60be400240718136033c62e4039988600e42c0857b18c6317c0388c3f0136121462e403980021094621803918ba026c61f9053188a02bc05b8c6309ba064c06540b7813630fc038c0192a2e311a01cc019188e310c01f8039187e051462280af168a039c4488941090a021c62f40398032311c000842508b6310c3be87890f16414c62280af2a02032c26d803918c616bc1c9815d000210dc3c48c61090a173462f85650a8e2eba01cc77d0f1206dc0ae91b1090a16ac32540198002027404b80b700e2524461f848705463194625847918b610943428019188600e462280af02f6049c231850928e9049e23c8c5b019f15ec2428c5e8073000423c8c5b084a414cabe8c4118c6061c2c0951f130d006604e8071012e30fc82c8071013a02dc04b8c3f0546312ca48848718ca11e462d86850dd21e2c3308c45003231541cf8b3706fa0a9462b401980322934038809d016e025c61f82a3189652442438c6508f2316c34280010cbe19841418c490cda00e40e381dd148100e6622865f0cc2315c0bf808b1481006604e8071188a02dc04b8c3f0546312ca48848718ca11e462d868500021df436f86e90f16197c33080cf050631243368019054a42f462b83a102fe2cdc52081c901da20c45398b0e803301c404e80b7012e30fc1518c4b1892078c0009491090e31943368c41015a11e462d8685084a00e4017865f0cc2011c1528c5702fe00644268a41121222540e494df08c6048430f8c62819f07640b64071814a01c405b8001156210dc8208d85054a0ffc6cd40718cca02dc32f934b012e00043be848700e2321c637866d08f231fc067848519060814b3782a10632))) (q (ReplayFast.packedGroup 6 0x1854344444785a2111a344c5f7011a2f845ff8b6b18fe123c63e894910a625bc3d887ed0d122a3438288a9182e1abc3568c1d181e1c8464046898d1220f460e46898d2e27043578c170e4a068c34483cf04365c02641c6ab249932064e0882329b60f3c64048a99382196439281a311520f3c1268c81a65a2cf263fc62117fd31f65ff917116d503b611880ec98f749e42b344f189e2192263cc5c3011919fe0f986dd0cfd31d60e584c68a331d2405385188d930e7c9e7878b05ce4b4a362c6c90d8a579a639d51509624ef2090c0af031e04822eac6290ba931c6526931b226931be16b830e98db1644635c1b32b6515e6057857901cd31a604a915b0b6d319e0aa904e98c7074c9b881d081db1cd4ac7847101220fc415e825d04b23f9c01380ed2669317e7ed89ba98b71abc8a894288eef1ddc1c145838f7e20c4357845b0fda16c42c14c598f7e1abc8db91da83471c940d14c578cae0be417795e10ce9314623b91730902169202bc05700f12ebe3d08201175e2e145608409160a2312626c7fb2de5312e243923e988b1ad43ac4c438f7a1fc2620c6b5255930fe014802f0bf2123c37b924f180530be1ec96da85f70f649e4427385a200a4016802b114e238c47088c3119209cc20e82fa984f587c8234c038a4e59225f7c301237a09e25f5c63b216d25ae0d8896a97cf06ac0f04be58f021fc2135c26f04d637825e7c7892e0a00025e5c79921912f164008cfa977b1e1c17382e504aa4b4a5ddc601217e4f221dcc7890efe1e14b70433b877234bc93782d9100a036c54592350ace1e3c3f4833b06ed2ece0f3828526965604383958c94a304142bd84df14a12c863868b208d831fdc360486f8f3e21ba285c7fb0a152ebe1d391108ef3187c3bc4679875a19e21c4c7b107111d560168754974f1bf4b2e4ba38f365d92133c6c304cd2e863ce963097271e6cbaf44e78a1e139a5c6c80524f92e161d590f296f31e7495f48338a1a20ca5afc79f2eb12d4637e9732968b1bf49ff4b418c464a6a558c3ab1561155e37e95de8947155c8b9408f8946023a264c3e509912cae11a95368a7318f4a9844938a56124a24cc663093112de1f784b688df14e423745b7812a16da592c7fd2b612c86398971a93031e7c4c04b0f8e1e58aa580c01d25e92be60e196d695e31ec492a4ae38f5e501a56cc79b25692b06168970c9573019c5dc4ab38f42469a558c7a128f52a8637c9410953f1e5c9fe49058f2e4c3a030c7fb2c7900463738060801700bca7840098962002c434806d001200444824a8bab320ee406d813320ca082486d4a798f824bb205ec0bd06ad29ce0be8e1c94e3125cabc4a678a5e170c2b34a658daa1b6c2824a598f8216aa529c48d0a2201f42744a4f8312061470f4a4d92ea500c8654a4ba202146c397849708fa1402522c51b0e16125c267843700025b2a521d07d0f7e1abca2895ff212113fe27f84fb0ddd29062c880fa8b43456404345998b3222cc07a80fb0b424f722d6cfe70b5928b616b8a2c942b09bc50a4a2d8f9e4bb2073c17b01cd000e04b80029453025c5594a25861a50ac9e04a198316077a4f3c52f0f8246424f2c7cf0b4a16ac079864e8c5718ac3188a2880df09c403744e7891a1c8c27349d38f822f12075c7a10756093407591a7080630aa4c4c787225a43da4bcc24d074e5ad24b5c3392e7e4d4a49dc1bd2be924d608280e6811f09740478062923f143c593491d928641a483b467b8e0e1ad433d491ba03637dc25890148e571e6c2fd90a52b991ac6385872b0a3e1ac43ac4905805e12c492248f98daa20aa46dcdf90962405a458d2cd0402330a451d1c50d5e1f0c8e183370fdd2286422808c91273d4c2108fac911f1e84975486f8bf2502a432c709232920c63958a8a8fe70b3c22346bf8bf61e6c38090a512e9195621e85ff0b5d16a63d985a88b9b1efc35791da8b5f4aac8c490468b53093483745818f3e25e22b1c7bf0d5e1fb228ac7b320dd132e12683a70701132612d933f05be43a411887cd286644e222fd459208d111e32b915c887f440c87a44158e0248aa1ffc197031e3aea1bece430326383214bcf09258e3ac2141d44b0ba908563de9560840b3cc47bd41fb9d9e3f140c28f4683bb1c0c6bc4139825a42ea093c79f242503ae98983ab2c69033e3e782d72c6502de2ff8934813310f48234085aca24ad44d492fa80e354f426f891c80d350ac06e404182720b9cade4039a14215643c740138dfa50ba002c019000210dc3c4878b0cbe19940028013196205840ac814702be3344644856b018632fc2a7806918d2026401c8cb719aa4d2c659907f0cda526201cc0130136121c6654013800a006400084370dce1ba43c586d7002605640a6816702ca335c687881b1a020e7c01c80411a12133c04d84af18da2c94590837d01d5010600c800500260564332865f00724d2c0a681651a021b5c0b3881b1a1e000421b848726ce010423c880f19ae281432f8661148a30a40e782a12ced0106332865f2696000421b8159090e4d9c3c5814d0dd205941cf8d010dae059c40d8661054601a423c967701aa2cdc56c83ad185100e60028013029a00640ac81650f121b9c0b385f319f20264636806901ae0354a3386d71036343c374829319ea2f3c9f14013800a006401f8001086e1e24009814702a6) (q (ReplayFast.packedGroup 6 0xff604f848325450ace33b820d0362009a157c73b1002079c84880270d5a19dc12e82af20fa0fcc15c426d820e35620d8c25d240e0ada04fc2bf01b6150c0d888811b5e32cc6d5874505d60ff4159809f015a0344441886b293a28541368da106121d248034dab8e8a1d244408dab02be36b2545d2a315161e3a6d7cdab110205243a287491b5b105c8034dab910210847b94da99c5a369e0c18ea29b4b33cc83e83149b431d247c64d9b81b22a2c9ee4d99838656126cbc5291a9d220624288809b234c0c07d498f86de5b1a440c88101b611fc2b685690cfe06c43bf8739131e4eea440c4850e7e148430a88809b03041c84c80d29afb1dfc838867e9af3062c0c18f009aeb45d401381e7062935ce0c581831ce1356608580ff1d6d32b6080810f1cdd224eace807321b5220606d847f0ad90d4605c80f8862f036c63d41b18e8a0afc0d8841d11250b1e297928c84df11fc24285688363036c175854303621074744826f02be05240b18ded1e3e3fac04f80ad00960344441886b2a2253cc2598fe308fe3f92137c0db1d12150c96e83171fa21e043c682d7213e41f416383510d1e3b5c6f6826f013e351c0238049009645d47288f1f08e25da2236c3f703c10ff63a48dfe86a3036c0b08c7a858f4fac18b80f920fa11b4b0e41b1836210747cd854301b63a249cf887d10e20bac15f8d59058e3f740f081ab036a3c7ca728e50858f0c8c16393231fa206440a48f1e858f4e7c43e88b506464c8c1108191001e3c7c0a38ded04de027c6a341b1a46a036c1638e730362036c1638e73195a32ac16b83fd25ba0d440b193b5090a0ace3a48e948363036c6568cab057e4d641598e91036203ec07a8d7307f10ace1e782b2858f48d41758543083a0b1c4404d738f8e0b7497648819ae635d47ee8ed703620ff41fc80fb01ea1f1c9ee43fd836228b41a694fc858f0b141fe82c71fa2057c0a48ded1e3e52740568869110203426b2c70b2e5d33266648ad69ac7261c98b939e9ac32004401864c9ab71b5c37384d2860f0c1c3c74d599ab2356c12282371f35356e6ac8f9304763eb26acc239048e090c7ca4d578dde17a4ab74d5185be59f26a7c48f1ef9353671b8f07031e3aba6a5ce9f1e12060c71443ff87fe06540bf81911c190ffe14b817d02f638521bec01507fe05ec0c08e1e802b00541ff837c802b388c74b819d1e2100368c0854b001a00546394d47a68601aa6a2c2f703c1350e3de81e105ee1b54aa742f785ee20a269fc43522e9215e12683a7234a215c5504d3d8e7620aa69dc119128641a4945903c98b71efc62d4d39823203ba4c4c78b131134de5e5914c9a6304142bd85bc8553194415482a5105534ae37386df0a09349e26f952f27ae118202fc05b00be0ae2691c10f22ad16ee2bd80ab0b7534862988c7a9a3f31c45424d178a62128468ac60b0bd90ffe0be83fe9a23389478181831d31341632b82d10ffa1ed4af087369a0708048f991a326891d5e39e8756961312845844cfd8a4a1ee49584cfb8c4225d266cc01d19b133ce0f7823299e329740718a7e99db281c5088a03185628d2675c0df23aa05ec0c18e2e99d3412497b4ccb99962a0a304c609214e1b6ca554ce7946615a266ec1cf03a602443244cd785a2335a66dccdb1baa027c7414cdb8142029c6e941d583aa28fc5f186231801234e16a87b311a64a6266cc01b05d1335e1678ae499ab11dc7a64cd3a43218746384ccf83d6085a657c2d111630eac458426b84d632ba665c62114fd279ea63847713cd33265658621158933163cf87a315b5075666281d5146133163148fd688bf0eac22f4cc38a1e29ba4b1c88f12c6411a65dc7c11f1532de59c891f923e2c72659ccb30e921d147964cb39e261d0c78c4caf9f0a09b46f84ca998222e145474ca18f823282651c1bb02d93286b6187ec993f1bfc913445f85a230ac966869711c623843fa918f11920d6422f4c97a2da45aa649cea7030638c2648c7051899323e15584ef0ddd322e9bb9091233d32261b787ee99030b441d283808beb12942fa4c7d8f1e1594545c43700010fa61f491c2923b0f5c16787fb0a52038c4c988d1266103ae16880ea8e6f1a6498947218892171c2b44689887a48449a242318e6e096c1f28231267e1324ae5805b0579005e34286a712e223fc45a8461002e089233fc6170d1230942fb86170c2a148c297855b0aaa182c8f786890e4231f433f8a8b123a2db459f8c110752195c3cc8c81256626bc311916d132a28fc64482d515ae2c3497e96c6923b2db459f83a9190226bc4d4894320d224748c58a3f22da322456b9285151e469458692fd130532261d4879d05a2269cb0c83d1190f30640768b0c95171a243058c008cff1a243058c010c2a2db4247926d0c2e30946438b0d18fa1c842ad878d0a4617dc5458c81135e26a4464916112865054ba785d9173e28fc089977704c23bec1d08ad702d62a3c1e7879d059e0d6c8f0888f23424de486d8c11043607d433f4c8798fa1a242ad86150c2e182c2fb8c2516da30049368bfd147e5d3c42989b319022a2e1d983b515ae2a2c5474c81984a2f2c608933323265b1a63ec6890a5e2f8a390c6890a5e1c845f148a981f2075a390c7ab011a1ed434485550efe185c60c87ed0d5e55d2344c8371076182c30b91ef0aaa14bc3bf878d0a46) (ReplayFast.packedGroup 6 0xabc6d54e119b6a383e3a48d109be33cfc20e8f4a9b2308540f0873f0a422c94659816f270636446f88e0b82fa36aa6f8ce490e8a398a6c8d3830e7e14846da8d911bf237c2703c7431f8537fe7e08745205937e60be817b0e9238626fbc7491b5d34466888df19be205f40bd8e0e9be338cc0c78eaa9bdb3b2cae98f169b5f3ad471e818f1e19354e0bd8ef899d736ac539cdaf19d629cc8ea4833a8be20cc3a28d529bd3103420f8fa8964b3dcc5924de79e5e05ec77e4de5830a06247094de19e5605ec77a4dd99ec63ad40c88f0c9b6714c4ba04d799af236cc7104dd78902370226cc16109b134fe8d885e91a7d37562f0861a9ba704dc9534dcd9b82059c6ad4dc9893a018a189d07d19e60c4a6e0c6d70dce133a26bc6d70dce135a545d0c1221e2a2a061c78b0f12030a6dec0b101f1082610480269b6b285c2878a209a7f04d42f38d3f0f1d05d60ba85e10c7e07840b6417582ee54140ba4db3830e39a26d7cceb1d4936b614591b49a5711ec6954d9b8dae1ba414c428185020a343774d81972e143c5b14d7d900203dca8980fa8d3f1a8434f8b6e9ab30934a424d4b8e760ada66dcecf1f8a0c8c7cb4cd98db6593a667cf85200e19b47fb4bab89ca54ca545c02721b610d2144c16f051205c2528c10717550706a8c939d03810cce1998cf2942b1cfc6664343830a3a3a0f7c1ef06860ba24f6d3672b722a1206cc0d9047e091c7c848b39dda3bfc3368ebe91270c741918f9891070c741918f32906b285c41a8a30852f352c14b48358bfa28f2061c0c32179008e33180228e430644783471b814a00cc08095352a4916ee1628a028ab738ac0c18ea087ff062c7054297852e0ffc711819b1d2d0ff618d8ea8867f05ec0c281871e510ace44288e90c090a1e6678217038319943c7414399b2050a06ccf8104823faa04fce4d030a3842047c3fd0c2e19dc6d0809f011e228440092fd0f7a366c07a80f9038e4db2047c3fd0c2e19dc04f873f01b60ff46d080d90382023a137c52928d1070645081e12c4e06dc96140d98c2a148423f84f51afa15a2047c3fd0c2e19dc4508da10fa2070404780d90a860bac06d826f050e39dc20c8e7c850f36bc44289410ab60aca137c1c1011e36b46d083fd01b60bac2a18157050e09bc6d7888512823604159cf411ab216fa06cc09f1b420ff445088010f7a0362143c2b31b5e22144a0826d050d0ace73b8e7502f639b2157cf3f1e2605ec7634287850e16fc7a0817b1d910a1e2df8f1484df3a1438d8e7681b3185406d816b00a64dcc6da80db15161c848ba409f87fa185c33b809f2a020ff430b88a1042a36aa04fc09f1b42036c137877f090e294204fc3fd1b42036c19f85690cfe14bc3bf80d9011e070466d861705d6150c45087d125fa1fb407c82af08fa36cc15982871d06392404f8ec6850f22843e8828702ae156c73f84b113d9156e6d78107110a10644a085bf1f6d0ace73b8eab1e8216ec79e4287850e0acc6d583f7039d0ace688817b10690a1e7818e771c663aac6ac818f050d0abe6d080db067e15a43bf83fd03821e2445087ed0cfe14cc3c680d902d60c541598d7500e60aba159c0db07fa07046d0833f0ad21e243c6816b062a228406c877f0fda19fc299878511260aca19fc3fd0c2e19dc4508da10f7a4fe2143ce771c663cfc44180d2838336841fe80db0e7e0a1c0a581e1059607040d7808b0546567486d92a30892009c8ba80c283830a1c1fe81e11b42036c0e085690efe558433f41c183820a1c1fe814b1b42182c30b84370ab600046e6873f059609440f0877b1ba60ddc9fa88b329ee28b419f94330c92075a143cdd51b9237040e08da107fa1854305861701b61cfc50a84830ad21dfc3c4867f219a375c18482871b7a05b26ebc0db062a0f14165471b995a1c6a6eacda107fa185c45087ed1ba71ef433b4dc99b4237226e6c48314a137066d083fd01b61cfc6e08dc98f1a4a8c241878114a137060b5958d06291c6e8ac85be83830ff46d086171142310c33b405b80b607040a14287850e1c6a6ded5610e7655ba6dcc73f0595352e1ff8d4b031206147054db58a6614d46ba88929b67374c6f48dd70b7637926d8c7431d9936be9cf80d302163b22441c87d110621c443595030a1e54f26d6cdad013a02946f34dad9bb2028479f4dab908628f2644c7c319110ff61fe8da18b8e228266dd36326ba3922592cf3f0e863d121fec3fd01b64ed4528c7ed114127b67428e8319b639b47038a511d0120d67368eab0006383a1fec0db11420ff43f58daa8fcf1ee459243fd8912228406d93b50fe1027e0c18d80811f0ff46d6808f013e36bc3f587e701b620d42b48da10cfd20d6241809e87fb023c04f8daf06de4b941fe88351b620f1429a852f01f21f9cab088430842105c51e8b0b13da2f826d8d2e510860b145464dad811e027c6d787eb1b5936be04f848907fa36bc047867f26060dda6d7c09f1b5b036c6d5c4830ad90ff604f848907f90ace39d82af056e0acc9cb4da1aac20782673ccc314d1285640086769103105c7d34835a5ca19de39f883d2ae9023e04f8489013e036c047848319cd023e39f809f27ce48d415f80db07fa1e3418992dd090615b433f816b02ae14bc29a85330f121dfc3c2956126061cec416864b011e19dc35d907d056519de3bf883521b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x393621e8c0e974f2e9c6084e498db61b8c3af4e458e4a1ebc9114e3d906e28f2042c79b0bf60f4c0424e338f3a2aea617c7b3185d38be5858c1707b2068a716c12b2e551406397923d0a0138ae35a91da9c4b10f48c98c109c4303cc70fc3f12065387637d8a84995f1bfc6574e11849a2b8a707c705091e149c571476d8e521c1412692cd2612448c3b6920a939b17fc5b649c7ae4a20524e2d1f729ad09ce4fa89cd138a09cc4e345b7aa7a4e342db4e0b8c162dca6f5c5371bd5381e14e82a70ddd374eaf98dd31dfa060c7334dff832e38e2649c08d00ce2d4a1ffc42508c50df641e8a8e802b0df400a8c93030e0ffa073c0af01cd37f68d891669bf711dc2b54df98a6e415a5dec78b1779286604b8a188013028400440bd8f1a02f2041c10701052c8600e8b209bef57c4afb437d82260df269cc3df1a7137d63fd968098cf319c8264c5b8e12316a2bcc10f0af109ce1d8827281cf0404073462b8c4a18aa656c107195912de397971c893f18fc25b446f893e11ba6f8c6fd2c8137b61dd903a9bcf1e349294071814201c25efc79d17bd020e04e80829717200c5c54de1900a55524bbc6ed12ed37765cf850f16d9374e0c3818b1c3936c651e8a310bf6289a6d7c83d147d36a60c0818b1c5d369e5b685ff179136862f98d998db620526c8c5c5114135f6046883b1efd35e641e8b6c9aaf201496a4121809e04826a9c31d06363b0a695d28100ee459a688c64d0ca21284a554ccb99962a3a675cceb20563804258902891032f649b58c108d3f1a7c44044cd886e000415882ab099933ae6758dfb095e37f2675c4b3096a409a673cf791ee212cc6ee4cb3825630ae09b864c96e74314a554b55966617f459e4b25964a379c0c081871d492c967878eb903263de2440d49516e50ba644082e894e335e4722401180222282532cffd096237d2474c48f0e550ba61748fa68023004490d41c38902121426840c39d8a3ce2008c8a10186004405985c714ca070c31d91c11b31070e82981c311d1299600880c30166171c3de880114ca1ce431d848508f61224695850508660aba532c011018602cc2e380dd0f7a0544400848108f634fc061891f038a192a474c8010f7a02cc5328dd3051653b2146c8e911090046450848500210a2e2f395c6802312240084175954e2d8c6158b1c80b7289c51e85ff142d0046061805b02aa08540ba87450186016c02a87bd1002375c00885e727422c948ef802682eb030c02d87bd100212040aa891f02ea46c42f38cb308f634fa0bac21500b629c448f88270f7a030c8fd815302aa2064400864b05160a9414e828d1a5647046ab405b80b605d4008c91f104e08543de80c31002192c8e0801080b7247c061805b0bce17843de880123621fbca7b8cec80b7247c061838d0f7a209c10a88010c960046008847b0a0a0a9402d883327412c963f793d10f1d29c63de91d0923f1ef469e40c3890a030a3a2c49b2521030e39f80c30e8a01dc165919b123e4c0c07d81e11aa51d160618da10b92466c3de873b1056247c98180fb03c21d14307864b091211ec53882a519d529962e48a0589121fba48fcda1042a1722360c79b0d811d1624084d08ab71e2c3c4920284ff2814ad440c39b42030c2e4426b9b5e09ac0be8da684d738b40bd8e188187030c39f826b05964c842448da1018608540f0826b0e7e0b2c39d930301f61ef441582a5090a1204a20827f0c7636ac154855b0e8a10646d7455b9b02210c5aa843d16d50abe3f780b529d909fe30d855a84d736842428215018609fc40c861119ce192c24488170f7a4c84242891f03c2200459282af0fde11ec532937302da02d49e08a031afa09ac6884d7d8e861d2420c8fbc84ff121410a81e104fe56cc6a9c48919d70abc6d5427f8186368410a827f0c7612140f081752706339c675427f890a078430d916702e256cc13f4d1188323ed2145c61b051532ce3f794f723b509fe13f8daa85d310642098f3683df07bc17481f1056d1d1676e8e55031e3c8a157cb25196605ec15787491b610abe59282af0e8a354a675c28f1b55285627d94d690274e0c0b740c3818622822ddc10119a1030e3de80c3091213fc50a455ba2ce4bbc1528cea89ff0c2c3f7428ba2ce0a2c6ff42a99e16156c0be817b1c2d0a3e6888e0f1bee37e46d4427f9bda1d246f08f6e818708542e387bd0e7e030caf492ef04fe0a9416581e1260603ec1e5861b22ce33aa13fc5c7018657a413f861b102650b43de93030912476a13fc48501861ce413f8d43102a0f2c0b786db26e611ec282427f8b8e030caf49167090a247c3de821525de20040f0816f04fe0a3c7308f6f1c163caa147c80119d64f84145c7491c0d09fe9b9828f04a213fa061c2150f7a1cfc32585bb0bbe35f4154816b10020b2c145827f26061cec03180fb01861bba6a9cd53196535f610a85bb0e7e148432585dd0f7a20049818489123e33b63c787ef0606476a673cd7d123f122441945bb8e7e08540f085bb05120b2a2ddc2150c960784889873f0a421ef46c88815248635f436a871710560f3c48f816f07920f0c9c18ce70d2e16ec21082af19d916ee79f8daf0b75339e3de8a15a606476a48fc8150e2e1bc49218d8107920f0c50a891f195e339a6c8c2150c960784889873f0a4236443f58d7d02de4e0c7088df10842) (ReplayFast.packedGroup 6 0x133654683d50e52184c9e48ad5137e26ec46f8775070a4694afd811316162dac8858bc725fa308222cc88b08b220dc514445981de0dfc2668ad304a6219c22c44cd911613344a28a2986fe03bc95289cd179223acb634945906e13322c7cdbd21421ae4b3244cd86fe03bc31e845997c230941ea8b9d279226fc8c7870d06fe03bc9528b6b08b22f1c73787310592094414981f5268a303c35a919308fe55da22cc37f01de04b40b880c517c230941ea8b9d279226f4464805511d64f9c0468ad505a20dac3cb82fe86ff222c1bf84299c7a28fa1bfc37f00aa03bc21488372b4e2f8c1e98459173e18b47fa83f90b1e11d44a28c1888b3200c68b8bc917ae2732214c3d306fe071402a80ef17c23094546862f049a363c80587312b5609642ce8b6b0e0a4c245ce84a11a2e2f1c2a38cd51ff50dfe44581c501de08b48c380ef038a08b441b837f1a224c046d3437f80aa07141e980ef045a20dc54786511006179c09a8841011a0dfc1fc87c308523f9c3c7442997c610a44e68bc90ace116489895b31eb63abc2bd8f5888531cbc25088030a361c2c2679687099a10a222cd3e715ae49745d7844f18210dfe3288f5506fe56cc0a68ed92c0237bc0c18b6d0966394c27a8fee86ff3fc474585670a922f22116cc2507aa2a34328861d08b2044c1bf83852246270c41d81a3011a305c11691c488b328f4328872f094234440b98171260217cc5c58bc72b664dcc5b5853d0e0e303c22c843d05510dfe1ea811328920e1489189c31076068c0468c1708e220c20e2c0ef199656ac12988671642094c1fc8731059234ac2e7405581de492c9b781c500aa08261bf820915a5015695280551cad0dfe077863d26de492c5f08b3d184a3a245ce87b10ffa0f540468729279231044df89bd254a23ac6078b6b178e195c3cf848d0dfa14941bf897a838b4dbc92580ef14524dbc38681c52b55395e1d48b2f0bfe2c72695d3832b91332e51480ee9967147c9414bbd8d721fb2522cedf0306395a514c8032daa19424a5c5311a2217ba475c531025a52ac371870d0d72159423f82c90eb9219e40190fa84131c340e2c2c924d503be14f820901de23ac43381c5129619347ae840d07d63fca4a5d00f03aa04ac0b9817121ba4dcc6de81d0838b07144a5900e838b19340e2864892970754adf8c9690cf23ac10480ef1296219c20c8f790c9a192439788052d9e32ccbbb81730dba015a433cccb076a219a4a5c2090832105c1648f42838b201412a870d177a1b240e2927691d708240778a45192e19247bc8419201d0826104829f8cee4d22104c29f041220dcae04209853e08242fd8ea4841303bc4758209148a19248058f5f2d8e1f44255873f1342147c802494588ba4002475ca45192d0a7e10480ef17c22ffc612829f22ce5b1c47589452cb619324a2cb6b091e18842948f5f083e10347e78d2b0bb647f408980db04c24c7c1b848eb81de08245f08bff100a095438688eb0c9232cc36448eb984a18847af842105923eea14fcc2517c22ffc31087b10a5208240778a450c922e747af900b0922103414f8421021e5bd47dd89bb054a431c72d8a290bb5082640788eb101e03bc5f08bff184a14a463f894522ce252c02a96c70832104c2008d2b041219247b38f511c5f0f941b84d2b8f62251c429892f1382160c0d18c1692975b3c06d91fc928b2f8461287b118fe2ffc29480ef080229145ce84912dea26ec86385db02264f3c4bb974891d719dc60e457d89222514b7a421f87622a52104c70d04aa20143648e910226122c2ed4055a51a036c475878d0a6a14cc0bb831500aa0822077c08901de15f48048f5d021e087c5f08b3d17fe30943d885290c420f54b6d900f1fe6252c32681cd0232396404b915b26bd087e10f89f5906e2cfa10fc08901de15f48048f5d021e5b1c3e8840d106e4ccc21092fd1fe62f8c4fb89f51f722c3415282a12caa39648e28f9f012e306410f91488afb5b1c2be8be1167a2ffc612862107aa19dc96c92fd16160b541c4811302e623ac695916727c61ac48d290491c5d15f641b8c012b8217ec5e480db08a215b2077c0ef111602248048f5d021e107c2068fcd1fe6426c770857d17c22ffc61286211296403c73881cd145239622bec8371d4a2f8c56b85290afa0b443ce89a681df0224b6380ef1117398459f40ef8cee03bc60e86b90fda21ee3fa84f18f860dc2077d333106e3a9456b95c10bf62f249f7914d01de117c8758a8e81df1034203840b1e722e141648a8e81135b1c925867725fa03bc20c8ea108023dd47bc8f650c9a19240e281cb039a05e426d8f0f1d723904057804f011221d443d888b124609ec7b684f11ede026c28b40efa496203c2008be1167a2ffc6128b0b074e0b54546838901de044c06d8d2b02e503be99581711616044c0774ea19d420ea44334ea5906e3002750d445167d3a661d483b315453a56721819b1d753a4638690d49d1f0fac86b4e8990763092742d6c91665317600084b5095e3172741c001086e01dc26b4e81a08e4c941804e7f908228f25aacb55163939f639695ba9cef210460e4e7596720f5460f4e7197fe046451e4343868639c2739c489090a1d82737cc21178d39b6605843d16cd39a614f8f669cc747045e44e61906e2cf2117c22f004d0e3e173838f25a53946733817d1e5d)) (q (ReplayFast.packedGroup 6 0x216c2068c9d21360f1413f488d866e1df43c1816b10b610342ad82a519391c8600084370dae1994ac04357803234240538cf8866f1f4419b941919190cde3e8800102d6216c2108b2a824b02cc3c180dd02a231f2002c839196a0494002841919ed09fea2e82ca800b00143be87ed0fa200040179105127a11f420c8d0d196234c4683400fa916428406e88390152003c1b841259a02338c65f817b0249003e6cd800f066e5b3c3908124801f0c64002878b0efa0d5c0078cf70832326a092c001086e3404ab88c55024a338a007ccb5000a223413f82a5001e506469a488d800200bc0029105111a549c0728cb099ef33d411a8cf69937338ca688cbe801b1f440008d891b0a31540068c9a994f46046534c8d8002362464d948719c531268dc8d009657453c6aa483990723b1242dc7d100023434684885b191929863be8783054629842ad485b801a311a007c035000200bc42c885b22a622ec1108b2b001e3494a8a8c489b3f1f440008dc71b7e329c0068c6099cb1df43c1909b054a156a64ec7d10002367c64e948719c90bde17b829e9d8b34340828cb0996b00d40198cb4955f02340338aae9a5728fc1ea8a1089f702344508d2a89eb13ec39784f529ae1d7a3a6c74d2e953a6e6b08e9a9d87436c2b3434b87f20d2cb784ec1900642226fcc64f1bf2194275cc7072b853a6e32690f90ca105fe0bf8191030a3c120bfcead02fe3a6a75bc46124c6145a390ceb71d721c847574ebf9e920c8479a4e7f9cfe023275dca73055212bc13547df8fba1f7c7e847dd8fba1f6c7e54e4b9c963d1a713ce9d0306389a75cc18502fe3a7275bcf551db205ec7904da18efe36826dacdb5147136466c8801091a70f7c46949238f8214bca6385c32e05146649185188f531eb43d44e098f8217143f8466f8cde0e6266dc8a11c110c6e18d8cdb1db20c847ce456589ca4d7a18ec5ab08ee159218dccdb063a0c6c7604d5383da5a22261c4c30855224e4498d531da932b6a3f808c962b14bc2d547a98f522c52136ccad04d93ad604d84e326bd3aae0008ca719de521c6e34e6b81e60dc2695c067178509b61368d2b020a39aa6d3c7cf1b4d398635690609b4f03cc9a790ae87fb0ff475645718ae2599a622c2010dfe09e24b7c6491b4d05060a08e6088eb11ec23a496189122e2a3e6c707188911c63dc87f2845f1f34b1794eb08e208ba23ad13108e91806393845d122e25bc27589610c011de630f87fb0e4e1de2754d0db263d3a9e97e90330b625a52751c7b107aa4f246ef89ba9d43140c23e86e29d2f2b9c8b24e8ba2c62fb461b4e6fa0d6268a718c77f0ad13356aed8cd48ef3117432c852922761de4737894900f609244b78e3105793a263cf843d05e71cc438682c928a21d7c34b850d05e521464288bca9d075bdc8d24e7987de466273bcc1903ea19f46084e71a0ce068a737c491215a5052730d32700820facb6589ef218939764de89bb2c5a142a72bc6a12625377e2928dde9c9b20f45e14e3da8a62cfa1c4c2d1071137be6f7808c9c67490c6084c7d8efa31f2718c21b0c0138963cd8e329c3b1e743cc8acc9c1339dc04644cf8dc6133a6f7c8451076307a6efc7a3088d26563dc82d5132937763988dd9859256ea4c0c2d5130104ee3c4877d027533b66448cec9b93377c2588f8299871e34661413b8f1604ec1c946e38db61b8c3ac4da7992e403a532ca65200d2e2e3bf87ee96d32da4b8549ad935a2e2c7b34d5b97ae3c240cf8e969a5732b41368e78802f08ec00b4d118f1254a40004ccb800210dc6ad4cc3a4da0e82145c0db06e10306060828a98fb1e2c3c48c7c975f2ebc6ec4c4b84ba37224d6cb8b135931063e193f28e6731040bf873298833ca40c48e3097172e2c19f8ea7031a3a7a5ebc19303323ac25d7cbaf02fe05ec7734baf9e4e06147514b8b82fe05ec7754b2182fa05ec709412182425094a714ad39ae6382255ed0db250e009a514ce5d1dd6060c7b3413f827e2f8c51f862d173d1ace5348cc3151111ae35987bf08d649624e6c6fb2d4126b678881911d752516625852091d714c42b348d78f3a1e6c561488b8f361e643ce8abc8eeb08ac89c458f8e622e2a044c7031c39015602a8d2f0b1e01543c4878b0f061df463e86d7103604f400080891b1236342a38c1a8cf33a0c8b3458fa3620152266c26700c1015640c805488b31e7cb1f444785a20e9497f437f8ffa111a116c9ad04130b5c1b792f90f8658e20e2c5f30bde1284328405580aa0a7a077cddd183d0156077925b11160154104936f038a03bcb638d8b025a235c0b98065128a0dfc5f18c25151e2e7c5e48703049a2d34116879b0a4a26c423b963f1186464c5868279182207d410092f915ad0dfe41b8be1099a2e72116cfff106245ba104c88b038a03bc0968171254a015410490092d8e23ac2c78ee1045a20dc5f18b6d179215ec7ff84771c4a3fe2116cbe116d62f1c2bd8fff08ee3fe48c98e4c84130714077924b075208220e2c88b00aa07149b796c701de200c116837f151e28fc381824d07a619e47f98ad707f20b5c1b792f92cca1f0ca7e83550d6a42421bfc837045b4dbc5f08c25147a08b4317900e80ab222c22c837f00aa03bc3ba8837025a05cc4a28bc91efe2734bad877f17792516096922f2956129c03c477597c2309426696dd1739) (q (ReplayFast.packedGroup 6 0x2abc0e0878301aa31f4000802f0cbe1b5c3308dcf1a26372c00c8547021e2efc4ef91b1177204ec5e391670cf217f49f181dd2a4e217c00586230ade36ec27c8dd083bb197c33281fd042634b20e0c0d5000a000421b865f0cc21aec0e0851f1b810706243878301aa31f40e0813b1bf90706002878301aa31f46498dbf027611f406a80010f0631f4002808d00ce343c6e3810f1b6e12c463080190efa1e240e08bb10b7216ac49b841111fe21c42d08cef2a76291c0bc84db270632120e0c005011a019c3c180d518fa2f1c000865f177e10e46878dc7021e36dca2184b118c21e4c53a841122262ee420c92b28277035435441258eb20014330865f0d3e2dc45048b7681ab03543be86df0dae04948928829000a35f2092c0d5000a1b7c3be88292d8d035606a8485000a0354243905b024a4b9c0e04125827605a40b58157024a0f240ee4125800a1df436f812510565b1a06ac27102c205740a580d484e31b5c1388817052a09c469780050f16308417b946725ba3fa217bc78b061e492cac4429585ee12240028c21000210dc3c4837925463fa2138c005000210dc37386d702d65db414a861707920de40028001086e0234138947919250a560b4829505ef001436f86d70eb2336a14ac005091234446108fe883bb00141bc41c1800a5e3c1bb413b838205a409d41c18dae07041b181c10dae205c0e0800507920de4a2b41c183ba12240e041dd8dae1b7c3ad800519b504ee00286df0dae205c09d875b19b507060028d110dbe1b5c09d875b09f504ee00286610cbe1aec36f86d72f0d0496002877d0f121e2c3c19353054a480a001c54b000501be1268580801f0ebc0ee4005a8b607040028489024a003c36b881b0dbe1d640374125800a07040a5815d02c2332c002800f0dae078440b85c7024a04ec30d41c18382003c36b881b000a1df43f686b900dd07063be8005001e1b5c40b8001086e1e243c5814b02ba5ce40b08ccb0c360e4c06ac12503c1003e06a8485001d04963be87830249003e0e0800f0dae205436f875900de00120e0c48901ab47e4243877d01aa1fc2092c1b70366156a06ac00502b60354002877d177a421416586df0dd205241e28ce514c20dc468c82bc81ab001436b94b7001e2054037c77d0dbe0bdc0f0400f82c60012006c0011a3a19b46ca40058efa04940028485052a070406d8005001a1b5c40b87eb0dbe1d640378001086e370406a85c5001d01be00284850382001400686d70fd6522c0b38d9b0dbe1d64165806e83830034037878b0cbe199426b8315269605dc037865f0cca00343c584d7062a4d2c36b8005000210dc37383570cca135c006806f0dae205c32f878b062a4d2c00680050b8e070226bc005090a0a5600287eb0dbe1b5c3ac800d102e0a541b84357890a134a14ad303053d09fe2428dc080df0014242800500de1df4502406f84fe01bc66580050fd60a5403b8720852b003400084370f16373418a427f8dd21b5c00694670526205cb678c4884e3000432f8abb0a8a2a9a037c005090a01ba0e0c6650cc6186c09ed44902d901be00285c700de20cc36f86d70ebe0352007c011053d00360008437001a04f41388005090a003436b8815027a0594002877d00de13fc0a785c70382428468785bb001d04f60068005027a12146eb413d801a2f3c00286df0dae205413f848528ba46c48b38dbf1b9e1d0c09e427f801a2f3c00286d7102a1fac8d891671a1e107c6b7427182ca135a0e0c14f2cb104f60068dcf000210dc3be865f0fde07048728c0a81ab03545e1400d82d200343be812580de1fba06ac0010cbe39b2037c489000900360ab8005090a00143f581c1000210dc37386d708f605acbb6800d14c2000421b86e70dae5db436f875900de364441e813c80df000421b865f0cc22d9c6098c0b277e5b4433684b118c9003655a80050fd61b7c36b8759000210dc374865f06ae0a5441989ed0dd21b5c14a8001086e197c5448b67181651dc9df843d0cda07f45288caa800b5184a2d800d2916000421b87830dae19843328663000a053c059812505d60dbc11980d518fa370440d814d2362009c8b380471b7e34a46308d8d1a8212c403740d5801a0544002c00d000210dc37387830dae2234269800518fa444c0b9830b214220e413f800f8002343c6df8cef18c23344258965e800b000421b86e70dae2234269800d29162cac6cd80051a1233d46238d01096209c45344005911a2cac36b8817001a522c6cd8001086e1b9c26987d1000a150c06d96cf1b1255c46c28b6b10862682002c88d16561e2c36b8817001a522c3be8001086e1b9c26987890cc2199430d800f07260dbc06a823323fe00140e484c6965705a4006488d800210dc3c1888d1a1a34245958c7d1b8252046874b2b82ce0032446c00d000210dc3c186d702ce31f46e09113102a459c0b284191b19070600084370efa1e243c1865f0612070242dc64b07de1922006d45b1a22000421b800d1b82216c4468d9f18ba2d4c2a3854f19492236688800123621f4436b8153289a206c0549167194e371a42dc00d2226000421b8dc11a221f44755827f8d52459a006c27f111a055442d8419001922360ab827e866f167c07d427f866e1f44374878b0cbe1b5c332827f073e205c646924b062a4d2c0b6427f866e1b7c36b888d02d6) (ReplayFast.packedGroup 6 0x1c9c2e2853b13ca116c23b84eb2326244c4288c108cfb1c0c12692ab136237d48db8c188977191430e86390c862d941638b0d01e6387c04642c798022e7c04684bb184a0b1c5e4867d0dae17e46ce8b6c8daf2e7c8a0894d224646945e2467d9792149c16a8b9f09221ff456b87a3074a1b5c2fb861922822db44a48947121e23249549379183207d462d867d01de2e9a36bcbc90f460b541e887fd0fa64a0460f8a8f0e46093442b86f92ad6310473b42c7980212440468c790c2e0b1c56b83a505aa2b5c1ad97270c2e2a3c53387d3234a031460f88e311c21c8cb8388c90ece0bfa25dc2d507a20c645cf8491011a0ea45ea8bc90a5e31e436b8ad70f3a0d6c62c9637234a320408e86c318fa26c44d789a9121e23248b0894305fe03142b394c7275e17dc21b8b6d0ba62e3c25d876f0a22351c1954c7d8f3a0ea440885f718e747a41458a6698b30d6c3ce88e1224623244da937905fe210c0fa80c5183e19ec2b38c110bee2f2a36bcb9f17aa2f2429783a90922036c94693af0bee2db43808c5911ca448c42989b50dae174a62cc52f011e307c95191a5151e0b24398847f0d7255da5eac3a923762e4c4a686c32246445a5e2c3c7151d2d965b28645107720ec3e896fb1bdd1aae3559197286e550a5b2c7d10c8a5b1a41dc06710762f2259dd07526422a12505c83d14160f0c8868b6694172c74505883d285a1c245b34a0b954e282c5ac883d167653045b288e12dc52d96168881f0ff235f45a98b670a4a1e8c62c961916c92ceeb7d8b6694170f641ea83db163a0f0cb2d9693141528be0d59598943b4bf42448c88883b0f843148e44861f0c3c20e840708163cda20ec30f1e92107479d4603825a53d2262d10b0262180c89944bd898a12f436f466589121b8c59d45078e5e141a315c62b0cc926b61e88bc48c5718a43178bd488231ef4416433f935a104419f45a1945e1684517862b0c4218a450e4c6594c21d7a373c70d0dcd318632b87a1027503569688abe80b30efc12a870d100a0b243f385cf2b2e05549718efb01aa173c164873127060164b78909d190633ca62ec3b51725315e1ad8ba098ab3774624c7e709de44fa623ce7122e1310632c97228edb0eac3b6435f8f5a0d7a2d9c1190f360b441d688110e5626a436885b2982b1f0429d87dc980b1e8c1ec82cf0a4e02fc9114bf1928e1ef43b24bd799d2068a43dc6b510f647d25e7d18f01312f161d49654975f1abca28474f84b61d3a2d0c62b0b412e361588a2c97131f043f8830312392dde34b868696e3046483d400180023b023a6c0010e992da60008e9a965700049ef4ad380023aa255ac00119d92abe00094fa860f00041834aab80023102140c0010501219e000886694f300047484a7580024fca1c7c001071d29860008e0694a300046ab4a47800236b250ac00114290abe00082ae80af000402b41b1800206c2516c001191d287e00094fc92d700044b54599800216624f6c001145927160008b8c93470004ba449a180022f124cbc00114f100e60008038819f0004067497f800225fa498c00118292476000963289ef000427b48b180025cfa446c0012add21c600092d290bf000485c483980025b2a419c001210d206e00093da8b3b00042ce47e78002557a3f2c00121c11f7e00095688fbb000493947a98002535a3d3c00127411e3e00094f68f170004a76474f80021d3a3c4c00128751e0e00092ec8efb00049ee475d80024bca399c001263d1c8600087e48ddf000482e46e98002265a05ac0010169165e00085968b1700042c546e78002423236fc0010ddd1b76000878e8daf1da44084687801624c434346c98d2e0d64b9e46c79cba41ca362c6d10e551aeeb2385168d53407cb9d8eea89eb000439786dd0dda13d234fc6dd0dca1d62344c7312e1d19e600f8025094a268a27ac4f50a091996602862317e1198e25093a48cc30624768465fab660a5a2ddc7070eb916865c4862f143d156e16b83548a8b1f743ef900c89f303145ef44d79aea5672261cad31c0910e600089c4885f0f5c8284425884a38fc0c581871c3510967328f7686af09ac1528bae867f26b41ab8d5b067e3a7a1a1c3431cf510460c68d5a832b10440ca8199031a0684711419588221ccc78881951c85104620884251bfe3c22212c181031638a2208c7331ecd0e4e5b4850286c710bc84740198c2a00621abc18117ad0c3e2108de885ef171465040bd8efe02f214ac7a70f51016602c84c284fb09f49cb427f900634fa138c79f1be107f637f88b083bb1714a0241c18f42315a0a1c10f0b4104ee3dc891c824b1e8468240d5900a1b2205fc6c70d89011e1ee87e680330b746f3400d817e050a005c62d19f900163cf86888003035400080050efa1b7c3548d452d8d000606a8001086e002c13f800d090a002a006c019008e1a5c36f86d7001a3174092400d8cca198c06a8019008e04ec5e780d7004e036c8d8869702ca01cc332865f042e035436b881b2d9e0034a77413b800a197c3308aae808f002c242800b027603545e785430002199433184891b86035c06d8027008e07046328c73084a11ec6dd41c181aa1b5c0b2807310365b3c6ca413b8032002c244813b090a370a09dc005000212bc649401980161214005848901aa373c00286df0dae2aaa005c0d5000a19843c18c7d0cbe)))) (q (q (ReplayFast.packedGroup 6 0x2984822444d80ee0efc12a943112ee1c644028133004e43ac40d844d128a134a478c70318b9229e2ff92b681ab1ee406a488b9b923e12428ca65199e19b46e4481790423fea3ecc7010f23222c4084779826e382a3bbc5c52e790396057832301c91dce3de8a048ecf36ac51c46f58dea36c22c2c32b0fb216123a5c0db0b911ce639c95e90d2a5d02137c7b904dd1bde3be80f48deb17dc6b644ed93161d2a254c08d00ce048a00ec2c904a220043f387bd2ac2470cad2872d0ebe28b42768d4b0466009400e8d5300ee12a2369c3b7111d1b1e63c812281fb1df407e43ef8a5e26821f1c1dd078f048c03383bd842a02321cdd32100ce02345418b3b18e229a20eec123049e019c04687bd14220e6c1e483cb140e280c1e08caf077a28d430e924303ba42dc3088a2b1442187c51843c1879e34f21dec24d00ce02348cd8a17190232bc4728a3510a6490c4ba861114610e6e033808d2336285c3de8819102e41d430886d5146a334c518424f80ce02343de820b0786584c8cd881720ea28c450b86d519a628d2105c3ef02560f0c1cd41238d8e048c597825b0da62f1c4ce9693077a2aec10583b114f6093c02c83c0849f0f1c37a420b877a2aec0918b2f0da62f1c1e1820b0f42567a105c6d3178e0f1c5e4820b178220f45e18c5b1af9082e1de8abb02462cbc3698bc72d262bcc1ad86c7144e0f1c5e483e30f660b3c12d899d177218a43fc820b13ba277c32c8725257a068c295852d137e26f44dd88c922c2431c9bc82ff14760cac0f1939f10fa211c08b849512f6175c12785f70ee51b4e1e3917c8d8f0f1c5e48123165e096c1f596c118350f1e0918b2f078e13ee09592ce878f048c59783ed078e267c5e343c782462cbc27d8137078e2ee227dc123259e2cba1e3c123165e0fb41e3912717810f1e1de8abb1c4a289c9818af302462cbc32c813b25ae2ec21dec3bd1fd20ef40918b2f2d2e35f21dec123165e0f1c8e083bd221a1bd21e3cbc702462cbc41b8e6282471bdc3bb84fb15e61de451383dd05aa1b4c5e186c71576048c5d880110f72038c62183590656234446f91a50f21048e27d8af30ef2289c1ee82d5078e048c1c188e510a621443de88010d8e2aec1bd91cb105a1d9c6218b89170618741818bb90dba1244bc243c78d8e2aec1d483a7178e0f1c53d48518da636445e141238ef2289c3638abb022604640918bb88ecf1ef427d8af30ef2289c1ee82d50da62f0c1bd91cb105a2e0c31b8bb902320e0c47288530e3a17dc40c87668f2329ec1e387668ef308543bbc6d311422f0a37ac6f5178513ee27d86f797921b4c72644fb8da62f0c3638abb09f60dbc97e8e0900211b4e36983a90eee1bdc5e487790e5a2004403837b04161e4451388510f8e472c86795632bd62e0c30e8bb90922046420a8b531fd21c2c4468ce1260643ac5798a7b05aa356439391b31781214636988070d8e2aec4288af31fd2215e35c8c8890a32ec43c88a2707a61b4c1d487770dee2f243bc88010d8e2aec18c82d50f72038caca80fb0f7a569465e861d008e2ee442885230bea1f9c53d91a52dce238447285f722c222642f9832b0226107c21748518dee2f2436995952e8e2efc3dc82d50eee1de43fe88f12c7e463c3398a7a8f231b4c37b8bc9042a56523bbc7770da61ae4aca47798f221e640469747177d1dde36988071fd21bdc5e4872d10021b4c3638abb0f7a5d1c64487ed0fde2efc57985c50cae1e645d88ab5277639cc29186e32c7e291c53d46f7906e1b4e5e386c72b9e2aea363c6d317861bdc5e486c70ecf210c5e346f79c9a1b4e3fe820b0dee1b1c3848bc90ece29ec453824d22461ddc40a8c5b17821964392919b0c221b4c5a9848f17711dde37b86c71af91d9ea5f86f7978e20dc5e49303178e20dc5e48fe92e8e2efc1d282d115e60d6c37b88e11192223c53d86b928a11bde5e3883717923fa48e183cf259a29ec1648e7d0daf121ca2846c78ece1b1c0468a2707a61b5c5c186f71772189c08c84912682239442985d70bee490c5df95930ee74a0453d46f78ece289c1bd86f711c245849818af3157e2c7c5d846f787a64b3466f8a7a8daf1e5c1e983a505a2472c5d887ab26062bcc55f88d111be4bfc966852914f6337c5dc46c7944e0f4c1d282d10f7a1b1c47288530dae2e0c85b91cb2d7218745d88bb90a5204642ed8283091e17dc90f8b528daf289c8cd8b530dee2f0c62d8bc10e4e1b5a3b3c215011a22845e187670d9a2e0a3b3c72d1b462ec4105956107ee4ecc3e2863f0fa62f0455c85f70ef11bde39186d78d8e239442988e122c2238c246930324362bcc30e8abf176218dc5dc81190e3a176c2fb8773250257ec53d46c787a64b34a608a7a8cfb566c3078df88c731f0448e453ba0d204641e987771a7513ae07d8ee0897702fc36342c7907a2fea03dcb65011a190c31c86450c3a30041638b0d097601ec29d867d179214bc63c861709d519f660f8b9f09221f048cd8b6d01de17e44ba86f718e22524608890f20ea12e41e5843707e22c3a29dc7c10fa6185c30c85c517922db443d8c71182101ee32284bb15ae187431c864316ca0b1c5868c01184a01ec2fb85fb179214bc63c84eba48e11dc4f2407b984a0b1c586808d26660e946008b9f0cfa2a3c5cf8c0109220fc48db9701227e3064115807b0116) (q (ReplayFast.packedGroup 6 0x15bcba38b3900221fb43568b370d2e5584981805915ca5ae418b8b270d0e048a005c56f147e1ef49818abb15ca2cd43dc80e30ce65ae4593848d062e048c292843d0f3e1d8c59e88430bfe2ce41798a63076a2d344d7892f1426002c59b4763966a048c3cf865726062b943de95611002350ca6080fd20aa298c7598cc708323b6c3b196908ce72cd49818ae5147e2aec39d92190c3a1ef42558b330a5231845518a7b25ca2d5459e91710f32210c959894916720e8c1da918f0ce6298a55dca3f15731ef4ab0805894f72cd4638812294cb17e40914a518a52123cba785d32ce22cf22afc0db0abd16ae29791e913a6170c4cf847d0b5528fe4c18a3f167928b638482a5145a1d7a51fc08d09525bec6b44a3d8c221ce218bc5310c160c5c40c86091473053c63d4317967a260c18b884316710c5e3de825326061ae48ed42538a62182c18b407384a657e200fc01f003601cc9f44a378f3e475c2a84a3594162db2518d07d19e656823d3c1231822155c5b640b5816a1e9c0b6487790ee24e23e7c7cf14e928ae30896dc944f094416483f1012244f2510ca0b16f9285e09b933e942720c423d8562803b1c34a2886af00390f9e1f3912e910743043ae44338e16167421986de87fb0ff44418ebe87fb0ff47584a11830e38e2506c72d0dbd281e2938122940b18549464a038fa6058c88649df8fa6055c88642838dfa0a0a4eec29302d6336235ec6bd085d26862fe8b708ab717fc09141fd8f860dbc2ad40f5867203ec07a81fd07f1267e0e5859891f304dcb8447738ee6310a41ace3b0316061c70b480ba2ea1b72403c647216e336a239c47324bd1df63d1966a8ecf1cb42ce46038c1618fc30144e98e46123428784e88def58149b0465fac0a2b820b8c65f02e11bd63c787f08abf157c1b887f089eb1ffc30c8d650fbe146c525847709e90a0e293848f24a109be08c852905aa0f74137880b05051b5e7b58e5f03063bba14dc29b2b651b0630b89c6868b1e041a245958c2e1f4c25dc59509761ffc36087c11bdd1b0618e859923d237ba2cac4bb0b8637ba25dc3ef0f8e12ec2e08345a5120c741a28c7489771f1c21441b18362024a227c3d707a2284a214c8f910290c76297831c87970f0c40c43c18b8a2e22127c7a30a4e1ecc16784ba8427287c3e180fa83fb1f1c3be41e98dee165407d41dd8b86004202dc7c30e12490202cc0591422016c0f481fd147244343e98c5b07920f2c30b86190c2228dc5038a030246077450b8a3105a21e8c1268e0f147d07f602d81e900b2284441e8a3f07c61ef430b9727011e07f49218a03140e32bc51a41fd80b20f0469541e980b6023425486170fa6445202dca3d230e28f40f481230f3612a402c8a110f7a4c0c1e08a0d05aa016c501800f100e1bd451a8d6b1455016e02c8a112606283416a81e90952486c30e873b147a0ea409181fd146e1edc3608a312bd620cc515805b135907f60f484a91b562ebc51c41e988524c0c51e89a103d2281c06d81fd0c1634820fec1fd142e28f40f48a07141a1d9c02c8a11075228c402c8a112e3226c44d4918f20d2469450183c50ce507f60f48a0701b628343b38a3d0c2a07f41098a2b14ce260a109c65700b228443cc8a310a525abcb1f8a0283fb18540f48a0701b634820f4ca3d1342283402c8a1105aa1d9c0f4872d1cfe1ef40fe8a030dae37620f4c05907a2284203ac0751895016612781e92e4e28f402c88431471016602c8a07049e07a4b938a3d133e04dc153883504aa0efc164870d220e479c0aa83b31eba10847dc41e9849e07a412782131472210c4ee42139406084c506844f14561ee44cf8137146214a402c8a0707620d6c16787fb049e2f6c51e879d13be4fbcafe8a3493bf28f441a8ba11341113e12787d100b2281c5018213141a0d6c167899f026604dc09788050a5e1f044cb8c7914a20e5417289df140a2f6c2278a3d106a2e8451a4a05940e280c1d88a0d06b628e441e8a3f2a1e36d429083711f91277e30a8abc889f009c2278eb88427084c4ef8a3917b60fa421449df9b565cd4127433b8786555a109c24f03d35cd473f4059849e0eec04780db1472573c02c932b1cfd016612781e9011e28e44cf813700b20cea0f4c3bb05b2093c06d8315011e28e491a899f026604bc0f4820d004e113c8c9837683d3280c127808f1472573c51e83b507760b6406d8315133e04dc5188113100a28d4109879903d239fc41b8997147e569430e864b082a1f7c50b499f849e267c4eed7351479268651a8807900e39fc6d5883714725d1c51f499f906e4b3c51f424f824612a44cf824f1b5628e41f691c2933f267c6d78a38933f2f6c21448e98e0223a2289c0b101f2562c289499d8dc65d9a4c5d5b3098e02c485090950b1a29d24a2d3d926bd15662ac86dc90bf04049b245138b1a1e2a066c4b30a2659ec06644bd898e56cc1a083350b1a1b72226c51d1d410a9e4a28615054e217c1df844d279e04aca1a8255221201dc402899d097a262c2b6814508f2554c1f684c70c9e169c02a499d928a185403b891c851b0a349cf498b8c2a070a4a2c3bf089a4f3c095894500ee262c0f08176931718641df844d286a0fb4875829e928b244c06e491d88a21342153c3bf089a43b41539434889b1134489c2e7025e3bea226c3bf12ee43b438c8805089a) (ReplayFast.packedGroup 6 0x7e2113d4c11702244c10e8255100a1a5c3d083b3102226bc464937915d60b7c1f38efb1436044c099964d0e562d3c245822f14f22dec34c8b7c843b17ec132404d805a2c8c08f800715ae1e840268927135e0874a6081f91701087637d9339170101363d094c117021bec026867512a626bc0fcc3b310210136a608b810df60efc29387a10aa6154412a88050d2e195c2e582f905e220444d7850b0f4a07e42458491169e29e45be869916f61cd43478477009907e6a608b810df620444d48943135e0efc29386670cae1fec2e585d30c3a15c45ad8c51009b186c7fc402d823e001c56b87a10b96089c33581f9135200b45ab94c117022d841d68810805b07e44d489251216001c113866d15ae07fc335802d05a2047c13187a10cce123c1388bc90bf24c745af85bb0972028417c821d10b2454ca4e806b009a564210ed4c113fd07e65e48ad7000e047c1138b6d091e250c33681f90cd600b416882630f42199c32b87fb0a4e17e44ba95e311de046c08e8269043a15fc2bb8863050615444948927121e26bc98e8271014252744ff9668843b09a456b8007023e089c5b689432bc6047408d82d10f42195c3fd852711de25d42fc848f0cda07e4335802d04c6199c10e82830aa224a4493890f135e4c7413880a1293a27fc43488ed1096218c26e868108c9087656b800705a2089c335866d16da250c4ba87a10cae1fec29388ef04d25a742fc848f0cce1f5410e84b9121e26c413c421d95ae089c0ff802d0f42199c10e85bb124e26bc13cc271184908762de893712aa18cc288821c84d3530408f422795ae0b4408f80070d2e1e8432b87fb0b96089c36186d104d2250c13c8b570a4e23bca608b8116c20eb42d9903f1022286c30e89af11920bf41ac87d716fe4de457593a907e22dec3da8b5b0b8a369a13cc269044e1b443618ad705a2047c13180070f4209e45e442d3909a528213cc6570ff6149c21e85f90aae4d145a2974511de28dc4b285770faa244449584b90b76028443b85bc844f281c56b82d10f42195c3fd8269044e23ba134c11f15ae25741349345179109c62fe83ad0fb109a65ab824b04cb53045c0424b85a20eb48e3422795ae0b4408f80070f42172c834824b16ae53045c083ad0df62d841c08811044e26bc18f88c916f1092e4a180070cae1fec24786fd12fa2f2421e85f9268a2d14ba2969d000a25942bb8911097202843a084e10d75089e2e58b5715d653045c086fb16c216cc50d869727522dec34c91d316fa289c5a741e5848e0b4442c884f109222d40e0c22710c1047e0038ad70f42195c3fd811f1792149c0e089d713aa29b459186ff04020b441d5824d03ca47cc5c38279048a031c10b806d019221a41808ab11172232c462811b231e41a44778675259a10ec4258861064a089a0f2c3ab05a2080429386970f422304464837f05fa1e941ac87d70fde2dfa063c24d07560b4410086ff0a4e1e8442e884f10d222d411080c7049609e446088bf12a623241bf906905fa0e1c966811d063e089c33a81e50876211a113c683044d092e10b806c844309341d582d104021bfc3d08ab117de047403642178756012c24a85208383047c5e48ad7151e2cfc0c9c3ab0b55047e08f8b6c824f08042fc80990aae25940898911125609c208fc123151e17e421e86fd091e2b5c3d086670caa080404c83b10aae2d144b289670226019448888cd09724de408f933f1635047e1e193cf042e37247bf8b0d22e61cca003c00716d9004e311976e800f047c56b87a10cae1fec2478bc90a4e30fc21e85f916a22934865812712ba25944a1892b2bc62d7c02580c7000e188c2ba8577084e23bc16882d313ee5cb2003cad7023e2f2403387fb0a4e2d4452685f9024e1e8424780130142432c4ae89432bc625944958b5f0b7610f4063804b0a1e30fc32b85bd127e24dc49c894111fe25548a9863300d6592c0cc81930382001c47782cf05a60bb41108465084e211c4ed89e313fa43a44e54221a196259c42a895d0de6556c1328422800f432c2de893f117624f44ae89690de61dc455982690f761c7caad824b06ce001c110868a84d30d7410ec9f72a89070647f88cf0de609a40e082ef05ea556c3dd8465064e109c01a8847043a011208fcbc9023e2db228bd7932555047e2938ad70f42195c3fd848f087a17e437e8b51149a432c093801312ba25944a1892b2bc62d7c2dd804b018e27dc28b893d112a021c311857724ca047a28bc0a100522484435851700d6138426e897d084e092c42645bb8a4e17e421e8b5f021615422d5c24d05a210f404c8d0312c625742018b048a43149c12682d115620e1c47188e5231e214c823854f0bb10b9e29a82e70db907760ee8c4289470f0c8738122887f125c4e2424f8c52093a1b1cbfb06af18a402c431791460d8c17082e315150bce35a85ba84d7159c251856c80171cec51f92190c3a1ef4415956126062004255800b1662016421f91cb16662c9c2d5812305e62cf453d97470e1e223413542f39666210c4788b39003a298a135cd430e761ef44159561243220048e58e09196e14844cf835704d60ab40d8400b947e002cba3856f0e761ef441583cf24321874ab0930300b22b9459c80e30022210c3f68b3d0d5a1c3c59b82f316661fec2948a51128e1d94985942d15450bce51f800b0f7a))) (q (ReplayFast.packedGroup 6 0x54746c980430cb2195c35287d106e901b600d8371007e010c04088af10d201b2040c65d0cae020200dc03f0086197432c83190036361c08581050222326465e8d5d028a0cf46708d33044a22dc8a9806c81030bac186808080db05740ac8d8b18a6012c03694f3096635ec23f8d82842f12046bd401b803632f407f8c99007a00ec32e865b028a0564240848519c2314c6bd8d83015e012cb34951483ff012c0fcc15918a503de0a28ce08103081c68d401b863200fc021865d0cb2006c0bc81a7035e338463b804f01ee34cc1128879010103de00d81af18ee06cc6c78179067a35740848c9902ba05646c58c5312da02e62428d8280370c6401e803b0086197432d8659003631dc07b80a9017202c46708c99009e04244248d5d116e0cf41128d3281ef0c640218c3d0cba196c32c80f727a642542b7858d1afe29d42318907117608940fc401b808630f432d8659003603dc9e990950ade16346bf8a7508c6241c45d81c103f334cc19e83471aba00e40848c988037010c32e865b0cb2006c05880931932136c0848d5d067a34cc11188bd121211840f2c47b1afd070632e86590445047e0d7833d27aa122423d80fb0466428ca07411d8b3247a208ac3db07a60f5c59f933f1619032641e8a8880d7205492187171509017e9ab8206809b001c02f806b09ea001c02f806b019204545e4805915ae309459f86fb00990326003805f00d6032408ac70b092e20e2064c667000e017c5e481c100d6219466287fb03f22b5c6128b3f0df6204416889af23b201ec5f189ad0efa321a035c05f000e21940038bc900be070403580c90cce331461286fb1022045454782a703f104569558ad68193309433380c90229046e16482512441045e164825107e2488484e9700822b2b5c4d788c9198a2a3c1538077167e0eb41648251244207d484e9379231a5c02064cad7076e1bec3338cc5135e249c60189a920d2250c46489b11186149c5cf8ebd15ae27dc08982010a2e16bcb95843b167e0dfc168824d259a046c5bc811d06022e1c18f810903c901ae5e4805f0382149c3338cc5000e12ac2e596cd023e07fc0358ab713b6288c4ec8bad0232045c08a86fb165a0a9c53b83b72556080428b85af136226bc4d4843b118623244a185d30da231148f98b8700da0914434885d109603249a3406b83fe2f2402f81c10b965b34003914110a626cc03541ff80be219400341c18bee17ec3e98c24823f017c5e48007023e277c56b85cb2d9a4ba442989b30cce331461286fb10224aac1d68b3f054e2a3a035cad700d607e415383b3043d047e2e5864f2d9a017c5e480071e5e18640e082a7023e07e637b865e8383172cb66864f1e5e186408f83a324f64f3c4bb89a2823f172cb6692e910a626cc035cbcb1849017e003919b00d6017c5a38b4880bf001c1538c250df6017c56b8bc9023e044c0e081f914ed070608985fb0df60edc955872b13621b4424888c323e60b145d4411f979230942fd86fb00be2b5c3338cc5267e070440889af11922a3c100811f26f22bba08fcad71792309454782010cce331437d85fb038220444d788c91362463c99f85270cae1fec5d181ff023e02344828b16823f4cfc3338cc526f2047a0ffc2010df620444d788c9267e07fc9bc8a0e83ff145c34b95bd059a1e048e48ba083f3124439581c1876e2a3a078d33f2aa6044c1d1872a80bf30943fd8667179233142938ad700be001c07885fb255626bc4d8918f0382145c34b8c19161a4c542388be283831cdc9858b1681e3201440d8a8e80bf0704003843f0de2201440d8ad70cce2f24662933f2aa6044c1d18c250bf6204439589b113521b4446189432cc22a3c30e955307461f0c1f2933f0e7a096c2e585af23e610dc15f90b1056a017c11581f9149218ac2e2846f26a203c401341f984022a820e0c805000e206c56b8667179233140e081ff099221145498c3b043a07e20ffc5270cae1fec0ff8a9318762c6410083b70bf60b3c8e3851728361a5c10e931517e507fe29386570ff61a840ff8a9f12ba20fc9898a9483ff297c58d81f98bf6145a0e0c5270cae1fec5488c39011a17ec95585170d3626bc619890509922c5a08fca5f1cae2c62035c06b1792001c0e0942115ae001c5e4806b023e07e48cd8a9483f3001c5e4806b038255ac2038b848383047c8cd8c38818f03ac12683a505a2149c32b87fb05820b0c0fc8963111e10ec46588c5018e230c83488ef019231148d283870442085c08d88691172070442541f985860b040758369018d047e1bd8667198a1bec2fd8a6b102226c4461884315ba2a4461682d1049a2e84007840304e901aea60829e809b17ec2d9402d9346126412d933f0e620f9424e812f235a009a003cbc91efe047c00394c11849001e08f802d009a2b5c29385f903f2578c0898efb0f021e8421e800700d64c6c2a8406b877e0954a6085f9087a1bf4247852704c61a5c3d086570ff624a4492918f121e57944a19345263a12e436a870d2bc607d40ff806500960284089829100d63bec8228869059a1e0416f890311de0a843488295044e1a643db8b16844f30dcab286a6843b282461a402d805a2cfa0fcc43d0f42199c4a4894710a6463c49389b3268a154c17c87d8809b00b408f800715ae2c8c10e804d0cda19a410e87a129822e0411388531366) (q (ReplayFast.packedGroup 6 0xc01f8ce1015a014c6bd802f0cba196c47a80431b0e164c01d8d7f0a9e00dc6c588490096058462940398006014c6bd80350cb206cc19b84c701f629046bf8c990ade361c1ff94dd0085000e0538035000633840de81bf1aee363c02f8c991b7a00e42b781071afd017e053800319c206fc6c781bb18ee014c6bd809d1b0e33fc00d804311ea227c50c400380a635ec04e8d8719fe000c64c854b00864eb4a74400380a635ec04e8d87014e00d400d86591b7a15bc0018c77038e35dc043803999fe00e405284791b0500e601a8dbd0ade02746c380a719fe30f401c8789060a10146ae4003806a36f42b780031b1e014c6bd809d1b0e029c0bc8cff005e006c61e865d0cb6195c018809700720bac01e8d7f0b46166c3c48307060a346c6ae823f00bd000e0298d7b013a361c0538cff006a006c32c81c918ee000c64c8dbd0ade167c043c0871afe24dc47f83fe813b029c67f80531af600bc01a801b02120d44670810b1b1e072463b8031012e013c04e410b99fe029c0bc81e50036196c32c84851b06525c26e94af11390426053817919fe014c6bd86590ade16442c98d8f1afe0ffc476887512ae041c670810918ee071c6bb810b104218ca085cd7f09ba02e2084c0970ac9041e0298d7b0cb20ffc47680a719fe06ec0de8c771aee139415d40a799fe00d40538d87225629046708d8f03020162053c035098e32640298d7b0036152c02188f511fa24e444285b929d215bc86f8ce080a711fc6c180531a92196432b80a712b6120c6c982450e8e1a8a053c105127a041c01a80fb0ade131c64c802b00a6352423f8d83014e006c12281091b0e1f6c2de410780a635240838d8f0366072c67f84091aed041e054847f1b0612046c3801b0cb654e42ba88ff126e021a068c04f108d014e23f805280cb006c043405380a63574032841f19fd02a623b8d7e813b197432d80f901f602a40bc88470405019603280838902361a032c0531aba360c01a865b0cb2120c23b8d931afe03444b888ff08c654e42b783fb1b1d014e6c18035187a196c32c848308ee364c2408d7f00a633fc01f896b06ee33846bb88b11a4e06bc63b40539b0e360c01a865d0cb6196432b80a500a632642638dbd0ade00e423182eb061a240468d88ad0482081a029cd83014a196c32c806518a6014c63b84df0e863ada029c0350cba014c04180fb0ade0a8c3898d328107361c6c180a502f207246c78575028501960628d8303b201940418c771946076401a912b02d9020e01a84df010605e40be912b19c100e60bc90a10a86348a01ac10b1a6600d46bd80390476041201cc3190cba19640858d33044a195c45e8959006a35ec01c8d870906364c3ed86a4806b02740858d330632197432d86590cae043464c80b1006a08d468d93c10a86041c221410d8072361c0858d330632197432c8043020f23ec45d8228813b042c69980391b0e0c6432e86591aba08e411288b711ea027464c8107008635ea083cd5d021634cc11c83190cba196411280391b0e22f44ac8106813b00e46c38d5d0632197432c810b1a6608e411288bd12b203446c98035090635ea01ac3190cba19640858d33044a22dc47a88b5006a00e46c3801b0cb6195c017884f0886151c6c5815d02ce33fc04e8c52820f0344082c4831b25034632c86570fc2091c35240438cb6195c2a58442807300e40218d33067a0342021c0430073041418c865d0cb2042c6998225116a00d401c8cff193200ac00d84851b06029442741058632197432c810b1a66089445e8909020a0c6432e8659021634cc11288b710fe00d401c8c990056196ca838ce1015a21240258c5302c2362c083854f042d042e19e83491aba101c6bb41098b2635fc01b801b2a560412083c01b2729041632d86590ade164c2318d7e808708ec040403b8cb6195c2214039863230f432e865b0cb2195c082804319fe05746c5803b214200e40ac85430ac234cc6298d7b044a12d445b88f5088900ee082803b1aba0c6400d8c3d0cba196c32c865705d6041c6998225116e22d447a88d906da1f4408485430ac2110c6bd4109931603cc2e44107807631bc082804319fe31b46c780b102ba362c61e814519c20d241a781e71aee29d4ad5819901b605642c6854118a62a94218842d18ee35fc5d58d7a820b00ec068cd5d048e02062448d9280730d1c1a78038808700ec6ae83190cba196402188b5044a34cc1a484051aed01b605280b8808700ec6ae801b187a22742028d77090a2abc6c1858d014a0a6a01dcc3d097a0ce419a833d068203cc01c93770e95006e61e865d0cb2010c00d8cff020e043c08681011932361c6ae8cbd00760c6419a833d068200e4699938f010100ee00d8cff020232f40838c99016204346ae810f1b0e30f432d86590cae36f4289943f0ade150c2b08d7f2a3635ea00dc01b007600fc65e80ff028a326201fc1a7225500ee00d803f0cb6338401d8d5d022204240818d87193232f463684c71b7a363c0bc81af0ade164c63b8d7f007b13944a2403b99c201b464c80ff197a042c6c380ad003600f401d8043187a197432d86590cae041417581e9035e31dc244804f1b262124423897310fa1a9403380d0820b33840368c9901fe32f40858d87015a00f401d80430cba196c0828971116a211c0278c77023e070469941058036) (ReplayFast.packedGroup 6 0x30aa084d4232b6a04220c7c4ef1071061e0a88054830b036c2544109ad8e121408481818d724c42084c51f221a121416c8805030256940c2825b0e9e2ef484b839f08fe2f9c02a81090bca061a0c2c1812b4a147c886848505b206140c781e124e201540c8830d026e186c33f847f0ad1064624295a500aa0b6493881510629063e35c8cc12eed061e06d861a830b121435c87f483030b64402851d02f6505c36e87bd2baa19420bdc64910b6470a019c0330056357a0a1c6b90ec1006629792890dde131a000c1350f7a1ba431b872d1b661c2c00c83170001047e170920e823b391c3a48e54821f28948af410d8bc619fc30d410b8ab20372084ce3100aa04dc30d41079c0a35cc70181870985041638584810912133a07bc70b09a503a64008a0c800f001c5ba40e7a46638ba072d57f057903463868298819b195c3d082cf105d000609881372046000205cc6570cb22dba00bc4df002d02c63fc87b318be41ca057c3df17ad02b6168877c815356cc89b816c814f120c23f876081471e3c98340a19ac219342f38aaa813b195c3ce82d10ffa1494477824a812f14f421a40958e02123c4d040878ffa2652041c6db13b902061bd8e9680db1e1c1c7401f878a007a032c80505cd017e39f880680a7003c59f404f827e28a2024c33f00b10116618804d180d010e5ca8be2806f224c01b403f8a5e02f201ec7b9065d00ee400811d124500e6400899723860cc45f240379f46224c77483211fb100d60b7830b02e500c60c785b6805f17fc54640298e621ea43ad4003805e35ec23f802f1af6000c041401b85460c6a001c003197a00e467f801b015602bc07b8c98803700e467f80310052000c65e80330cba196c01b803b19c2006c63b8065126e211c024803c8037360c01c8cff006200dc01d8ce1006a326400d81472ed2314c26d803f0296362a01fc0a10a92033201dc003197a06440c78d772c4e31da01ac029005e35ec00d8035126e00ec2de4029805600a40fc8c98807b051c6294031807233fc0188c99000632f401e80af01ed00f601c8cff0062326401b803d028a07fc670403d800632f4019865d0cb624d44448849005207e2018c02f1af6000c0188cbc80771f6c08240399b06029401c803b193100c60188003197a261c01e8890807700ac01d8037007900ee00d88a50076077a01ec01b01d100e66c18003197a00e40bd8183030a338463b8d7702a20a946c58d49029a314c01484b30a3200ea01ccd83014a050c01bc02f1af6000c65e80318af602a2017c65b0cae00c40178d870086110464c803f005e361c32b865b0062110c2a38d8b008632640018cbd0cb2054467080af02ba33fc01b803d04f6142401c403d88f235fa017c02f017100de0018037197900be01e8c990062196c32b84430882153c2588d8b18a600bc6ae816119fe01140018cbd02f605546704045814a196c32b8031088212c462984430a9e362c0018cbd02aa3384a1c94d106ba1c6a017c65b0cae00c422084b118a600f464c84430a9e362c017816119fd00be04080a50cb6195c01884410962314c01e8c990886153c6c5802f086e000c65e80330036196434b80450fa254fc11d8245048234cc6a48bb31a3501160018cbd02aa3384022887f11560bac1bc404582f622249ad885e807b196c32b8031088200f405c403f9b0600f625884af18a6059c6c5403782f6060c0c38ce118ee55f46c74031806233fc01b8d8700da00f464c802f11fa00dc6c38003197a00cc00d8045007e35241218245047a35746c98d1b0fd60c341bc403f803600bc01b8d8711ea12146c1804f18ee12246c990b3007d013e01b8d8711e623fc0f2865b0cb2014a01ec02f11fa00c467f80371b0e23cc44388ff0cb61964027803d18ee12146c1847b1afe014e26f8460809f00c40368cfe807b000c65e803b0066006c022803d1a92013c1528d76809f000c65e94ad064600fe1518d32807b0914040403b800632f4019801b0306061463b8d77054a35240518045046e0ab46994037806233fc47e8885000632f401b8c990156152ca6640398af60ffa01bc02f11e623f40188cff0072338447b894f11ea24e400d803702a205346c58c53096a181442085be8073221c0018cbd0066006c32e865b01ce05ec05785790af6211c6c78d7f009e012c63b8c5309fa4e0c0e68d7701ca34cc151847d1a92364c0518245008900de479802f000632f4019865d0cb6151c6c5815119c202bc423804b02ce314a018c8f3005e00dc0188d870a9600d464c4031890a360c47988ff005e000c65e847b1afe53e46c7803103c100de47e8885000632f401b939f193100de479802f006b000c65e80330cba196c0ac814518a6338402580af108d00c60018cbd0066197432d81ad036e338463b80af01a1000e00d865b0cae00d40298d7b006232640588dbd0ade00dc6bf943f1b0e000ca1e8442800700c464c80b1006a00dc6bf943f1b0e000c0298d7b0a8e05746c54037800600d40188c99098e06bc63b8dbd0ade05e401c8d8f007e338432d803d012a07e2018c035000600fc67080531af600bc32e865b015a00dc0bc81af18ee00c40278847109223cc43980431b0e121423d8d8329ce35fa01bc035000600fc67080ad00a635ec00d865901f615bc01b890107fe35fc2c98d870a964ee40214037806a))))) (q (q (q (ReplayFast.packedGroup 6 0xdec1238e7507a60f441ea805918022a3c5868529248630440c28125183203b45cf4247846e01ac11686170fa6490c12387a50f86098c605883d1821098e1d287fd298203bc32b87a104c62fec9478b070a524a4a131d4c12ad60df2123d2430fa6530411a883d29822a3c6578c1080d708b430b919b224a1b5490c861d047e2ae43de8429079e20641d19243298203bc11c930300d62a0c6308a5c847f185c40c83c32336090a11cc0ef049a32bc5fb8d9716c508b630b87d3298203bc5688a55159614a41168d910f7a20640ee919b224a490c214826b07460f0c55386d5079e0a2c55192192a12093430e8d4f00b108b630b87d3045a2b4211bd6fb114202340bf92e515a1060e3d0973081df03bc09686090c22531430880ef2e221f4c11c8123046e060c11f883d173108fea60823f14aa3a8c53f423f87aa20f4568861317b908e6b099453046f03bc6b39613167e060c5cf80ef29821844b888a8f17c608dcaac8ad70fa6307c719818581d6061434b93a9183108dea608a8f0fa6307c11687d3183e2c341e8956b1c6505d61818be481df466c30887d32ab203bc0ba8ad1107a2b5a0bac0ef0c22584ca6080590472060c9218175107a08dc59f417595122d9c60f8b39173218c43b640efaab203bc0ba808d02fe2b420bac8a101df03bc0c186112c265304aac8059047220643de83a3102a35b492186f1047e00443b9933d0d2e090c3fe817514aa01ac53f82d10cae1e849818b9b14ba23ac06a8525024505d612682c5048e09140ba4247955a32bc5cb42458ffa1c8c2468e8709d9090e0058b1c847f2ce49218a8915a2085e3de8caf181503be30896132982556411c8183199a32dc359823f02fe0b44966808d20d203bc3de9243193e360460540efa982060c35982392ab23334b098cb7259a448c4e1817f011a03bc12182450c3a08bc41e8217259a238c8c794c103f2048c5b3928f268a302a122c1832ab2333411c9613196e530435980ef048614dc3088d990bd9090e09f8a0b107a1db45cc423f996e0e9c359423980b2584c11c83cf047e1ef43088428847f37141e480592c260f4c1eb81bf26062a5a11ec44f160d08e61ed83d3167d07fe1eb8b0c830718440c140878a4a1e7c0434183947a1f4c0c181ff045b20f4a628ad683ff060ca628ad0839353041e4822c830718440df87390fa6413cb0994c11456060c8cd9243103228841d1823902262ce41688059183e2a24605823503fe16ac3d0877f11c207240914239837e18440c187390fa6584c6d08b390fa6490ca608235983e2a240d98c0a8307184439c82350c2228aca60883d1b5e490c5478183182108de547956b182108d63089613107a1ce459f422f834620f460942298c9e5b348104227a4b61e5409b85df13550896305897f05c60b845b94223825a5432105c70f041611dc73042219cd6382210fc0f3197508768928122842f1f043ff86ad041642d492b859684171ab434994372169081e8c9848110f5080e7f3897e8033006418e41ff85a20f841c141f98c2e12ea0dfc17f0119066e32c8725189905fe0df817f1076066c1058d68837f20ec0cd96fb078d05fe41d819b0fa212a430b817f0fa212a430b924303361f44254883b0c2e1f4c301836b03f20eac16887fd037e22843cb8bdd18161eac294929483f31f4425494c103cf185c3e988a115110796a2284691d09077e079831c839308044a988c91d01070632c8725192106ee16892fe83371f44254861707961f4425486170fa606eca608a8900b22ce41e995932df1027e04f8ead1c6a066c7a441bf811a019c09186170fa6393a086c7fb021906ee3e888a08253149c3fd897518e25d144a387a50f8608043f9837f025106ce1ea8cae835f1cc463241ad87aa239c9a040a7ac3655fc053419987b618a49114129a982296a03ac129011601d20c8c7c30de9061e1f0811907110616ba8895f0e6d060e1e9956a8303185c0bfc645138d05c631187b90fee09bc404810c82870b541eb85290c4604649868897085d043e06d92a30cfe15b2086c2d507ba14a4b4f80130a525842084d60b02e104060bf8f1d2bde3d2204fc09f0306198207fc58d0f9d034e18186dc8167053c0c340a981661e2a04ac3a9012900ee1d08153073100e63e388012b4a470c2e189970072191401d855f0689028e05184a90152028ca1196c68153028c4c882d906ee4b72019c0ff0065028e08481430146036c16c927101a61ae4ada812b01460534069810d015204dc0a8942302121a7c3719097054a268c0ea91670c9a399c77e8f791c02374c0808c68821b17140c040d3830a028e16c922d05b249c416c83152846042405190970dca09f43e696c681470b641889423021220141cb82a51276028c069810d0b2e06040c885e1284e1f7c1c9810f1baa120c3bf92a283234a24254410f900a0b642cb8b150951043605182d9062224eca1182f72d8d034e05182d9062224ec402858b01a60bdc1bb40d385b20c44a11898e81470b640698315021204cc0518177050a041403c40a385b20c44402810d06ee17242aa80a2821b0b641889423021220143f487eb0dba1b8c4d1810c81a70e5c16c83150622508c0848191026e04ac49d826d054a0bac02c8425020e5b1c398945d0f9a377435c870b23f629c4087854301a645fca9641918cde) (ReplayFast.packedGroup 6 0x1fe4a608a550f4620f454487d317b6316c103861914c617143f68a87150a29a416886970cb21ebcb5f4067a982185c3e980c880c3000cadb405b874a0d6cab391168007000c02d92e50245016e035800300b6019c091806f17c6018445080c72df62b72063c06f17c606fc030c6170b86491c21b87ff132e0b3453380c5074e2b5c0308e3280df128c59f406780ce08fc033806b018e01bc30b87d301d62284046817f158d03ae0478bdc818f019c0c085950d82019a037c6170fa6205497286d5243201bc6d181f880df1ef421483cf24861f4c03782c503ba0d645628b8517b101be10b8ac680cf000c091406184021e84613405b907a000c035812325ca048c30b805b0fa6128c59c405b8c2e016c3e98ad080b7207ca60817f011a1f4c5ee87c1248608d2001d19b1842000c077805b00c21c24886942d0746081c5ae8b33159616ac5fb406180b6000c2a1806b01de2f4c5ae8b3317f61c1412683a7107a0b1460083e323960f4c5c8850f048a1a5c2e2933c80b747040018bdb00b603bc163405b81de3002001c05b2d26000a02dc06b018e000c075806701de01bc59f80611546016c59a82012e8a07941ab405b818e000c075806b00ce01bc59f85430952016ca2940618a860184254406f8a8612a424785270ff6095c02c8e210a8612a43e1822d0a8612a4a608247107a0f54037823515a101be126870518b617143f6869700de2b34567865721961c94b0b406f849a1e8c22f82d115c63022033c54309521f0c0338be313c22cc441e8bdd00b6573c5ec81b300dd03ae063854307c6095c0054061a9821ffc3e7836f285a0f244cc870f0411000e06387050a86299424785270ff601aca6084a9000603ac07687c1024a049c1d887a300c2091c586870f040e082c1678c1f1832196438f930b0f6e3104949890d03ea4c641334061818e000c075812500d603b403083c3107a150c25487c1024e335c3d18705091e149c0948c0b1406277c581854314ca149c12787b3185e0164602861d172e0884631412989525304103820b1c7a38446094061818e000c0758125024e4434030965b0a86299402c824f107a2c1a093c54309522b3456b820704c904962a1804d024a0f0c5ed826504025d14b2d8356824b195c29387fb00c20e8c0928aa315ca1ecc0c141258f3e195c2d5824d0a2a2a62076c54309522f8c562883d07622f745ed8207166216ac5ec40eb8006150c25480c700d60f8c6a1825701d62cc456283c320ea049c5ec40eb84ae150c25491cb01d603b483a83c3001503b68e08b3481d705e42a184a90f7a350c638861d0c4e104455683c3024d000e2a184a907924434063806b01d6000c03082d9024a1f04b3a92df01da044c0958133079e578c1ab8c151292214c8c789c1045e20f4b04941d1815049641e8bdc80c344342939075107a302c59c8b070cae1e7c1d385a88007150c25483c9221a1c1424787fb183e2f8c5868125167e0e9c12691a50006238c4bd80610e461c7c6088b9f08e63062092c54309521f041e4910d183e2994b3a81132bc6252448780ed18221e9c030843d04cd03b63878dec81d7150c25480c707c6095c0c240c78a4e150c0358b59018e03b45538b1d2b9e0e9c12680ea818f031c076cc2117b62d9c8e08d78818f2c7412683b105d601ac5ac85270a8630840638b63040e03ae5b3883d16da472c1f196a51695031e4e789d118422c7412682d10f460ec40358b590dfe080407580c7237e1a5c1ac8776815b195c092406b8ade5304077806b0952048c3e880ed039208dc12382630e7e2f6c886919b04720e8c51a806f015a2a0c5fb85ab166502b62b7806b024612a43e880ed039208dc12382630e7e2f6c11c919b146a01bc62d87f90c4233ec0948947166a02b4604406fa98203bc4e48a5515962b34664806f1545098e1318265907a2b42131c56f01de466c51a82c7298233ec41e894915122f3c605424781de30040268c1084735304139423780d612a4076823709e21adc91d84810fe908de035822d0951072603584a90f7a0724116c70f2481072603584a907c608b48cd87bd0246530411b81c91a3e29a20e4c23700d612a41f1822d0ade03bc3de817925de0f3c8cd80ed024607241d3825704722a9a11bc06b09520f8c2b780ef0f7a05e497783cf01da53045418acb17ee32bc0e4422d81de1874311862d216e2e420e4c06b0952466c0c2d1c1048503b603580ed07c6048c1e48d9d095203b483a88190bee15bc0bc81c9285a1b5490c861d0f7a03bc1cd8185024612a41e490750f7a08b4a1686d52432187411b8c712d4e2cd211bcd9d2d4e2c72116c0ef2d4e2cca0c2c56f01de5b941d38003030a2fdc22c8afe830b093412b89a515d103b61e4910d1b3a048c2b794c101de28d4076818518022a3c53282c5285a41d436a8c11087a08dc30e8c97045a33541658b3f074e3ec211bc9751292243c21e84cd2e8908b607783c92baa07520c2c83d01db15bc6ce8a3509520f2488687d1024653040778a8913d627a45fd8c1f0c42299467d8949121e41d4605843d0b02099cba2406ba5ca185c11b87d3298201ac07680c9151d03b607686170fa60614b9a8b38830b08dc11680ed00d620f41d880ef18022cfc3fd852907860cec0018c112aa62c34092c7b9030503b611b806b045a185c3e994c101de)) (q (ReplayFast.packedGroup 6 0x3ce2192c40106370c6c19284191f5d0c96210831b9e76105c7aa41458a4a46ba059c14501650b2e356933c84bb146c18d425984b2097416543239a9a2c847134321a436018218fc4770902169a188c0c501b10ade41b884101460ef4547422b8c16252a05ed33f07ca554c0a78133017a08ac76140a3856e01640d78311063a028c04081230952298cba383d302322b6404486c4863b47042544317835e0ade41b8a8e835f0164040880101460adc18b8841062229fc04686232b4a5d1c8e1864b150a1e649598a690e161d1428d81ae86372004ad291c30e161d140d7431786220c3642080390119028e54180a3056f114c02c8983056e29a4981830d0623210c544430d94ba183c53f873b17d6470cad293010b3a29bc3588001053a33045438b7702450ade981898314fe01640408a5d19e20f5c8e08a632e42048c07d82b705f3171c9f342b794ba29540f3835b06e23b3a051cd671505020617c9333061a0be415b83b5074620dc0518a8f01020782186c2f907660c2e41b8ad685f30adc178c1b721990ade41b82b707522cfa163c0db0a6614d426b90da856f210c1d48b39076a0ea453183a9056e2c74b578e98856f0ea40054231ab0e024a0cbc2311e1e39040cb8f78846336a472840878cae021a0becf5502f2394cbc4817d22563c820ebc3bb014506de3c081b702564cea0dbc7c90f7a023414883ed03ae06dc02c80e304621f243de96a7195a0f5c76841d78f921ef40eb4291908208e2118c7c90f8e1e0486f933a83af5a9c1b941b78f7a260c3e3821c8253200c398870d0fce09441648ddd18aa129425384ef056e04a41fc822b05950576096822482b7210c110410384b62ff411840d9859e594a040ca2f24dd00861b180212396307a010c05917f6189c5cc40098102122424085c9004207840ad815d02b2070c06d8379058249342a18485028a1b8c34f950d00ce492487196b101d231ac38682f900d600240468cad058e0a4434d8fd0801303647708ff9200637cc7e68103001102060f082150b8e12140a281e1004206dc178808103ae36f450e90a085e311ec244873d0a0a1b8c030408181021224242815d03c219240308b8b0dc6552a0dbc08102ba12040ac814503c206dc178430784e608ba178c47b09121214268806106020bc44ce8305992e33aa040c5c7091205742408159090a05140ad802100c2464c36c869f144a13dc1ce92f90101034664b8ceb0601020634f80d1232613441808123024a3fb404085ff229a21447fc430196da20dc10b42f5a4b60ad20dacb6d0243156c117403195d217fc11c402182b612040f081b9036a05740ac82f5091211b401080db090a3efc0d581b50372448401886e32a9101a626f8120806313441428c971e5e380477e8e6719d600c2010c1e108da06e40da82f500d2019c0ac815d1f7e171c0e180dd00d60084ad5828512dd0be62448481249a0862034c48902b2120417c80d100ce464c2e3806885f3121434f42f583c206e49d9806082e305c45ee42f1ae1217bc4b085c8833b067450842ef8d720dc43fa42ed80ce261416042e78a96048a171c8350dad0b864d183f885570aac156808b03e60b2a01ac12d00690b2e4019035101502a6401968301520c2c06985e702dd02060408220824b049453183b5044104961d48124808b1fdc95d400380060112163c0031845017e001805e8587000c74542c18006336a040c00301010aee0018d0a856b000c92542a78006570214fc0030ced0a6e0018c7e8533000caa842958006103a148c00329dd0a1600191668507000c8f8427d800647b213dc00317d909e600191e284eb000c8f74273800647aa138c003153509be0018ae684db000c6074269800630c2133c003162509960018afa84c7000c60e424f80062ffa123c00313e5091600189f0847f000c5e8423980062c2a11bc00315a908d60018c16845f000c612422d80062c6a110c003167908760018be0842f000c5b5420b80062e72104c00317e9081e0018b4883f3000c54a41e780060f320f2c00315c10776001861a8393000c54641bf80062d0a0d9c003185106160018c19167e30945f18c1115ae1ed404e41819d6a026c271904282ff14742834063ab5619e4737816100c504a63bd8b8d0695049e16b93072b6658a2092c00312a103064d788a6815305cc0bb80c1015103d616f83e506a503be06d90db0ad50326398825b0a3e134406480030e165174b6340ed8b8e1f0c5de40eb80064c0cb6387310a3e1c2ca2e40c98e621c2c4c483ed007500b6716802c818f204c00a40a780063094037c0030c5e2f82017c003005d01ae00196ce80cf000cb634061853e000e8cd806b00065304544806100ce01bc6a187c7000653043ff87090e5a466401c8bdb13be5d1c4c28e0901ea2a140538a2d14d2048c03080670f8e000ca6080ef10de10f41548a0080df12a430b87d3298201ac0018a8880d71cfc030806700d601bc36a8da3219e07e4091406f843a01ae8cd854300d6018400194c101de308454183e314d21f8c8e08a6280d701ac00194c114a901ae03080671b3a0f24047942d0daa433c30e806100ce1f1c00180ef0736048a033c06b0006530453f4061800601aca608a7f0006530403081e70951018600194c101de2a0c03080032982019c03795cf019101be09185270f82) (q (ReplayFast.packedGroup 6 0x585204ec201013902b640f8060809702b40258e5b03123fd2056cf551c6e06847af4089a8262792028d2b30d7e2eda025c18d26d101260e98048808329147ad40038082000c1ed80588007012c044806100b20f4c1eb80d1040e08b402887c305be57fc9708137026602b400140d180960224030805907ae0f4c08a8b3f161a1f0c16f95ff229a4b8409b813318020134056c9310eea2b4a044c91f0097019c1609199036e1f240254051840e4cfc1164041808201442058407123e022404d8837167e0f4458680610f8657fcbc6914d056e28745c2830a813708841ea822e81130224030404180ce01041604089a67e001a036c1e702e5014602882c100a2017648f806080a304ac028883707aa0882028c041081a101c205812d00a22cfc1e88b0d0f8657fc044809b00ba06a40d3913f206601b204dc0eb054d02260a8815502ae173c995806d9952010a02ecf5d1e9e3d0c1b782c903cd0146033804180825ac48e1804b811a0a4442083d10441010e1858236808306dc73c4007825601041f5965b2eae56f43c0806d000e058c398882b0136019a003c73107d604acade87811056012c0369757000e019c044817a800f1cc41f5812b2b7a1e04415804b000e01b4b9b88052eae1e34b2d8e2d13de01741438067015a01441538285008631cc10e40ad84f208ba028cf8f204201441ec82388137022407c8cdc81130dc4704405184d207e410081e480975d5c09595bd07d627bc3c0825b00822014b4c887121621d4c8ee8066800f20dcb9b965b2eae38b409595bd07d627bc02e806d0f021cc4003861d21b20adc0258a9d01ca2b6a025d737000e1cc409595bd0f02187486c806d18020fac4f797571c5a0b34b2d805d00821fdc028809b056e012c4d788c902420e8c4478c1080a318742b7861f0a5222a40488aef14ee2adc0568ba4800f001c4d4804bae6e596cbab8e2d025656f41f589ef00ba01b41d184fb22f634da003c9432e6e596cbab8e2d025656f41f589ef00ba01b43c080072ac21fdc6008529231629b45548b75015a2baa003c06d2cb65cdcbab8e2d025656f41f589ef00ba1e0416683a304b60dec00384fb1802026c090804b14ba2a740688b108097022415b8c010a86233c4a182cd074605e40728adb13f627e45ba879d0bfa43fc408917117be26c44d7876f0a5a14ac6b188c311920cb417e821b03ee430cb9682bf0096014413b40e581ca2b5a090c3591c122b7a072c35b01a30b341538ba081372d645648a8115fa2fa42fe8c56800f048cab08c010d7e001a036d65b2e6e5d5c716812b2b7a0fac4f7805d059a0e8c020849f07221de40a08e8f0bee1bc40368791135e026c5ac883715922edc540865517d1026e41b88c90fee026c2928b0d15ae11c4608409b95ea29f45618bcd06b61b4a036ce8f093e0874021822e80bb1e041f5873104b63ae435587070466050441c806d00ba0af2021c56f0472207c09595bd0f020b34b2d83a32eae5cdc02189b71ae208dc0e495ff193e09b2021c3d9025656f43c697571ae2010c0d185cd0469018e50a843880870874183937f0535005e0ea8663027d002624281e100121714176800981a2019c068806100c6034424480170d3e1b8c23d85c71062026c36a8185001217dc142812d0a7217c4a4d821b0602048409185ff04420874105823507aa2eea004c06301a20c0400b84890ec20614240924d0b8e0afc06885b103b2002441b8359010203941b787d9179245344d7843d124e010a072c081229a2f2c4da8855167e313c2114009802e122404d81850e1a1204926847b1062171c068827d00120a641048269040e08fc0fc85ab0a4a1e7cb1f81e506de08b2004c01709121d8404d86d5030a1c34240924d08f620c42e386e30d3e1b6403187e9001206040fa816106de09bc072815f02c6246a072cda5062a03943c6808b23be202a0b0c1f500d6079c0df816103ba3fb40d58851102e1774a4d83330db906fe7f990111ff219b40d5c3d5037d0616b5992e106e106060c0821900d6079c7c38161111506061b7826f030a07740c0853904e5061648d95831f1106060b181611b4a526c46d901c81371cc4a2e4069a0063ffc7928ee11cb2026c034406383021c2ca2e848100c5060603080d1802e03443f48d3c81a30ddcb5882c0802f005c03382c1090a1224396875903c24dd488c8376802f0c94b1387eb26ea44840f08179035603440c280171c263b9474e8ee30302121476e41818e8606020c2d12126ea0bda031c4d92bb9005e24281c300c21b6414f80d103c206ac9ba87eb0fd21f4419296270b621d8434f86e301ce05fc240847b0b8e493419a82a104760c641b783310f1e148c00b8c972d56552403183010bee07cc0fa8123030a00148a68272802f396c80290132002005c7d0423b838601843f5876126ea0a84240924d0b8e589c371817f03c21a7c36c800901a20c942d8837105d629843858301066e396c80290131d1a3e8404d823b00650cde0d58c9727e2552403195ad0a4617dc0f981f502460014190d14d04d9070e9ba921a81a3058c0af85c503c24dd43f587e92c4e121424081c31f7e0c8437190fd2a920342190d37506410cd6aa6926900c10c9e9818060864b0c940f0975708da12140308ddd02490c961b881e1074643bc15a431b86361034192831b0816) (ReplayFast.packedGroup 6 0x18c09a814f05ea0094ad5863710da024c031860b004a56ac2f4863710da5124013840d0e22053c17a8603026e016429891df243a200402080cb1c960de40c8802281970d64065402583e657ac2068063029e180cad9813500b21c4401382f5004a024e0498206804b009c17a840d00c6053c30195b3021204d409b805901ae07cc40081eb03de00941bc82e8804b00941bc8e4b195a3f9c085835503da02341cd854483df009410186e903e207bc1cd91dc83d7018c3018711243904262f4822680c7180c02c80d70c161c44206802703e62004a86970916e61b6c31b95b305ea018c0c5832302ca1ba41c581eb0236079a031c0590722042414b81e700c62c020c5c6db00c6062a206c60303c1009e29885f52a1a036c01385310ad6178411340278a6217d4a8681350a62200436e82dd05b6112401343779d4a093a1a6c1e1009107f623b83a683d31f2411340ff81fe07a41a68a1e815b012405683a0831b016400a804900ce0fe415681fc831713bc1bb413f8c3a0754b76813e831306340c48e1503163ac2205c05903aa1934201c40314510bce0de811b064a0bcc84e440983ca063c1ce440785e2019a202c179027e19440278403949e3a52027c1790ca2013a07fc0ff03d110060d888a1216e0a7a1ffc1dd050a2c92103d7891bca507c75741a1840e2e320c6c189031a068470643fb83ea0cec60843eb845e2b5c54785af182102ae055857b299d0fa6124836c87cf247c45043e38a6e5aea18ec1e503060c721f0c1371006183c33e903904fd0b0626282c08757200c1d543df83b210fc01642f58746182c17a40218e025a2a003c00700410f66b068020861b0c34010425d84ba0082177c2ef00410b86170802083af075c0104129825200821e6c857004103b60768020805b00b401043cb8d120082064c0c900410f26bc6802082f705ec01043c7a756008201cc03900410f0e3b3802081d303a401040f781ee00821ded6fd00410416082802080030004010418f831e0082014c02900410ede34f8020876b2ef4010401d803a0082179c2f300410ece50980208237046c0104117822e00821d8c6e7004106060c08020875b1aac010417f82fe00821d5cc5500410ea67448020874f5d9c010419d833a00821cfcc4900410e766ee802087371d34010439996d200821c9c73f21090e3e1c9802087131b8c01043878ac600821c0d1d900410df62c7802086ef3924010436d90ce00821b4ca7900410d9e7e3802085771cfc15d4363add600821aece2b00410d4e739802086a339f4010434f8a0200821a5cd6500410d26aff8020868f0fa40104345896e00821a0c58300410cfe5218020867b1ac4010433b8cf6008219cc5cd00410cde3e58020866b20c40104331a8a20082197d72900410cb6ba38020864f4fb40104325ae02008218ec83900410c5e9808020862332cc010430b9496008217ed60100410bdeb58802085a75a8c01042c9ad5e0082163d67f00410b062ce8020857f1f9c01042998fca0082143d5a5004109fe3ef802084f353fc0104277a7de0082139d45d004109be46e802084d346dc0104263a23e008212dd193004108fe8e18020847b473c010423ba38a0082116c6d9004108ae89f8020844f43f401042158d6a0082104c6af0041081e3a8802083f31cc401041f78e5e00820f9c72d00410796386802083b31c2c01041c38e0e00820dfc6b9004106f616480208363147401041ab8a3e00820d4c75f004105c63ac802081771d8401040ad85be02ea032c2cd1742598c28b405d849e08e410e805d046d018618b81c880bb3184136402180ba048c05682f1167202b4160891f100201840bc80650b96098c0b8852f0b86265c0108191059a31cc2fb929682e301841318065035205c458341a9a60602b202dc2d100b5069e312857c833f0f4c04a419d8e5e19920b1c3df02c506260cf819c830b0f141634105890a0412041c6ed010505fe226817e800f5acc0034183877e089a04bc4a5012d00ae01582d281ab0b3c06a41818f0a10ca0b9c4390361058632b81828283178413f40ad815a307a093c79d0621048692391e50bee13e2030c05900c20854160406580ca0234420826280cb04845fd8141024e01843de80650dd205841ca891e82c30b945b98a571355050602c812717f6127c030412b826e08aa093cb3900ba048c0b08bdd028201641318081025601843de8bfb02e614c42fa8141063208f407187b905aa1c44a86812702264a6447088e522c2226435e417395a2050402c812b0f72038c1ad82630f3a2fec09583191d3214c416a8141047a0cac46888c72dbe0bfc2fb80c518f505065fd81410241058e468916111be26f485586cb2eb905865fd812b0242018431b88f905820c640308637024232ec31b87c72d7a20b40de8faa82bf182c63941418c060182095c327160d049e3168b988243017409141158a4a506a07cc3590b62310a042c081010903ae1b7812681cb4e0c191405d8a8612a403087bd01ca2ce402e82632606558490d8b0700b218744d682d517ba4a5c31b8bfa81cb01842a1831c80bb018498182630bf62fec2ff8b670bee01847698bdd0a4a5ab402c880f00ba0f3c2a184a90f362c1c3dc80e305e220cc39d8b3915120934b1f832f0cae196410d8c0b2bb2304a02ec54300ba12a2068c7b105a2)))) (q (q (ReplayFast.packedGroup 6 0x82c954821d092e543c32086eb0469038689493f681ab021459f40b58a6e04e461082370f8217d2039c0770e320f1403980b51105033606a829e80ff08dc51d823880fb0f541c1405f879e5ab402c92fd188604241ac82d50f7220cc99481252e3d00ae08784832cc9004e11780130632047c00983f507cd004e0098d67044208e416a802b043a004c0208011022a01641ee80e301c2548c105805f0c5a043407d81c7104a01f42748e19122a2464152889b22c23b1c0d2841b265101f610e80e311421f44105862d07ba0b543dc8247048a004403e807f08b6139c48a9161125e4ca42c4811106c25e0a03fc0e3114218b439183dd0f721ff4778857308ba08d416592db04da086c03f80cd0246023c11b410d81f63bda070c0130e222fac254405faa4603ec7794013849e00ac009821d0c46187c02c805f0415004e015821d04720454009805901ab0fdc1f34013891e08841ee801280ff1ee416a86570f3e021c4778e8301aa4a744c9891512ba16d44688a53268a1d5440640138f72038c08688a117e2004a015d1cb08a60454005968d023e082c123805903da1f1c12781ef00c600ac04788a10246095c63881c92c0609b2015c2d507a212340c482b50fc64fdc29d88e311c22394462891722c2214c27485db092601fc3b4876f0a5a2b0406c832b0652078c070802a83df189c12741ed83da5a3408f41ed822a0c64110968d00b207b487a824e83db0d6c11b808f02460f4408c969d129a448c2099298822b045410b41d38c7a2c220a4c3c50291045618089831086045408f82f715d104563de95611086045400082870072192c02c8b59047e0cb43de8b5d16c602e46308b1d154e0eec0eb87dd17ce098208ac84300020204091828503ba1e6c5ae84a9050e0cb411f861d139a2d8c5c988110cae2d2c4d486cd2396016408f8b590632045407184ea822b0f3c091879b1086000414280810fee595408a8b1d07762a9a0e8c8d12651071e1ee80e31dcd05d61a8848706c505660de83bf100a0afc9d3955304aa101c204833f077905363df820923a1052612881e5037a49ac00f87c10b8a0cdc1198325077a0fe40e681c726a1051e0ec84bf0dbd04c60ec84d4823b0f6c0ff40e590021cec3ae40c385e20a7a038c80306de2cac18481d305560742020c1ed176a14340f6814d00e24a0c0208531095217742f3877f0c7e000400881ef05e2200c50f81250efe1fb402c86e1090613440ac80e4808314c425485dd0bce1dfc31f8059000200440f782f11006010448f8a33143e209c06181e701524e0c1c9828e8187126c38c89b880e300040f6850d2506030c6dc81ef0c1e49d40a384d108ee5da40a484ab05e204942868749023a378c0388fb28187000445081ed0002004428680c325060bc440187bd03ce05d436e40c383da49d4098850d2506053431f800103de0bc409288a1123e4f943a480591b7255ec061414d829a49fc0f6414d83da143430384a9000200440f8860f2d5a4a0cacd877f03de0bc440187ed03f6051c0a681250efe287c01241fb890613420f8c60f2b361dfc0a993b1105107be0f7863b24fd07b60f6871103e21ef425441f1ad7207b20f7c77f2d7107b60008843057507ae86f930483230a0c117415f9262057a0c5c0a5006505de41b8b0c82130424148808c823f05dc08f4189908608da0bbc109130505061e992cc82130424421811e82130cb49818b0302120004143864b00b2047c04086fb061a2bb457f8ba30245047e98182388217079411e4109a60604244218238821308e41968b03050e190430e80f9000202043cc8ae915ee4acc57f40f9850e191c320825c8197032c05c86cd2396097485b861d0f7a5ae411c832d1606016408c879901f2105457440f9875e007452e40cb8d9a472c12e90b70c3a2d6410e819f00b102e629486cd00b2046485b861d123e0f3c16a930d11a224b499480f91681027e31181190a521eac16a810d01c60f7498688d1125a1612031c0590232002c14a4023837a5bc2000c0010952008c3de83b4806306242014023800207ccaf585c9047e008c1e18031053a0cba018c00103e657ac0df85c88047008c1a9402780b20ad40f380e502d9008e00081f32bd617240df81f3000257ac2e48287065a0f1c0f080590902121411f802307da4c0c1ce8a41054a009c23d87bd10021fbc1b88ab5028204941914027abd6148c34a85dd055229cc75d8123048600c45ac80b914d21534b1f4023841208ec15080ba80030004011882503e6009c305921724ba1b6c24183d8804f000401188250a62122424283891a29008e129860303c2008c000860300b21f1c3e480fb0f7a0bd41b98cad03f5008e000860300b21f1c3e4880101f61c443de802303c2009c1ba957b013d009e02c950d03160a5a011c60b0a6228e488d400183e6009c01182270c6e18fc31d805900c6182c0658137026217a408481d900020b0457c82f503ce042c1bc83f3023e081ca2494d5089615b2085c05901f60dcc6568e4a813f32b404f4109844e008c03180cb100217a415f802300c6182c8fe80270046018c065813703cd035e06b8a47050205da06bc1e723f9032e305853103e6442ca8686db094e024c1b3856a812705bc144807880c7089c020c63f03c1009602c8177270637da011c40d004e1c44305860300b2) (q (ReplayFast.packedGroup 6 0x96c091847b007a00cc0ee8097004e00d4018837109ee08640f395af027900c62448011002e1214240825b0176002c09183890066077423d8097004e0edc01e822d0fd200241b7803f007600c201fc5e3026a202a01ac01109120cc2013c0bb076e11ec11685f702aa059c0b580510662560c08a847b066a00f4005822d26e655fc01382cd0f1a0ccc15e83cf0f1e00d43cd82b7106e014a01ac0490469009e116800921020c5401f8213004d00ce0ec80f704e601dcabf401780220d4c2e48485002212241c48033026204541db87e9045a1204005805508f600f401a805d002e33aa02ec011006a1214098800901520e6427b86d501ad00d60048035025a13dc0b74055802212042428489071200cc00584850262045423d87570c920c12019c4890022121423d8481020a1724116800b04b6560c0288033050a325c324902f064101461c483b706d24dcc1c7403380221224242838900120edc08285c9045a002c3f4803d00aa17cc29185cb0902096cac1847b066a16c4198812526e655fc1be86f100660dbc27b80d68067048c1b88b2b00a20bac01984ff00d101568fd812d03ca0da402c9137243a2984202403d8012023c09b803c806704540288055166e1ff401982c304ce26040d94033a29a4b2c21e8205116628dc7499025014a0904019405580924534965843d040a22cc34e8e9303164092024c20b0cb21c9c11c80490391014608a855b036a00bc13e8239046a082c39280499d06088201fc1f907920fc49b98b28807b075c07383a105be0dc201dc3711656034c18185dd00e20632018c011001608b43f48009091205b427b82af06de075c2ee8b2b20c60632005c00b047d00b60d5891c804b004419c400b87ee002a00ec8e52246214c4da91710ed214a4010821c80170044143861d065a0fcc00083cf00b2192c08480f9022a00941f6801d001604940658bd3049e2fdc54187b901c65c844e687990cae09348d2963f007a048cb7388e311c2148c10d80db0bee463c49785670ad608ec2d8843717f2161c3428670804b0fcc012802d004a004414380010c9603e408a810900b21874196805d1c3a27342fe808110224acc35f89af16622f645628123119201cc1ad82cf0da606ba016c01100020fb459940258022042414380010c960164065801d17a62a0c0708aca802b023c008802500760a1c01f8031005a00ec02480fb0029012600880250076023c143803f006207644028439031e07e40d4403f83aa048c02c8073022a0774142805507460eec02187a3007e0e3481083db18020144117403f850a077402c83ff032e56ccb10403b804a048cb72805900e6004430e864b0c9a0d1c19680f90212075c08a806b00ba229c35f87f7135e2fdc5e98471159500c60ec843e802b0044143802500b2023c00a84250166041c01882e705c500c6008828700b200540478031071a015401281dd016637dc03984c105c24cac0354025802200ec0bd808f050e168401f802500221ccc0644025850e0164402877f0cfe01541d1838d0092009400a855d02ca02ac0d087ec81570374268811480934d543f8403f802200ec01f817b050e1ccc07d80b8807f004401d808f02f60a1c01f84770cfe157405e85a100b20ee408e8343203e3bac11480ab203100ee04782f10c9a033401d803f807e330c33f80b30ad900fe39980490ad100ee066808f01860bc4326801100761ccc01f8049898e02cc024403f8ace03940568133007d039637681fc807f00fc05692c5025e1e048698de1074d00fe12f82e5258900ee066808f01860bc40ea864d0a8601643e880110f1a49b4163867f0aba00ec08a8ce703b600fc0f5811d0d520d0a01fc011007e11dc241834f0546140a06ec56d02ca33aa066c3e50022023c064c1d705dd030e178864d0801023e04780c3002206c400880c3033a0bc432640c38b8e030a063d21d0699030e04780590022030c11f865303c202e489b82310329030e04780c307ca03ea061c011011e07840eb817b00e62014061812f071a037406381dd23f9031e047801102f6078440280c3025e0e5c1ca801103b220140fc81810e4205c423f81470191030e02c83ff002a076415882ad02e502e6024921d0815009602c8025071a031a047c011000d01ce008800700220562037c4a10c6a37aa02fcd170415010611b8c810441004e0378058802320f406188a1108602e404780cd00b2004c008829f023e247c3de8319211620b430e805f02b6093c09181c9024a149c12680412d4a08748e5820a80bf1ef440081e100e5010608c83d305aa050c986841f03a10046421801301720a7c30788a11086023c0668059023e247c3de87391ada0c641eb882d02b60104091820b00220874419861d0a4a1c8c3f680e30392017c34b8765058a1be44c640b9819a0164061829f023e210c00980e50172183c6b6815b046e072410e80e18282452c55f40b9819a047c18c88a10822210c0ad8237049e0384091861518e6087405c864a81cb2284421815b019a047c18c84110c3a08dc072848b1066033402c810d0ed2093c08c96d927ed043606680e5091620cc2558059021a234446f93f7049d04361d280cd023e01641eb824f02324fdc29d88e5118a214c06c85db0bae1dbc2938605051a4cc2070c7a3023e0b543fe805927ee038429396a911c2) (ReplayFast.packedGroup 6 0x4acc08a827700ee045a006c001024630045f18529045e0adc006861d22da0e0408a82a7091e001c59f846b1832196400a80ed16190056000824d01024694b1f88e30f3222040e1825b0676085421b81f504dd0036000822f056e048c6008be30a5202040038b3f001a09dc60886570f3258fc58687c307e2005456b8003195d005606d8c8a801b00046008be3045e020408a82a7256600743b584cb079e000a005c08d001600340f08014801b01640068019049e08741108d39030e08e41e68236803320dc006c001001a048c0ea8059045e30045f18b3f0102067c08a82771822195c3cc804701da05da006c00100b2003411780d51801003641b800103aa0164127821d04420f6c0108d39030e046411a8239046e207407583a32411002e0008059011a002c091800d106e093c0c880190442008411a8263041657b4957826904710086110811907b6149c392841d0f5e068c08a9229034e26ec092820b218e0b4c2fb85d48033000441b8191049e016400c85270f8208dc010823504c60d24105826d0e52195c05881030471008629386590e4a1ebc058819904720f7c08a40198f820eec01392de801b000409187c100b208bc600808501022cfc402807301461c0c5d18b9f03ee098c60c800d05b259d4900811304fe23a408a400d800208bc09180810bf62d344d78703100a149c56b804d008a304458681c31aa21b7c24580f08017000402c808d0a5e31e40058019001a0ad40188b3f045e300456b82d127ee1e7447188e12246463c46489b50042045430a9225275e491c60880c5086e1bec33886c905fd003600c802b04722b940068afe805700040154031800201640058019056a20dc1ed824f04420644904912313860e1c017c1a30469009600080428033000449881770471002e29787c10016201403987dd132e01841728025003217dc0178837046e09b493091a8805f00041178ad700ca3042012c2110675002e000800b167e007e41b82208017000402c852f00160c6408c801f045e06443d992af004a281494681150bee43fa012c001045e0ad49148725004a08d200fc00100b214bc00581190632047400682b5253223848b0801f0c3a5b4c1ab8cbb04c62b5c06f8c190f6e4cc200fc0010632047408c82b5253223844648095106e045456b8127275d00362978a05022a036c0cf861d13cd002e1bb8001802200bc000800b0119000600f800100620422000c01100020034420824e801b210400f8059001a027c01987d106320dcc65680e30ade200411b82210f2e04ec0db80fd197100ce00f8059001a00440008841049e047c04f96a7044100c600f800d0ade004400083f32a1607a200fc841001a0044000824f0a5200bcab087c9036e1f1411c8221046a1964366820b0e4e007c0e4963f1d061e5c3c98115046e09b403a8032803f00441fb95610f8a1f243e88325003e0f14518401f802208dc00f82f70471007e0088001049e1f4420382210f2e00343d5852907a2111c46891a1043600d2006c031239600c43e882ed108200441058031005e2004006823713da08e43d687c70a5e1f74110805906ca00e401d8249049a07240f280110f8e2004017878305b60b7407490c10b82007a01dc0110002093c3e3802f0a5e1f741108119100227b411c83dd0f060b3406d899b11c623844728df522c2214c11a83290e3a086c2fb8dfb25b500e600880011082093c01887c7005e14bc00682370fba088408c880113da08e41ee8783059a036c361899b11ca214c38e85f718f500c6420821c801b210410e800d022a00c401c820b2d1a016401d82f1044100ee1eb8011000207bc1278797005e150c1d293f7023214ec47088e5118a458442980d906be1c74159939e80631904018400d895600e418c803b05e20bac3e8806b2d1a00bc008837306d60004127806303ce3c6c00683ee807700440f981bd02e900e611c956d023d002e01c800a806b0fdc192401f802207940178001100206f415f801f0856061495140338c2a412c22b820d01dd00c6008830a805f0044254800b0f7a17141da402783ae2f9cb3a401baeba1834132401780b2006c10340058b9200142428091002206fc23d838e800b1724008800b000a045400b864d08f60d1200bc0110c1e12041a540058b920044002848104b5001625580110b92002c02c80a700121204136843d004e005c402813705321284b4280050bee06d401785f30ff2087411b85230efe1ec40b0821301ea08e2002c0110016016413680a70956120421e80170b6208740e48525000a0804b428236804f12ac00885c90016016405381e1001210f400b84a10062088421e8803004e1e7c008800b00b2029c1e98033083e3dac7b085dd07f20afc55582b503ce3d5a019c05907a61ff440180110016029c7e98fe107f2177415f822f043a2aac09281c90a4a034411b40318022002c02c80a7095610f400b88030f3e195c0f085b1036a0f6c110821d0a4a4a7411c803304d20afc11a802f034626f44dd892f11be00c2019c2210022002c02c80a70b62195c3cf821d0a4a4a7411c83db0ff210f42558f6b1ec209a415f8235005e1c940d1824d032626fc25682371bb6028407f9373055100c65788384804f3f7c20f8f68802f0774142864d205100262e480110912005c24280bb07120edc004822d0902))) (q (ReplayFast.packedGroup 6 0xdec1fc823905aa08bc01587c100b204743e88011001604940e489792246270c95c820b0c6a5d0c826904f18ce01bc08a83e3004e11dc2798fec800700040158011000e000c091801905d600347108149001e08e409281c9045e088404d80b50f66093497b824f11c6448c4e196f50416190c1318381046a070408a400f8002004400389f5106e000400181230f36003401580190022001c7108149161a0adc1e882d5001e17dc2fd91471801003600c802b143a000400e8011000e27d4006801d8002000c0918011000e00ac117809b043a007411c80232792082c0028387003d008e0088007044200640018123137a26ec04388df04da469419381c8803f000400e821d047208d432c801f20fa08bc0088007044202440118125039202bc30e817e804707e4011401f8006048c2928011000e088400c802b067609b43cf963f039207940de8251078a0a4a00ec019143a00aa00cc0010006048c008800700560ad400e801f045e088404d8237043a1e8c75187b10a4a377c10588d11376009413481d300310096000822f0056004411c807f043608ec11a8659034658fc28a829b07d2072200fc0010022001c4fa801f003a003641b80010006048c0158011001a2c345f1812d135a0c5c0da401f80021fdc00e8011000e0ad40018123005609a400f8837001a2b5c5f18c19025a0b4418b877d0182045200fc0010022001c4fa401d800200440038003024600ac00f826908d242a401289f50006048c00880070056007c134846921520094079883700f6007418f825a804b00041178221013608dc11a820b049e0b443d186590f5e5714b7a401f80561f040088007056a000c091801f004a088411c8237005a04b48688139192a045424585f7005600441a4826d03260ea40e4402d8002000c09187a30f660044003809b04421fe401587c1049e149c22389bb2dea0d24105826d0c86195c0b083810a2a072408a82850da20ea2012c837003f00ac3e0801106ba0076000822f0006235c0088007056a048c608804d0df6300409690d10272325408a81b5114e10f41f589b1037a020c8c7920c800700ac00e86150006170c2289246800700440038025056a00ac00e82770072000c01e83cf001a007c41b824f047208dc138826d043a00c43d986570f4214a497f868d0a290096008802b003a185401c8003007a001c06d82c914ce0494006801f004a20dc19e803b0471009600080110c3a0e0464b401d800200ac01c8003007a0044016867f003a036c0178025001900be000801d01b600b433f85f7022a00ac01c8003007a0f3c0088837049e08e43d98025043a00c42949171128e214c49789c1068200ba012c5c323ca279c23b81cb14b100760088007007e007c000803f0022001c01c802b000600f40128cd7056a00b42fb811504ea0f3c2a18179106e093c11c80430f42011413681c906761c14966824d286e238c0cd801c80871ecc02180d900b6231436586cf136e41a447788230ba201f2022c011037a00ac0fc87a104f209b2021c7b30086358c3108529017e4bfc4dd975c80870d6c3d988d3266223440b185d1037500fe0008011000e00e40158003007a009466b82b5005a19fc08a85430fa208bc59f800d161a1b1c03d87010f820d6c2d28477024100b6016802b0072000c01e8011000e049401f8a67001a007c41b821d0062093c11c81c90f6214a497b80af11c208d44978340807f00ac00881bf007e010c00884850175010e01c828b0fea00aa01fc02b0072171c01f828b181a1fd201fc02b007e171c135403f802200ac22a825a807b004400381f90c1614c4917812d04460534a7a84a7039a06e401e803f012601e406d806c807f1b6c298860b100600441b3856b01b6015c036403d8db607e40de96f120fa046c9d3836702ca15aa001c0010022001c015800301b600f401f877f0f7e171c9f393b5140a00342fb8115106e0874018809b049e08d42948c46807f171c1da4003802200ac001803d837e274a001c0010022001c15a8003008600e4015803d0c1614c49c48223029a4edc23a848b0dda187401f8c19161a2f8c5cf835b08ba0dc47ea403f802207e441b821d041608e411a82fb0c0226fa01ec0010022001c15a8003008600e4015800d106e007c10e803104721ec40b191a1043608ec192803b846a02bc0e4403980020044003802b07e21f0c134815d007200ec41b8349043a00c4110809b046a093c136827b0a52068c4de892f06fe3a9c11b403b800205743e183f10b8614bc07981df011211dca63973902d205440e7831b01160a8c23385ac80730004015815d0022001c59f800d00f6087a01ac0010c3a01640c8863100bd00ce0518311022900c6000821d0c3a0a6c68b8306805b00441e4402b8002019a013c1570bc2052c025402183060ec200ec23b0469006614d802e801b00040068007167d0036000800d0a8608bc00c82b7010230042fd8b4d17c626b458682750f3626bc3e183cd000214a456b804d05a23044b0c83ad183100660008c01045e17ec2a18be300e62cfc4d68b0d0f860f34026801586923042006c00118022f8c294822f0102048c0068073167e005458687b905aa0f4400c82a7134e0004117879d0f322b5c1078c108033185403b802c802b00040068123045e02045f18c01079a2b5c3ce810b22da) (q (ReplayFast.packedGroup 5 0x401580050f86004441b8015000220dc0038ad70022001401587d10006002c50b8b3f05a201641e9879d17c609a460c87b501020024091809d028a00ca004c05907a61f0c401822512fe04d47f384a5057e32bc0514007800220dc040802b000a1f0c3e880110006002c40181f905ae29d44bf85230a7e14f409182590f36060408a81b5114e26bc4938007182259cc96540079006070c38a86de800b00040048177000200240408005000e00ac3e880110006002c02c81f9001a2b5c5f1879d157e2344463801d26f2028c0fa8021037a094408d83f905720db49c1400d906e00260008005000e000c02c811d00561f44008800b045e029c10e8239046e2afc46a88d122c2463c46f89bd0036068c365823500821efc19e835d02560c7408a826d024602640e4400580020014006812300561f44008800300165a14003805902520e1c0928009014605dc000800300b220dc59f8be318324a8416a92c88013000411780a7047200ec110400580020034091800300561f44008800b2d0a0fe40038059023a200c004821303c2007c002830f0032020400b817680330004003800d0006016408e802b0fa20044005968507f2200c10981e1003e048c00283c50032028a00fc00100b21944063804e803300040068003000e078401587d10022002c40182130012048cb4283f9061e007c0ab80190efe14f45c585eb04b20e6a00fc00107f20784004830f00b2063408082970ca2107c151800507fa05da00cc001001a000c00381e100561f44008800b1006084c00481232d0a0fe402c811d038a04fc089814f02a639a432883b3000a0bf41898115016e156c01b8ae4801b000c01587d100220be4005400780561f4400880030016007c00385c327cd001e000800300b20474003801900561f44008800b06f60034051801f004618e41668979224626d43e085370bea0fe404088030246229c08a81d903c206fc014817c804700ac3e8801100060f04005401f800e20dc0008007000600ac3e88011001600641bd800d0146020402c8b0d15ae4a843ce88e111920072006c00107f2200c00881f904a2052400640198002001c01587d10022000c00581f9003200844fa40198002001c4fa8001000e000c0518703010200ac3e8801100165a141f08019161a2b5c3ce801d119226bc408815f03690076000835b059e00ac008888f07f64de200cc837000f000401587c10fa20044001800b00b208bc11c800704425a1418e94c900d608dc0e4820b059e0d6c95c89bd1192223c007c34904d9001e000802b0fa20044001800b06f60fe41d58006801b0e7c115836d27060bca003c0010006) (ReplayFast.packedGroup 3 0x11005600143e18007001e00ac0088005079a0004003822f000a00ac3e880110006002c4018059142e08dc11080090c6200d4009820b02461284ba182bf022a064c0e440098002001c008800500561f44001800b142e088411b822f04d208d43d7872500b20f6c0d181ad137e24cc089918f03920c5c1128331022a3e940914007906e000400686fb0022001401587d10006002c00380cf142e0204401805915ae2cfc0048123002a028c18882bf022a06d424588a7259610f44d88697121e59141e5401584020504834824a801b0004008800500561f0c41b8014800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38328 : (runProg 6 (evenMask 217) (s38328,get4 s38328 0) p38328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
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
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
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
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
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
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h48 h64 h78 h87 h96 h100 h112 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38328 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 (R u117 Z3142 117) 121),Z7751,(R u1 Z4 1)⟩,⟨Z882,Z4913,Z882,Z882⟩,⟨(R u64 (R u32 Z1610 32) 64),(R (R Z5822 u48 48) u112 112),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6878,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R Z302 u23 23),Z3415,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1105,Z5164,Z1105,Z1105⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6078,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨Z2621,Z7111,Z2621,Z2621⟩⟩,⟨⟨(R u4 Z551 4),Z3644,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1313,Z5483,Z1313,Z1313⟩,⟨Z2024,Z6310,Z2024,Z2024⟩,⟨(R u53 Z2761 53),Z7290,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z709,Z3805,Z709,Z709⟩,⟨Z1469,Z5707,Z1469,Z1469⟩,⟨Z2207,Z6542,Z2207,Z2207⟩,⟨(R u121 Z2938 121),Z7518,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3221 64),Z7791,(R u65 Z31 65)⟩,⟨(R Z938 u23 23),(R (R Z5005 u48 48) u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R (R Z5850 u48 48) u112 112),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2413,Z6915,Z2413,Z2413⟩⟩,⟨⟨(R u4 Z347 4),Z3471,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u87 Z1160 87),Z5330,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u117 Z1911 117),Z6142,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2677,Z7180,Z2677,Z2677⟩⟩,⟨⟨(R Z621 u14 14),Z3692,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1349,Z5530,Z1349,Z1349⟩,⟨(R (R Z2080 u72 72) u112 112),Z6370,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,⟨(R u53 Z2808 53),Z7353,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z725,Z3860,Z725,Z725⟩,⟨Z1499,Z5740,Z1499,Z1499⟩,⟨Z2234,Z6590,Z2234,Z2234⟩,⟨(R u57 Z2955 57),Z7594,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u64 (R u32 Z3277 32) 64),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z986 4),Z5042,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1735 u36 36),Z5958,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2444,Z6942,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z431 65),Z3530,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1193 32),Z5380,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1955,Z6197,Z1955,Z1955⟩,⟨(R u53 Z2724 53),Z7217,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z641,Z3732,Z641,Z641⟩,⟨Z1377,Z5572,Z1377,Z1377⟩,⟨Z2131,Z6434,Z2131,Z2131⟩,⟨Z2865,Z7429,Z2865,Z2865⟩⟩,⟨⟨Z745,Z3885,Z745,Z745⟩,⟨Z1535,(R (R Z5769 u48 48) u112 112),Z1535,Z1535⟩,⟨(R u100 Z2270 100),Z6662,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z3028 121),Z7674,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3357,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1069 117),Z5104,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1788 u36 36),Z6014,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7023,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z499,Z3593,Z499,Z499⟩,⟨(R u121 Z1276 121),Z5417,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1985,Z6253,Z1985,Z1985⟩,⟨(R u117 Z2743 117),Z7253,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z693 78),Z3778,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1399 32),Z5686,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2177,Z6498,Z2177,Z2177⟩,⟨(R Z2910 u128 128),Z7453,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R (R Z4593 u48 48) u112 112),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112)⟩,⟨Z1569,(R (R Z5800 u48 48) u112 112),Z1569,Z1569⟩,⟨Z2325,Z6800,Z2325,Z2325⟩,⟨Z3072,Z7709,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3170 64),Z7759,(R u1 Z8 1)⟩,⟨Z895,Z4951,Z895,Z895⟩,⟨(R u32 Z1614 32),(R (R Z5838 u48 48) u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2380,Z6898,Z2380,Z2380⟩⟩,⟨⟨(R Z307 u23 23),Z3424,(R Z307 u23 23),(R Z307 u23 23)⟩,⟨Z1116,(R (R Z5174 u48 48) u112 112),Z1116,Z1116⟩,⟨(R u100 (R u68 Z1864 68) 100),Z6102,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨Z2635,Z7126,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z560 4),Z3651,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1325,(R (R Z5491 u48 48) u112 112),Z1325,Z1325⟩,⟨Z2028,Z6326,Z2028,Z2028⟩,⟨(R u117 Z2781 117),Z7298,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z713,Z3823,Z713,Z713⟩,⟨Z1473,Z5717,Z1473,Z1473⟩,⟨Z2215,Z6550,Z2215,Z2215⟩,⟨(R u121 Z2942 121),Z7535,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3258 u128 128),Z7812,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z943 u23 23),Z5021,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u65 Z1689 65),Z5855,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2417,Z6923,Z2417,Z2417⟩⟩,⟨⟨Z387,Z3481,Z387,Z387⟩,⟨(R u87 Z1165 87),Z5362,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1919,Z6158,Z1919,Z1919⟩,⟨(R Z2692 u36 36),Z7189,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u78 Z627 78),Z3712,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1363,Z5536,Z1363,Z1363⟩,⟨(R u57 Z2095 57),Z6386,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2820 53),Z7367,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z733,Z3873,Z733,Z733⟩,⟨(R u32 Z1504 32),Z5749,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2238,Z6606,Z2238,Z2238⟩,⟨(R u57 Z3001 57),Z7634,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3319,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1023,Z5053,Z1023,Z1023⟩,⟨(R u100 Z1740 100),Z5974,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2448 u112 112),Z6976,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨Z456,Z3566,Z456,Z456⟩,⟨(R u87 Z1212 87),Z5389,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1965,Z6206,Z1965,Z1965⟩,⟨(R u53 Z2728 53),Z7233,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3738,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1384,Z5586,Z1384,Z1384⟩,⟨Z2149,Z6453,Z2149,Z2149⟩,⟨(R u64 Z2879 64),Z7435,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z749,(R (R Z4287 u48 48) u112 112),Z749,Z749⟩,⟨(R u78 Z1545 78),(R (R Z5773 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6678,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u121 Z3038 121),Z7691,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨Z244,Z3375,Z244,Z244⟩,⟨Z1084,(R (R Z5131 u48 48) u112 112),Z1084,Z1084⟩,⟨(R u100 Z1796 100),Z6034,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2572,Z7034,Z2572,Z2572⟩⟩,⟨⟨Z517,Z3613,Z517,Z517⟩,⟨Z1282,(R (R Z5447 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2001,Z6266,Z2001,Z2001⟩,⟨(R u117 Z2748 117),Z7261,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z697 78),Z3784,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1406 32),(R (R Z5690 u48 48) u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2186 u122 122),Z6514,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2917 57),Z7464,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4657 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1592,Z5806,Z1592,Z1592⟩,⟨Z2336,Z6824,Z2336,Z2336⟩,⟨Z3088,Z7727,Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3183,Z7764,(R u1 Z14 1)⟩,⟨(R (R Z911 u66 66) u84 84),(R (R Z4972 u48 48) u112 112),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u32 Z1618 32),(R (R Z5842 u48 48) u112 112),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u78 Z2384 78),Z6906,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u87 Z327 87),Z3430,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1123,Z5189,Z1123,Z1123⟩,⟨(R u53 Z1885 53),Z6118,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2661,Z7143,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z566 4),Z3677,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1337 u122 122),Z5498,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2034,Z6338,Z2034,Z2034⟩,⟨(R u117 Z2785 117),Z7304,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z717,Z3833,Z717,Z717⟩,⟨Z1479,(R (R Z5725 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2222,Z6558,Z2222,Z2222⟩,⟨(R u57 Z2947 57),Z7562,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3263,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z961 87),(R (R Z5029 u48 48) u112 112),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u65 Z1700 65),Z5862,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2421,Z6929,Z2421,Z2421⟩⟩,⟨⟨(R u65 Z415 65),Z3493,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u87 Z1175 87),Z5368,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1937,Z6174,Z1937,Z1937⟩,⟨(R u100 Z2698 100),Z7193,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u78 Z632 78),Z3721,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1368,(R (R Z5552 u48 48) u112 112),Z1368,Z1368⟩,⟨(R u121 Z2115 121),Z6406,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7407,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z737,Z3877,Z737,Z737⟩,⟨(R u32 Z1511 32),(R (R Z5754 u48 48) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2242,Z6622,Z2242,Z2242⟩,⟨(R u57 Z3011 57),Z7644,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3331,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5078,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u100 Z1749 100),Z5986,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2452 u112 112),Z6990,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R Z465 u14 14),Z3574,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u57 Z1242 57),(R (R Z5399 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1972,Z6218,Z1972,Z1972⟩,⟨(R u53 Z2735 53),Z7239,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z685 78),Z3746,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1389,Z5663,Z1389,Z1389⟩,⟨Z2157,Z6466,Z2157,Z2157⟩,⟨Z2897,Z7441,Z2897,Z2897⟩⟩,⟨⟨Z753,(R (R Z4487 u48 48) u112 112),Z753,Z753⟩,⟨(R u32 Z1554 32),Z5788,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2308,Z6702,Z2308,Z2308⟩,⟨Z3052,Z7695,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R Z254 u14 14),Z3382,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1093,Z5142,Z1093,Z1093⟩,⟨Z1803,Z6050,Z1803,Z1803⟩,⟨Z2581,Z7050,Z2581,Z2581⟩⟩,⟨⟨Z535,Z3629,Z535,Z535⟩,⟨Z1296,Z5465,Z1296,Z1296⟩,⟨Z2008,Z6282,Z2008,Z2008⟩,⟨Z2753,Z7272,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z701 78),Z3793,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5694,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2190,Z6519,Z2190,Z2190⟩,⟨(R u57 Z2922 57),Z7476,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4665 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u87 Z1596 87),Z5813,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2345,Z6842,Z2345,Z2345⟩,⟨(R (R Z3101 u122 122) u128 128),Z7736,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3207 u122 122) u128 128),Z7779,(R u1 Z18 1)⟩,⟨(R (R Z916 u66 66) u84 84),Z5000,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R (R Z5846 u48 48) u112 112),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u78 Z2394 78),Z6911,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u4 Z340 4),Z3465,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1127,(R (R Z5320 u48 48) u112 112),Z1127,Z1127⟩,⟨(R u117 Z1903 117),Z6129,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2667,Z7176,Z2667,Z2667⟩⟩,⟨⟨Z615,Z3688,Z615,Z615⟩,⟨Z1341,Z5507,Z1341,Z1341⟩,⟨(R (R Z2056 u36 36) u48 48),Z6358,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u117 Z2789 117),Z7341,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z721,Z3840,Z721,Z721⟩,⟨Z1495,(R (R Z5734 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2228,Z6574,Z2228,Z2228⟩,⟨(R u57 Z2951 57),Z7584,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u64 Z3269 64),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z978 4),(R (R Z5038 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1718,Z5871,Z1718,Z1718⟩,⟨Z2440,Z6937,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z424 65),Z3501,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u87 Z1179 87),Z5374,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1945,Z6189,Z1945,Z1945⟩,⟨(R u100 Z2709 100),Z7198,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z637,Z3726,Z637,Z637⟩,⟨Z1373,(R (R Z5568 u48 48) u112 112),Z1373,Z1373⟩,⟨(R u121 Z2123 121),Z6418,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2846 117),Z7424,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z741,Z3881,Z741,Z741⟩,⟨Z1531,(R (R Z5761 u48 48) u112 112),Z1531,Z1531⟩,⟨(R (R Z2264 u36 36) u48 48),Z6642,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨(R u57 Z3015 57),Z7648,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3351,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5087,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1763 u66 66),Z5998,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6997,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z476,Z3581,Z476,Z476⟩,⟨(R u121 Z1268 121),Z5403,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1976,Z6238,Z1976,Z1976⟩,⟨(R u117 Z2739 117),Z7248,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3756,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1394,(R (R Z5673 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2166,Z6482,Z2166,Z2166⟩,⟨(R Z2906 u128 128),Z7446,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z758,Z4549,Z758,Z758⟩,⟨(R u32 Z1560 32),(R (R Z5796 u48 48) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2320,Z6781,Z2320,Z2320⟩,⟨Z3068,Z7701,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z3388,(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨Z1101,Z5148,Z1101,Z1101⟩,⟨(R u100 (R u68 Z1851 68) 100),Z6062,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R Z2607 u122 122),Z7077,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z3637,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1305,Z5476,Z1305,Z1305⟩,⟨Z2014,Z6302,Z2014,Z2014⟩,⟨(R u53 Z2757 53),Z7281,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z705,Z3799,Z705,Z705⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5699,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2196,Z6534,Z2196,Z2196⟩,⟨(R u57 Z2929 57),Z7483,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z873,Z4689,Z873,Z873⟩,⟨(R Z1602 u96 96),(R (R Z5818 u48 48) u112 112),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2353,Z6853,Z2353,Z2353⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7744,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 (R u117 Z3148 117) 121),Z7755,(R u1 Z5 1)⟩,⟨Z885,(R (R Z4914 u48 48) u112 112),Z885,Z885⟩,⟨(R u32 Z1611 32),Z5823,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6884,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩⟩,⟨⟨Z303,Z3417,Z303,Z303⟩,⟨Z1113,(R (R Z5165 u48 48) u112 112),Z1113,Z1113⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6082,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨Z2622,Z7112,Z2622,Z2622⟩⟩,⟨⟨(R u4 Z554 4),Z3645,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1315,(R (R Z5488 u48 48) u112 112),Z1315,Z1315⟩,⟨Z2025,Z6314,Z2025,Z2025⟩,⟨(R u53 Z2762 53),Z7295,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z710,Z3806,Z710,Z710⟩,⟨Z1470,(R (R Z5710 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2210,Z6545,Z2210,Z2210⟩,⟨(R u121 Z2939 121),Z7523,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3237,Z7794,(R u65 Z32 65)⟩,⟨(R Z940 u23 23),Z5011,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u32 Z1627 32),(R (R Z5851 u48 48) u112 112),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2414,Z6917,Z2414,Z2414⟩⟩,⟨⟨(R u4 Z351 4),Z3472,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u87 Z1161 87),(R (R Z5333 u48 48) u112 112),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u117 Z1913 117),Z6146,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2689 u36 36),Z7182,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R Z622 u14 14),Z3696,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1358,Z5531,Z1358,Z1358⟩,⟨Z2083,Z6374,Z2083,Z2083⟩,⟨(R u53 Z2809 53),Z7356,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z728,Z3861,Z728,Z728⟩,⟨Z1500,Z5741,Z1500,Z1500⟩,⟨Z2235,Z6592,Z2235,Z2235⟩,⟨(R u57 Z2956 57),Z7601,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u64 (R u32 Z3279 32) 64),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z987 4),Z5044,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1736 u36 36),Z5962,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2445,Z6943,Z2445,Z2445⟩⟩,⟨⟨Z436,Z3531,Z436,Z436⟩,⟨(R u32 Z1196 32),Z5381,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1957,Z6198,Z1957,Z1957⟩,⟨(R u53 Z2725 53),Z7223,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z651,Z3733,Z651,Z651⟩,⟨Z1378,Z5575,Z1378,Z1378⟩,⟨Z2136,Z6438,Z2136,Z2136⟩,⟨(R u64 Z2876 64),Z7430,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z746,Z3886,Z746,Z746⟩,⟨(R u78 Z1536 78),(R (R Z5770 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2271,Z6666,Z2271,Z2271⟩,⟨(R u121 Z3029 121),Z7683,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨Z225,Z3359,Z225,Z225⟩,⟨Z1076,(R (R Z5108 u48 48) u112 112),Z1076,Z1076⟩,⟨(R Z1789 u36 36),Z6018,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7025,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z512,Z3594,Z512,Z512⟩,⟨(R u121 Z1277 121),Z5422,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1986,Z6254,Z1986,Z1986⟩,⟨(R u117 Z2744 117),Z7254,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z694 78),Z3780,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1400 32),(R (R Z5687 u48 48) u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2180,Z6502,Z2180,Z2180⟩,⟨(R Z2911 u128 128),Z7455,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4619,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1572,(R (R Z5801 u48 48) u112 112),Z1572,Z1572⟩,⟨Z2328,Z6819,Z2328,Z2328⟩,⟨Z3076,Z7710,Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3171 64),Z7760,(R u1 Z11 1)⟩,⟨Z897,Z4954,Z897,Z897⟩,⟨(R u64 (R u32 Z1615 32) 64),(R (R Z5839 u48 48) u112 112),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u78 Z2381 78),Z6901,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u87 Z321 87),Z3425,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1117,(R (R Z5175 u48 48) u112 112),Z1117,Z1117⟩,⟨Z1871,Z6106,Z1871,Z1871⟩,⟨Z2636,Z7128,Z2636,Z2636⟩⟩,⟨⟨(R u4 Z561 4),Z3671,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1326,(R (R Z5492 u48 48) u112 112),Z1326,Z1326⟩,⟨Z2029,Z6329,Z2029,Z2029⟩,⟨(R u117 Z2782 117),Z7299,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z714,Z3827,Z714,Z714⟩,⟨Z1474,(R (R Z5718 u48 48) u112 112),Z1474,Z1474⟩,⟨Z2216,Z6553,Z2216,Z2216⟩,⟨(R u121 Z2943 121),Z7536,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3259 u128 128),Z7837,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z954 87),(R (R Z5022 u48 48) u112 112),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u65 Z1692 65),Z5856,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2418,Z6924,Z2418,Z2418⟩⟩,⟨⟨(R u1 Z389 1),Z3488,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u87 Z1169 87),Z5365,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1924,Z6162,Z1924,Z1924⟩,⟨Z2693,Z7190,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z628 78),Z3713,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1364,Z5540,Z1364,Z1364⟩,⟨(R u57 Z2100 57),Z6390,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2833 117),Z7384,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z734,Z3874,Z734,Z734⟩,⟨Z1505,Z5750,Z1505,Z1505⟩,⟨Z2239,Z6610,Z2239,Z2239⟩,⟨(R u57 Z3002 57),Z7638,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3321,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1030 53),Z5074,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1743,Z5978,Z1743,Z1743⟩,⟨(R Z2449 u112 112),Z6982,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R Z461 u14 14),Z3568,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R Z5390 u48 48) u112 112),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨Z1968,Z6210,Z1968,Z1968⟩,⟨(R u53 Z2729 53),Z7234,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z682 78),Z3739,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1385,(R (R Z5656 u48 48) u112 112),Z1385,Z1385⟩,⟨Z2151,Z6454,Z2151,Z2151⟩,⟨Z2882,Z7438,Z2882,Z2882⟩⟩,⟨⟨Z750,Z4367,Z750,Z750⟩,⟨(R u78 Z1546 78),Z5777,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2295,Z6682,Z2295,Z2295⟩,⟨(R u121 Z3039 121),Z7692,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3376,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1087,Z5134,Z1087,Z1087⟩,⟨(R u100 Z1797 100),Z6038,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2573,Z7038,Z2573,Z2573⟩⟩,⟨⟨Z518,Z3619,Z518,Z518⟩,⟨Z1288,Z5453,Z1288,Z1288⟩,⟨Z2003,Z6270,Z2003,Z2003⟩,⟨(R u117 Z2749 117),Z7262,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z698 78),Z3786,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1407 32),(R (R Z5691 u48 48) u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2187 u122 122),Z6515,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2918 57),Z7465,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4659 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u87 Z1593 87),Z5808,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2339,Z6834,Z2339,Z2339⟩,⟨Z3098,Z7728,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3204,Z7766,(R u1 Z15 1)⟩,⟨(R (R Z913 u66 66) u84 84),Z4975,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R (R Z5843 u48 48) u112 112),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2391,Z6907,Z2391,Z2391⟩⟩,⟨⟨(R (R Z329 u67 67) u72 72),Z3441,(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨Z1124,Z5191,Z1124,Z1124⟩,⟨(R u53 Z1888 53),Z6122,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2663,Z7148,Z2663,Z2663⟩⟩,⟨⟨Z599,Z3682,Z599,Z599⟩,⟨(R Z1338 u122 122),Z5501,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6342,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u117 Z2786 117),Z7337,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z718,Z3835,Z718,Z718⟩,⟨Z1481,Z5730,Z1481,Z1481⟩,⟨Z2224,Z6561,Z2224,Z2224⟩,⟨(R u57 Z2948 57),Z7567,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u64 Z3265 64),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z967 u67 67) u84 84),Z5035,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u65 Z1703 65),Z5865,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2426 u48 48),Z6934,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u65 Z418 65),Z3495,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u87 Z1176 87),Z5370,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1939,Z6178,Z1939,Z1939⟩,⟨(R u100 Z2700 100),Z7194,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u78 Z633 78),Z3722,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1369,(R (R Z5559 u48 48) u112 112),Z1369,Z1369⟩,⟨(R u121 Z2117 121),Z6409,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2843 117),Z7412,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z738,Z3878,Z738,Z738⟩,⟨(R u32 Z1513 32),Z5755,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2245,Z6630,Z2245,Z2245⟩,⟨(R u57 Z3012 57),Z7645,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3337,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1056 117),Z5080,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 Z1750 100),Z5989,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2453,Z6992,Z2453,Z2453⟩⟩,⟨⟨(R Z466 u14 14),Z3575,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u57 Z1244 57),(R (R Z5400 u48 48) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1973,Z6222,Z1973,Z1973⟩,⟨(R u53 Z2736 53),Z7243,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3749,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1390,(R (R Z5665 u48 48) u112 112),Z1390,Z1390⟩,⟨Z2161,Z6470,Z2161,Z2161⟩,⟨Z2898,Z7442,Z2898,Z2898⟩⟩,⟨⟨Z754,Z4493,Z754,Z754⟩,⟨(R u32 Z1556 32),(R (R Z5789 u48 48) u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2316,Z6736,Z2316,Z2316⟩,⟨(R u64 Z3057 64),Z7697,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3384,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1097,Z5143,Z1097,Z1097⟩,⟨Z1808,Z6054,Z1808,Z1808⟩,⟨Z2582,Z7051,Z2582,Z2582⟩⟩,⟨⟨Z538,Z3632,Z538,Z538⟩,⟨Z1299,(R (R Z5466 u48 48) u112 112),Z1299,Z1299⟩,⟨Z2010,Z6286,Z2010,Z2010⟩,⟨(R u53 Z2754 53),Z7278,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z702 78),Z3794,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5695,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2191,Z6526,Z2191,Z2191⟩,⟨(R u57 Z2926 57),Z7477,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z859,(R (R Z4667 u48 48) u112 112),Z859,Z859⟩,⟨(R u87 Z1597 87),Z5815,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2346,Z6844,Z2346,Z2346⟩,⟨(R Z3102 u122 122),Z7737,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3208 u128 128),Z7783,(R u65 Z28 65)⟩,⟨Z917,Z5001,Z917,Z917⟩,⟨(R u32 Z1623 32),(R (R Z5847 u48 48) u112 112),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2395 u112 112),Z6912,(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3467,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1128,Z5325,Z1128,Z1128⟩,⟨(R u117 Z1905 117),Z6130,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2668,Z7177,Z2668,Z2668⟩⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,⟨Z1346,Z5508,Z1346,Z1346⟩,⟨Z2059,Z6361,Z2059,Z2059⟩,⟨Z2805,Z7343,Z2805,Z2805⟩⟩,⟨⟨Z722,Z3841,Z722,Z722⟩,⟨Z1496,(R (R Z5735 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2230,Z6578,Z2230,Z2230⟩,⟨(R u57 Z2952 57),Z7586,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u64 (R u32 Z3271 32) 64),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z980 4),(R (R Z5039 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1720,Z5872,Z1720,Z1720⟩,⟨Z2441,Z6938,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z427 65),Z3505,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1180 87),(R (R Z5375 u48 48) u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1949,Z6190,Z1949,Z1949⟩,⟨(R Z2714 u84 84),Z7199,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z638,Z3727,Z638,Z638⟩,⟨Z1374,(R (R Z5569 u48 48) u112 112),Z1374,Z1374⟩,⟨(R u121 Z2125 121),Z6422,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7425,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z742,Z3882,Z742,Z742⟩,⟨(R u78 Z1532 78),Z5762,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2266 u36 36),Z6646,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3024,Z7649,Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3352,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5088,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1765,Z6002,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6998,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z485 78),Z3585,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1270 121),Z5407,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1977,Z6242,Z1977,Z1977⟩,⟨(R u117 Z2740 117),Z7249,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3763,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1395 32),Z5679,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2167,Z6486,Z2167,Z2167⟩,⟨(R Z2907 u128 128),Z7448,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u32 Z764 32),Z4551,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u32 Z1563 32),(R (R Z5797 u48 48) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2321,Z6785,Z2321,Z2321⟩,⟨(R u64 Z3069 64),Z7702,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨Z281,Z3390,Z281,Z281⟩,⟨Z1102,(R (R Z5150 u48 48) u112 112),Z1102,Z1102⟩,⟨(R u100 (R u68 Z1853 68) 100),Z6066,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R Z2608 u122 122),Z7079,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z3639,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1309,Z5479,Z1309,Z1309⟩,⟨Z2018,Z6305,Z2018,Z2018⟩,⟨(R u53 Z2758 53),Z7284,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z706,Z3800,Z706,Z706⟩,⟨Z1447,Z5701,Z1447,Z1447⟩,⟨Z2198,Z6537,Z2198,Z2198⟩,⟨(R u121 Z2935 121),Z7484,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z875,Z4691,Z875,Z875⟩,⟨(R u32 Z1607 32),(R (R Z5819 u48 48) u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2354,Z6860,Z2354,Z2354⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7745,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 (R u117 Z3149 117) 121),Z7756,(R u1 Z6 1)⟩,⟨Z887,Z4920,Z887,Z887⟩,⟨(R u32 Z1612 32),Z5834,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6886,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩⟩,⟨⟨(R Z304 u23 23),Z3420,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1114,(R (R Z5172 u48 48) u112 112),Z1114,Z1114⟩,⟨(R u100 (R u68 Z1862 68) 100),Z6086,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨Z2623,Z7113,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z555 4),Z3647,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1317,(R (R Z5489 u48 48) u112 112),Z1317,Z1317⟩,⟨Z2026,Z6318,Z2026,Z2026⟩,⟨(R u53 Z2763 53),Z7296,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z711,Z3808,Z711,Z711⟩,⟨Z1471,Z5712,Z1471,Z1471⟩,⟨Z2212,Z6546,Z2212,Z2212⟩,⟨(R u121 Z2940 121),Z7525,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3256,Z7804,(R u65 Z33 65)⟩,⟨Z941,Z5013,Z941,Z941⟩,⟨(R u1 Z1663 1),(R (R Z5852 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2415,Z6920,Z2415,Z2415⟩⟩,⟨⟨(R u4 Z352 4),Z3475,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u87 Z1163 87),Z5339,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u117 Z1914 117),Z6150,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2690 u36 36),Z7184,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R Z623 u14 14),Z3707,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1359,Z5534,Z1359,Z1359⟩,⟨(R u57 Z2086 57),Z6378,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2817 53),Z7358,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z730,Z3866,Z730,Z730⟩,⟨(R u32 Z1501 32),Z5742,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2236,Z6594,Z2236,Z2236⟩,⟨Z2999,Z7602,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),(R u64 (R u32 Z3282 32) 64),(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨(R u4 Z989 4),Z5045,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1737,Z5966,Z1737,Z1737⟩,⟨Z2446,Z6944,Z2446,Z2446⟩⟩,⟨⟨Z440,Z3563,Z440,Z440⟩,⟨(R u32 Z1197 32),(R (R Z5383 u48 48) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1962,Z6202,Z1962,Z1962⟩,⟨(R u53 Z2726 53),Z7228,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3735,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1379,Z5576,Z1379,Z1379⟩,⟨Z2140,Z6442,Z2140,Z2140⟩,⟨(R u64 Z2877 64),Z7432,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z747,(R (R Z4161 u48 48) u112 112),Z747,Z747⟩,⟨(R u78 Z1543 78),(R (R Z5771 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u100 Z2276 100),Z6673,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z3036 121),Z7688,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨Z228,Z3372,Z228,Z228⟩,⟨Z1079,Z5114,Z1079,Z1079⟩,⟨(R Z1790 u36 36),Z6022,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7028,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z514,Z3595,Z514,Z514⟩,⟨(R u121 Z1279 121),(R (R Z5424 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1995,Z6258,Z1995,Z1995⟩,⟨(R u117 Z2745 117),Z7255,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3782,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1401 32),(R (R Z5688 u48 48) u112 112),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2183 u122 122),Z6510,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2914 57),Z7457,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z833,(R (R Z4649 u48 48) u112 112),Z833,Z833⟩,⟨(R u87 Z1590 87),Z5802,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2330,Z6822,Z2330,Z2330⟩,⟨Z3086,Z7721,Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3172 64),Z7761,(R u1 Z12 1)⟩,⟨Z899,(R (R Z4959 u48 48) u112 112),Z899,Z899⟩,⟨(R u64 (R u32 Z1616 32) 64),(R (R Z5840 u48 48) u112 112),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2382,Z6902,Z2382,Z2382⟩⟩,⟨⟨Z322,Z3427,Z322,Z322⟩,⟨Z1118,(R (R Z5176 u48 48) u112 112),Z1118,Z1118⟩,⟨(R u53 Z1874 53),Z6110,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2639,Z7134,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z563 4),Z3674,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1328,(R (R Z5493 u48 48) u112 112),Z1328,Z1328⟩,⟨Z2030,Z6330,Z2030,Z2030⟩,⟨(R u117 Z2783 117),Z7301,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z715,Z3828,Z715,Z715⟩,⟨Z1476,Z5719,Z1476,Z1476⟩,⟨Z2219,Z6554,Z2219,Z2219⟩,⟨(R u121 Z2944 121),Z7555,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3260 u128 128),Z7838,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z956 87),Z5023,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u65 Z1694 65),Z5859,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2419,Z6926,Z2419,Z2419⟩⟩,⟨⟨(R u1 Z392 1),Z3489,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u87 Z1172 87),(R (R Z5366 u48 48) u112 112),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1933,Z6164,Z1933,Z1933⟩,⟨Z2694,Z7191,Z2694,Z2694⟩⟩,⟨⟨(R u78 Z629 78),Z3718,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1365,Z5541,Z1365,Z1365⟩,⟨(R u57 Z2102 57),Z6394,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2834 117),Z7386,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z735,Z3875,Z735,Z735⟩,⟨Z1507,Z5752,Z1507,Z1507⟩,⟨Z2240,Z6614,Z2240,Z2240⟩,⟨(R u57 Z3003 57),Z7641,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3323,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u53 Z1032 53),Z5076,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1744,Z5982,Z1744,Z1744⟩,⟨(R Z2450 u112 112),Z6983,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R Z462 u14 14),Z3570,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1235,(R (R Z5397 u48 48) u112 112),Z1235,Z1235⟩,⟨Z1969,Z6213,Z1969,Z1969⟩,⟨(R u53 Z2731 53),Z7236,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3741,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1386,Z5659,Z1386,Z1386⟩,⟨Z2153,Z6458,Z2153,Z2153⟩,⟨Z2892,Z7439,Z2892,Z2892⟩⟩,⟨⟨Z751,(R (R Z4393 u48 48) u112 112),Z751,Z751⟩,⟨(R Z1548 u96 96),Z5778,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2299,Z6690,Z2299,Z2299⟩,⟨(R u121 Z3040 121),Z7693,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3378,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1088,Z5137,Z1088,Z1088⟩,⟨(R u100 Z1799 100),Z6042,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2576,Z7041,Z2576,Z2576⟩⟩,⟨⟨Z531,Z3620,Z531,Z531⟩,⟨Z1291,(R (R Z5457 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2005,Z6274,Z2005,Z2005⟩,⟨(R u117 Z2751 117),Z7268,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3787,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1418,(R (R Z5692 u48 48) u112 112),Z1418,Z1418⟩,⟨(R Z2188 u122 122),Z6517,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2920 57),Z7470,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4661 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u87 Z1594 87),Z5809,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2342,Z6837,Z2342,Z2342⟩,⟨(R (R Z3099 u122 122) u128 128),Z7733,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3205 u122 122) u128 128),Z7772,(R u1 Z16 1)⟩,⟨(R (R Z914 u66 66) u84 84),Z4978,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u32 Z1620 32),(R (R Z5844 u48 48) u112 112),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u78 Z2392 78),Z6908,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R u4 Z335 4),Z3446,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1125,Z5192,Z1125,Z1125⟩,⟨(R u53 Z1891 53),Z6125,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2665,Z7161,Z2665,Z2665⟩⟩,⟨⟨Z612,Z3683,Z612,Z612⟩,⟨(R Z1339 u122 122),Z5502,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2053 u36 36),Z6350,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u117 Z2787 117),Z7338,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z719,Z3837,Z719,Z719⟩,⟨Z1485,Z5731,Z1485,Z1485⟩,⟨Z2225,Z6562,Z2225,Z2225⟩,⟨(R u57 Z2949 57),Z7576,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u64 Z3266 64),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5036 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1706,Z5867,Z1706,Z1706⟩,⟨Z2438,Z6935,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z421 65),Z3498,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u87 Z1177 87),Z5371,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1942,Z6182,Z1942,Z1942⟩,⟨Z2703,Z7196,Z2703,Z2703⟩⟩,⟨⟨(R u78 Z634 78),Z3724,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1370,(R (R Z5566 u48 48) u112 112),Z1370,Z1370⟩,⟨(R u121 Z2119 121),Z6410,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2844 117),Z7414,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z739,Z3879,Z739,Z739⟩,⟨(R u32 Z1515 32),Z5757,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2246,Z6634,Z2246,Z2246⟩,⟨(R u57 Z3013 57),Z7646,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3339,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1058 117),(R (R Z5081 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 Z1752 100),Z5990,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2507,Z6995,Z2507,Z2507⟩⟩,⟨⟨(R u78 Z472 78),Z3577,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1248 57),(R (R Z5401 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1974,Z6226,Z1974,Z1974⟩,⟨(R u117 Z2737 117),Z7244,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z687 78),Z3750,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1391,Z5670,Z1391,Z1391⟩,⟨Z2163,Z6474,Z2163,Z2163⟩,⟨Z2901,Z7444,Z2901,Z2901⟩⟩,⟨⟨Z755,Z4509,Z755,Z755⟩,⟨(R u32 Z1557 32),Z5792,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2318,Z6742,Z2318,Z2318⟩,⟨Z3060,Z7698,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3385,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1098,Z5146,Z1098,Z1098⟩,⟨(R Z1817 u67 67),Z6058,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2585,Z7056,Z2585,Z2585⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z3633,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1300,Z5472,Z1300,Z1300⟩,⟨Z2012,Z6294,Z2012,Z2012⟩,⟨(R u53 Z2755 53),Z7279,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z703 78),Z3795,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5697,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2194,Z6528,Z2194,Z2194⟩,⟨(R u57 Z2927 57),Z7479,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z864,(R (R Z4669 u48 48) u112 112),Z864,Z864⟩,⟨Z1598,Z5816,Z1598,Z1598⟩,⟨Z2347,Z6846,Z2347,Z2347⟩,⟨(R (R Z3104 u122 122) u128 128),Z7738,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3209 u122 122),Z7784,(R u65 Z29 65)⟩,⟨Z919,Z5003,Z919,Z919⟩,⟨(R u64 (R u32 Z1624 32) 64),(R (R Z5848 u48 48) u112 112),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2401,Z6913,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z345 4),Z3469,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u87 Z1157 87),Z5326,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u117 Z1907 117),Z6134,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2670,Z7178,Z2670,Z2670⟩⟩,⟨⟨Z619,Z3690,Z619,Z619⟩,⟨Z1347,(R (R Z5525 u48 48) u112 112),Z1347,Z1347⟩,⟨(R u100 Z2062 100),Z6362,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2806,Z7344,Z2806,Z2806⟩⟩,⟨⟨Z723,Z3854,Z723,Z723⟩,⟨Z1497,(R (R Z5736 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2232,Z6581,Z2232,Z2232⟩,⟨(R u57 Z2953 57),Z7588,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R u64 (R u32 Z3273 32) 64),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u4 Z982 4),(R (R Z5040 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1729,Z5914,Z1729,Z1729⟩,⟨Z2442,Z6940,Z2442,Z2442⟩⟩,⟨⟨(R u65 Z428 65),Z3506,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1181 87),Z5376,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1951,Z6193,Z1951,Z1951⟩,⟨(R u53 Z2722 53),Z7200,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z639,Z3729,Z639,Z639⟩,⟨Z1375,(R (R Z5570 u48 48) u112 112),Z1375,Z1375⟩,⟨(R u121 Z2126 121),Z6426,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7427,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z743,Z3883,Z743,Z743⟩,⟨Z1533,Z5766,Z1533,Z1533⟩,⟨(R (R Z2267 u36 36) u48 48),Z6654,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨(R u121 Z3026 121),Z7650,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3353,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5095 u48 48) u112 112),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1782,Z6006,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7006,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z3589,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨(R u121 Z1271 121),Z5414,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1982,Z6246,Z1982,Z1982⟩,⟨(R u117 Z2741 117),Z7251,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z691 78),Z3775,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1396,(R (R Z5680 u48 48) u112 112),Z1396,Z1396⟩,⟨Z2171,Z6493,Z2171,Z2171⟩,⟨Z2908,Z7449,Z2908,Z2908⟩⟩,⟨⟨(R u32 Z766 32),(R (R Z4561 u48 48) u112 112),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1565,(R (R Z5798 u48 48) u112 112),Z1565,Z1565⟩,⟨Z2322,Z6790,Z2322,Z2322⟩,⟨(R u64 Z3070 64),Z7703,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨Z290,Z3412,Z290,Z290⟩,⟨Z1103,Z5156,Z1103,Z1103⟩,⟨(R u100 (R u68 Z1854 68) 100),Z6070,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R Z2610 u122 122),Z7108,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R Z545 u67 67),Z3641,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1310,Z5480,Z1310,Z1310⟩,⟨Z2021,Z6306,Z2021,Z2021⟩,⟨(R u53 Z2759 53),Z7287,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z707,Z3801,Z707,Z707⟩,⟨Z1450,Z5704,Z1450,Z1450⟩,⟨Z2199,Z6538,Z2199,Z2199⟩,⟨(R u121 Z2936 121),Z7486,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z877,Z4707,Z877,Z877⟩,⟨(R u32 Z1608 32),(R (R Z5820 u48 48) u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2356,Z6871,Z2356,Z2356⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7746,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3158,Z7757,(R u1 Z7 1)⟩,⟨Z888,(R (R Z4945 u48 48) u112 112),Z888,Z888⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5837,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2379,Z6889,Z2379,Z2379⟩⟩,⟨⟨(R Z306 u23 23),Z3422,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨Z1115,(R (R Z5173 u48 48) u112 112),Z1115,Z1115⟩,⟨(R u100 (R u68 Z1863 68) 100),Z6094,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨Z2634,Z7123,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z557 4),Z3649,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1322,(R (R Z5490 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2027,Z6322,Z2027,Z2027⟩,⟨(R u117 Z2780 117),Z7297,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z712,Z3809,Z712,Z712⟩,⟨Z1472,Z5715,Z1472,Z1472⟩,⟨Z2214,Z6549,Z2214,Z2214⟩,⟨(R u121 Z2941 121),Z7527,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3257,Z7805,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z942 u23 23),(R (R Z5014 u48 48) u112 112),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1680,Z5854,Z1680,Z1680⟩,⟨Z2416,Z6922,Z2416,Z2416⟩⟩,⟨⟨(R u4 Z353 4),Z3477,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u87 Z1164 87),(R (R Z5356 u48 48) u112 112),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u117 Z1917 117),Z6154,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2691 u36 36),Z7185,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u78 Z626 78),Z3710,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1362,(R (R Z5535 u48 48) u112 112),Z1362,Z1362⟩,⟨(R u57 Z2089 57),Z6382,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2818 53),Z7364,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z732,Z3868,Z732,Z732⟩,⟨(R u32 Z1502 32),Z5745,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2237,Z6602,Z2237,Z2237⟩,⟨(R u57 Z3000 57),Z7633,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨Z175,Z3317,Z175,Z175⟩,⟨(R u4 Z990 4),Z5046,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1738 u36 36),Z5970,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2447,Z6972,Z2447,Z2447⟩⟩,⟨⟨Z450,Z3564,Z450,Z450⟩,⟨(R u32 Z1202 32),Z5386,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1963,Z6203,Z1963,Z1963⟩,⟨(R u53 Z2727 53),Z7232,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3737,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1381,Z5583,Z1381,Z1381⟩,⟨Z2147,Z6450,Z2147,Z2147⟩,⟨Z2878,Z7434,Z2878,Z2878⟩⟩,⟨⟨Z748,(R (R Z4285 u48 48) u112 112),Z748,Z748⟩,⟨Z1544,(R (R Z5772 u48 48) u112 112),Z1544,Z1544⟩,⟨(R u100 Z2282 100),Z6674,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u121 Z3037 121),Z7689,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨Z238,Z3373,Z238,Z238⟩,⟨Z1082,Z5128,Z1082,Z1082⟩,⟨(R u100 Z1793 100),Z6030,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2560,Z7031,Z2560,Z2560⟩⟩,⟨⟨Z515,Z3596,Z515,Z515⟩,⟨(R u121 Z1280 121),Z5429,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1998,Z6262,Z1998,Z1998⟩,⟨(R u117 Z2747 117),Z7259,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z696 78),Z3783,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1405 32),(R (R Z5689 u48 48) u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2185 u122 122),Z6513,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2916 57),Z7458,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4653 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1591,Z5804,Z1591,Z1591⟩,⟨Z2334,Z6823,Z2334,Z2334⟩,⟨Z3087,Z7723,Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z3174 64),Z7763,(R u1 Z13 1)⟩,⟨Z908,Z4965,Z908,Z908⟩,⟨(R u32 Z1617 32),(R (R Z5841 u48 48) u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u78 Z2383 78),Z6905,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u87 Z323 87),Z3428,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1122,(R (R Z5177 u48 48) u112 112),Z1122,Z1122⟩,⟨(R u53 Z1879 53),Z6114,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2660,Z7142,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z564 4),Z3675,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1336 u122 122),Z5494,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2033,Z6334,Z2033,Z2033⟩,⟨(R u117 Z2784 117),Z7303,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z716,Z3830,Z716,Z716⟩,⟨Z1478,Z5724,Z1478,Z1478⟩,⟨Z2221,Z6557,Z2221,Z2221⟩,⟨(R (R u121 Z2945 121) u122 122),Z7561,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3261 u128 128),Z7849,(R u4 (R u1 Z39 1) 4)⟩,⟨Z958,Z5028,Z958,Z958⟩,⟨(R u65 Z1698 65),Z5861,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2420,Z6928,Z2420,Z2420⟩⟩,⟨⟨(R u1 Z398 1),Z3491,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 Z1174 87),Z5367,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1935,Z6170,Z1935,Z1935⟩,⟨Z2697,Z7192,Z2697,Z2697⟩⟩,⟨⟨(R u78 Z631 78),Z3719,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1367,(R (R Z5544 u48 48) u112 112),Z1367,Z1367⟩,⟨(R u121 Z2112 121),Z6402,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2835 117),Z7392,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z736,Z3876,Z736,Z736⟩,⟨Z1509,Z5753,Z1509,Z1509⟩,⟨Z2241,Z6618,Z2241,Z2241⟩,⟨(R u57 Z3010 57),Z7643,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3327,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1033 53),Z5077,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1746,Z5985,Z1746,Z1746⟩,⟨(R Z2451 u112 112),Z6987,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z464,Z3572,Z464,Z464⟩,⟨(R u57 Z1239 57),(R (R Z5398 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1971,Z6214,Z1971,Z1971⟩,⟨(R u53 Z2732 53),Z7238,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3745,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1387,Z5662,Z1387,Z1387⟩,⟨Z2154,Z6462,Z2154,Z2154⟩,⟨Z2895,Z7440,Z2895,Z2895⟩⟩,⟨⟨Z752,(R (R Z4485 u48 48) u112 112),Z752,Z752⟩,⟨Z1553,Z5787,Z1553,Z1553⟩,⟨Z2302,Z6694,Z2302,Z2302⟩,⟨(R u121 Z3041 121),Z7694,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R Z253 u14 14),Z3380,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1090,(R (R Z5141 u48 48) u112 112),Z1090,Z1090⟩,⟨Z1802,Z6046,Z1802,Z1802⟩,⟨Z2580,Z7048,Z2580,Z2580⟩⟩,⟨⟨Z532,Z3621,Z532,Z532⟩,⟨Z1294,Z5463,Z1294,Z1294⟩,⟨Z2007,Z6278,Z2007,Z2007⟩,⟨(R u117 Z2752 117),Z7269,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z700 78),Z3789,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1424,Z5693,Z1424,Z1424⟩,⟨Z2189,Z6518,Z2189,Z2189⟩,⟨(R u57 Z2921 57),Z7475,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4663 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1595,Z5811,Z1595,Z1595⟩,⟨Z2344,Z6839,Z2344,Z2344⟩,⟨(R (R Z3100 u122 122) u128 128),Z7735,(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3206 u122 122) u128 128),Z7773,(R u1 Z17 1)⟩,⟨(R Z915 u66 66),(R (R Z4995 u48 48) u112 112),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R (R Z5845 u48 48) u112 112),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u78 Z2393 78),Z6909,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u4 Z339 4),Z3462,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1126,Z5313,Z1126,Z1126⟩,⟨(R u117 Z1900 117),Z6126,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2666,Z7173,Z2666,Z2666⟩⟩,⟨⟨Z614,Z3684,Z614,Z614⟩,⟨(R Z1340 u122 122),Z5505,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2055 u36 36) u48 48),Z6354,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u117 Z2788 117),Z7339,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z720,Z3839,Z720,Z720⟩,⟨Z1487,(R (R Z5732 u48 48) u112 112),Z1487,Z1487⟩,⟨Z2226,Z6570,Z2226,Z2226⟩,⟨(R u57 Z2950 57),Z7578,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u64 (R u32 Z3268 32) 64),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5037 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1712,Z5868,Z1712,Z1712⟩,⟨Z2439,Z6936,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z422 65),Z3500,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u87 Z1178 87),Z5372,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1944,Z6186,Z1944,Z1944⟩,⟨(R u100 Z2706 100),Z7197,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u78 Z635 78),Z3725,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1372,(R (R Z5567 u48 48) u112 112),Z1372,Z1372⟩,⟨(R u121 Z2121 121),Z6414,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7423,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z740,Z3880,Z740,Z740⟩,⟨Z1518,Z5760,Z1518,Z1518⟩,⟨(R (R Z2263 u36 36) u48 48),Z6638,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u57 Z3014 57),Z7647,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3341,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1059 117),Z5084,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1755,Z5994,Z1755,Z1755⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6996,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z473 78),Z3579,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1265 121),(R (R Z5402 u48 48) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1975,Z6234,Z1975,Z1975⟩,⟨(R u117 Z2738 117),Z7246,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z688 78),Z3753,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1393,Z5671,Z1393,Z1393⟩,⟨Z2164,Z6478,Z2164,Z2164⟩,⟨Z2904,Z7445,Z2904,Z2904⟩⟩,⟨⟨Z757,Z4511,Z757,Z757⟩,⟨(R u32 Z1559 32),Z5795,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2319,Z6752,Z2319,Z2319⟩,⟨Z3061,Z7700,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3386,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1100,Z5147,Z1100,Z1100⟩,⟨(R u100 (R u68 Z1848 68) 100),Z6061,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨Z2599,Z7070,Z2599,Z2599⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z3635,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1302,(R (R Z5474 u48 48) u112 112),Z1302,Z1302⟩,⟨Z2013,Z6298,Z2013,Z2013⟩,⟨(R u53 Z2756 53),Z7280,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z704 78),Z3797,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5698,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2195,Z6533,Z2195,Z2195⟩,⟨(R u57 Z2928 57),Z7480,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z869,(R (R Z4671 u48 48) u112 112),Z869,Z869⟩,⟨(R u87 Z1599 87),(R (R Z5817 u48 48) u112 112),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2348,Z6852,Z2348,Z2348⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7742,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3211,Z7788,(R u65 Z30 65)⟩,⟨Z926,Z5004,Z926,Z926⟩,⟨(R u64 (R u32 Z1625 32) 64),(R (R Z5849 u48 48) u112 112),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2412,Z6914,Z2412,Z2412⟩⟩,⟨⟨(R u4 Z346 4),Z3470,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u87 Z1158 87),Z5329,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u117 Z1909 117),Z6138,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2671,Z7179,Z2671,Z2671⟩⟩,⟨⟨(R Z620 u14 14),Z3691,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1348,Z5528,Z1348,Z1348⟩,⟨(R u100 Z2068 100),Z6366,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u53 Z2807 53),Z7351,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z724,Z3856,Z724,Z724⟩,⟨Z1498,(R (R Z5737 u48 48) u112 112),Z1498,Z1498⟩,⟨Z2233,Z6582,Z2233,Z2233⟩,⟨(R u57 Z2954 57),Z7593,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u64 Z3275 64),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z984 4),(R (R Z5041 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1734 u36 36),Z5954,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2443,Z6941,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z430 65),Z3527,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z5378,Z1182,Z1182⟩,⟨Z1952,Z6194,Z1952,Z1952⟩,⟨(R u53 Z2723 53),Z7211,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z640,Z3730,Z640,Z640⟩,⟨Z1376,(R (R Z5571 u48 48) u112 112),Z1376,Z1376⟩,⟨(R u121 Z2128 121),Z6430,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2859,Z7428,Z2859,Z2859⟩⟩,⟨⟨Z744,Z3884,Z744,Z744⟩,⟨(R u78 Z1534 78),(R (R Z5768 u48 48) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2268 u36 36) u48 48),Z6658,(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨(R u121 Z3027 121),Z7657,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3355,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1067 117),Z5101,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1787 u36 36),Z6010,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7013,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z493,Z3591,Z493,Z493⟩,⟨(R u121 Z1274 121),Z5416,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1984,Z6249,Z1984,Z1984⟩,⟨(R u117 Z2742 117),Z7252,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3776,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1398,Z5685,Z1398,Z1398⟩,⟨Z2175,Z6494,Z2175,Z2175⟩,⟨(R Z2909 u128 128),Z7450,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z4563 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1566,(R (R Z5799 u48 48) u112 112),Z1566,Z1566⟩,⟨Z2323,Z6796,Z2323,Z2323⟩,⟨(R u64 Z3071 64),Z7708,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨Z296,Z3413,Z296,Z296⟩,⟨Z1104,(R (R Z5158 u48 48) u112 112),Z1104,Z1104⟩,⟨(R u100 (R u68 Z1857 68) 100),Z6074,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R Z2611 u122 122),Z7110,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u4 Z548 4),Z3642,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1311,(R (R Z5481 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2023,Z6309,Z2023,Z2023⟩,⟨(R u53 Z2760 53),Z7288,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z708,Z3803,Z708,Z708⟩,⟨Z1452,Z5706,Z1452,Z1452⟩,⟨Z2206,Z6541,Z2206,Z2206⟩,⟨(R u121 Z2937 121),Z7513,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z879,Z4731,Z879,Z879⟩,⟨(R u32 Z1609 32),(R (R Z5821 u48 48) u112 112),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2365,Z6872,Z2365,Z2365⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7750,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38328 ok38328)
