import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s15819 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8412697181293080428596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148170899) (lf 7969714100451206758426) (lf 12148170899) (lf 12148170899)) (lf 827491) (lf 131953073381422)) (node (node (lf 927820697673220230) (lf 1080990366889197626) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 106115691323553) (lf 972874282441343024) (lf 106115691323553) (lf 106115691323553)) (lf 1941677) (lf 1035944471588290644)) (node (node (lf 87971266199692) (lf 1144034166481567830) (lf 87971266199692) (lf 87971266199692)) (lf 122609573945547) (lf 1999068) (lf 131955220398110)) (node (node (lf 3959775243) (lf 6789095454835348815892) (lf 3959775243) (lf 3959775243)) (lf 5973401685) (lf 3424597) (lf 981880382318624814))) (node (node (node (lf 172037) (lf 17047224374) (lf 172037) (lf 172037)) (node (lf 93091568025196665124454420) (lf 7969741125347505913888) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 65427989127207) (lf 116557158711350)) (node (node (lf 1812111379) (lf 139652205379668) (lf 1812111379) (lf 1812111379)) (node (lf 1630279) (lf 8191345261806441168952) (lf 1630279) (lf 1630279)) (lf 132506789224625) (lf 131956831477862)) (node (node (lf 34636696838159) (lf 7969687071156861091852) (lf 34636696838159) (lf 34636696838159)) (lf 5436465225) (lf 3293449) (lf 1080959579623637036)) (node (node (lf 90673421238057828838834188) (lf 7010591491709087449108) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 122610245066907) (lf 3375461) (lf 8043699246124900122670))) (node (node (node (lf 1646727) (lf 139652607197238) (lf 1646727) (lf 1646727)) (node (lf 1515577) (lf 8560262115688654241824) (lf 1515577) (lf 1515577)) (lf 1049465172316979368) (lf 1026922978548154426)) (node (node (lf 30238650327059) (lf 1144030867275546700) (lf 30238650327059) (lf 30238650327059)) (node (lf 14564335817) (lf 8191291226307494019142) (lf 14564335817) (lf 14564335817)) (lf 1859795) (lf 954862082686615582)) (node (node (lf 55528894341157) (lf 7969687072256372719630) (lf 55528894341157) (lf 55528894341157)) (lf 14698602707) (lf 3522861) (lf 8412553061706957799468)) (node (node (lf 97318524510375) (lf 7674539171474529533974) (lf 97318524510375) (lf 97318524510375)) (lf 14832804045) (lf 3482023) (lf 131953475371060))) (node (node (node (lf 13624254603) (lf 1080977172749467706) (lf 13624254603) (lf 13624254603)) (node (lf 33539064504365) (lf 7969849213937586257956) (lf 33539064504365) (lf 33539064504365)) (lf 1958091) (lf 954875280248963148)) (node (node (lf 12416458905) (lf 8412697195586731589710) (lf 12416458905) (lf 12416458905)) (lf 51132458688581) (lf 974903) (lf 131953878056990)) (node (node (lf 3825606697) (lf 7674737325460087685134) (lf 3825606697) (lf 3825606697)) (lf 9003002018649834291348) (lf 3440955) (lf 1144030865128063020)) (node (node (lf 106114751783081) (lf 7674674279463350894614) (lf 106114751783081) (lf 106114751783081)) (lf 140202699579599) (lf 102263507337246) (lf 131954281709620)))) (node (node (node (node (lf 1138823) (lf 139654084329524) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 6789149501329412243482) (lf 1482805) (lf 1482805)) (lf 1892579) (lf 105565196951604)) (node (node (lf 3288473613) (lf 954875284074168396) (lf 3288473613) (lf 3288473613)) (node (lf 106115624206496) (lf 972878680487854136) (lf 106115624206496) (lf 106115624206496)) (lf 16175194343) (lf 139652204912724)) (node (node (lf 18144022454295) (lf 1080989269525037146) (lf 18144022454295) (lf 18144022454295)) (lf 122609439695047) (lf 140203773386943) (lf 131955623100446)) (node (node (lf 11745452195) (lf 7674566191972782178324) (lf 11745452195) (lf 11745452195)) (lf 977398781112287384) (lf 3424599) (lf 7527109347266800336942))) (node (node (node (lf 1351813) (lf 131955086164022) (lf 1351813) (lf 1351813)) (node (lf 1098977826827436180) (lf 7969822190140798730272) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 108203214782563297027211302) (lf 125353251864630)) (node (node (lf 12013723795) (lf 131956026638426) (lf 12013723795) (lf 12013723795)) (node (lf 127008023109831) (lf 1044939574134423612) (lf 127008023109831) (lf 127008023109831)) (lf 1085498367650955440) (lf 105564659351582)) (node (node (lf 86441664369572614550765582) (lf 855760899175579660) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1080978823360118984) (lf 3424531) (lf 864790096044785708)) (node (node (lf 792728653582860428) (lf 8117396136133673811988) (lf 792728653582860428) (lf 792728653582860428)) (lf 990912328639266970) (lf 3506533) (lf 1080980470479093806))) (node (node (node (lf 1646725) (lf 17047617590) (lf 1646725) (lf 1646725)) (node (lf 101716906541208) (lf 7969786163542802956324) (lf 101716906541208) (lf 101716906541208)) (lf 909411) (lf 131953878687802)) (node (node (lf 963853893275631750) (lf 1080983771027292236) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5302231115) (lf 8117540284307098763344) (lf 5302231115) (lf 5302231115)) (lf 958565) (lf 139650056749086)) (node (node (lf 8412490009117514285188) (lf 7674566188674247294990) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14698569875) (lf 3522863) (lf 131954281644076)) (node (node (lf 105015105904783) (lf 7674566193072293806102) (lf 105015105904783) (lf 105015105904783)) (lf 6376087639) (lf 3473779) (lf 7822257255745224917044))) (node (node (node (lf 11476885643) (lf 8486457139288823463994) (lf 11476885643) (lf 11476885643)) (node (lf 34638576148511) (lf 7010591501604692099110) (lf 34638576148511) (lf 34638576148511)) (lf 1663147) (lf 139651667558405)) (node (node (lf 50031738740763) (lf 8043744303011894837332) (lf 50031738740763) (lf 50031738740763)) (lf 100344827939107644646129676) (lf 17114783975) (lf 116561118134302)) (node (node (lf 12416524455) (lf 8191327224318187470862) (lf 12416524455) (lf 12416524455)) (lf 103367511432038939215052822) (lf 3309885) (lf 8412697176895033917484)) (node (node (lf 132503030833297) (lf 972859988790181910) (lf 132503030833297) (lf 132503030833297)) (lf 139652943790286) (lf 116557292929054) (lf 8412634130898297126964)))) (node (node (node (node (lf 1204363) (lf 1026922976333217846) (lf 1204363) (lf 1204363)) (node (lf 33538661834773) (lf 7969849208440028119066) (lf 33538661834773) (lf 33538661834773)) (lf 107598678076773038304280644) (lf 131953476018228)) (node (node (lf 11879456911) (lf 131955087114316) (lf 11879456911) (lf 11879456911)) (node (lf 13356277955) (lf 7969876246530466807864) (lf 13356277955) (lf 13356277955)) (lf 17114718439) (lf 1026940570734198874)) (node (node (lf 18144022421519) (lf 1144040764490956900) (lf 18144022421519) (lf 18144022421519)) (lf 8781650092566125297862) (lf 140203706269886) (lf 1035953265466703902)) (node (node (lf 12550758539) (lf 7010501419716539875348) (lf 12550758539) (lf 12550758539)) (lf 119311240331416) (lf 3391835) (lf 8043618181331607306286))) (node (node (node (lf 1171591) (lf 981901273039798326) (lf 1171591) (lf 1171591)) (node (lf 31339772698647) (lf 7674701306558673305632) (lf 31339772698647) (lf 31339772698647)) (lf 1908841) (lf 16107233334)) (node (node (lf 46732801122323) (lf 17047617728) (lf 46732801122323) (lf 46732801122323)) (node (lf 1646665) (lf 7969876249829001691198) (lf 1646665) (lf 1646665)) (lf 111830139851395718072385586) (lf 1026915279751708702)) (node (node (lf 2617548835) (lf 8117540246923703418892) (lf 2617548835) (lf 2617548835)) (lf 1080978823225868432) (lf 3408159) (lf 918828887084285996)) (node (node (lf 1062946280693858444) (lf 972858889278554132) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6241869901) (lf 3457383) (lf 1144039661355434030))) (node (node (node (lf 1384601) (lf 7822338323837052616762) (lf 1384601) (lf 1384601)) (node (lf 94905178124558541550665770) (lf 7674674287159932289060) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 811083) (lf 16107700229)) (node (node (lf 3825410071) (lf 1144040762880344140) (lf 3825410071) (lf 3825410071)) (node (lf 13893214411) (lf 8560289163674697580624) (lf 13893214411) (lf 13893214411)) (lf 7852564533) (lf 125351036895262)) (node (node (lf 1368103) (lf 6789149494732342476814) (lf 1368103) (lf 1368103)) (lf 51133264076821) (lf 3473717) (lf 8412634126500250615852)) (node (node (lf 8781442908838841073806) (lf 738672806287671318) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 6376054815) (lf 3408249) (lf 1144016572013559860))) (node (node (node (lf 9887797105876965343236) (lf 1080981570796044346) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 140200686117051) (lf 972868784883204134) (lf 140200686117051) (lf 140200686117051)) (lf 7315693613) (lf 131955220848718)) (node (node (lf 981886983751221386) (lf 8486484175180238897236) (lf 981886983751221386) (lf 981886983751221386)) (lf 8707854107422429315212) (lf 860249) (lf 126456722931742)) (node (node (lf 15637749925) (lf 6124994653782087483412) (lf 15637749925) (lf 15637749925)) (lf 9076798002144061571270) (lf 3490125) (lf 1144039661221216300)) (node (node (lf 8855234388183685070992) (lf 8560145016600784257046) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 778273) (lf 94566925910060) (lf 8043708256622689763380)))) (node (node (node (node (lf 1597587) (lf 116561118134326) (lf 1597587) (lf 1597587)) (node (lf 31339638464533) (lf 8560289133987883630618) (lf 31339638464533) (lf 31339638464533)) (lf 9003074085041039229124) (lf 12885991478)) (node (node (lf 11879587985) (lf 963886881375436884) (lf 11879587985) (lf 11879587985)) (node (lf 55530505183301) (lf 8191246182614638837816) (lf 55530505183301) (lf 55530505183301)) (lf 132507192074449) (lf 139652607565914)) (node (node (lf 17044242358287) (lf 999900278990553144) (lf 17044242358287) (lf 17044242358287)) (lf 8781650092566125265038) (lf 3547567) (lf 6862972516317008347180)) (node (node (lf 26941055082509) (lf 6789149498030877360148) (lf 26941055082509) (lf 26941055082509)) (lf 104576584825608357357895706) (lf 3539291) (lf 954868685796442158))) (node (node (node (lf 79791760605869320014184452) (lf 981902372551442486) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 65425170161703) (lf 8117504229121800667168) (lf 65425170161703) (lf 65425170161703)) (lf 132506789404873) (lf 927843786745823290)) (node (node (lf 12147925139) (lf 7896161338824648720460) (lf 12147925139) (lf 12147925139)) (node (lf 14564270279) (lf 7969885260326791331908) (lf 14564270279) (lf 14564270279)) (lf 2007219) (lf 139649654046750)) (node (node (lf 12013838499) (lf 7969669057857863204878) (lf 12013838499) (lf 12013838499)) (lf 5704933395) (lf 3260709) (lf 139649519894572)) (node (node (lf 91277957943850287122169894) (lf 7969930269934786052116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14832853205) (lf 3391851) (lf 954862082686631988))) (node (node (node (lf 1812045835) (lf 1080976073237823546) (lf 1812045835) (lf 1812045835)) (node (lf 104466155454634) (lf 936838887815741476) (lf 104466155454634) (lf 104466155454634)) (lf 1958125) (lf 17047224453)) (node (node (lf 12416393367) (lf 1080980472626577486) (lf 12416393367) (lf 12416393367)) (lf 14698504331) (lf 2007221) (lf 954865381221548062)) (node (node (lf 1035920284480454790) (lf 7305739393590442262542) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 102762974726248130400632852) (lf 3424567) (lf 8412643133699505373228)) (node (node (lf 1450033) (lf 7969741119849947774998) (lf 1450033) (lf 1450033)) (lf 52232909873183) (lf 3219847) (lf 963875885453852724))) (node (node (node (lf 1171471) (lf 1144034164602519610) (lf 1171471) (lf 1171471)) (node (lf 139650863194298) (lf 8191210143922015158310) (lf 139650863194298) (lf 139650863194298)) (lf 16175177933) (lf 963886877550231636)) (node (node (lf 14832328853) (lf 1144040763417215060) (lf 14832328853) (lf 14832328853)) (lf 100949364644900102929465414) (lf 1007707) (lf 981896874993221662)) (node (node (lf 3154485291) (lf 7674521155976508391444) (lf 3154485291) (lf 3154485291)) (lf 9076798002144061472918) (lf 3457359) (lf 8043591159733843034158)) (node (node (lf 3959857203) (lf 8560262110191096102934) (lf 3959857203) (lf 3959857203)) (lf 729169) (lf 1026915279751708679) (lf 1080980470881746996))))) (node (node (node (node (node (lf 1138821) (lf 1144034164199866420) (lf 1138821) (lf 1138821)) (node (lf 12550824099) (lf 8191075029336124031002) (lf 12550824099) (lf 12550824099)) (lf 843875) (lf 98964972421172)) (node (node (lf 927837190414786694) (lf 1144040761672384570) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 106115288670369) (lf 855785088431390776) (lf 106115288670369) (lf 106115288670369)) (lf 7449927759) (lf 131955623501908)) (node (node (lf 120957017735316) (lf 1144039664039788630) (lf 120957017735316) (lf 120957017735316)) (lf 114912858300559) (lf 1933532) (lf 139651801792542)) (node (node (lf 11745468587) (lf 6051252713483388846100) (lf 11745468587) (lf 11745468587)) (lf 729175) (lf 3473749) (lf 1026916379263418414))) (node (node (node (lf 303109) (lf 954875276826345526) (lf 303109) (lf 303109)) (node (lf 828761849185206420) (lf 8560036935707285307424) (lf 828761849185206420) (lf 828761849185206420)) (lf 57731273252903) (lf 116557292929078)) (node (node (lf 82814444134824463330082835) (lf 131955758202966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 56630687948871) (lf 8560289150480558047288) (lf 56630687948871) (lf 56630687948871)) (lf 1085498367919587536) (lf 17047617669)) (node (node (lf 52228882882575) (lf 7969732107153134878732) (lf 52228882882575) (lf 52228882882575)) (lf 132505178595533) (lf 3244301) (lf 1144009974406823980)) (node (node (lf 97318390292621) (lf 7231952420594004721684) (lf 97318390292621) (lf 97318390292621)) (lf 122610245001371) (lf 3391845) (lf 7896161322331974303790))) (node (node (node (lf 1187973) (lf 131956696973366) (lf 1187973) (lf 1187973)) (node (lf 3825655861) (lf 8560289137286418513952) (lf 3825655861) (lf 3825655861)) (lf 1080992019110232232) (lf 1026922978682372154)) (node (node (lf 47832447049751) (lf 1080981572004003916) (lf 47832447049751) (lf 47832447049751)) (node (lf 15638077641) (lf 8560226107782356140102) (lf 15638077641) (lf 15638077641)) (lf 1728691) (lf 981883680853491742)) (node (node (lf 88253503491431971867082756) (lf 6125039686479826386958) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14430134467) (lf 3408175) (lf 954868685662224428)) (node (node (lf 105015240155303) (lf 7969687076654419230742) (lf 105015240155303) (lf 105015240155303)) (lf 1810645) (lf 3359091) (lf 139650056765492))) (node (node (node (lf 10403045515) (lf 7896161328929044070458) (lf 10403045515) (lf 10403045515)) (node (lf 173726931255340) (lf 7969876235535350530084) (lf 173726931255340) (lf 173726931255340)) (lf 1958059) (lf 981896878013235276)) (node (node (lf 14563942553) (lf 1080983771161509966) (lf 14563942553) (lf 14563942553)) (lf 44535388872717) (lf 7986798679) (lf 139650459451422)) (node (node (lf 7046832169) (lf 7969885230639977381902) (lf 7046832169) (lf 7046832169)) (lf 1761367) (lf 3473723) (lf 8043744281021662281772)) (node (node (lf 132504104607919) (lf 7969822184643240591382) (lf 132504104607919) (lf 132504104607919)) (lf 1144036915530088654) (lf 102263641554974) (lf 139650863104052)))) (node (node (node (node (lf 1204359) (lf 918836583665713206) (lf 1204359) (lf 1204359)) (node (lf 33538930286643) (lf 7969786158045244817434) (lf 33538930286643) (lf 33538930286643)) (lf 1859747) (lf 954862085975212084)) (node (node (lf 3288604689) (lf 963882483328925772) (lf 3288604689) (lf 3288604689)) (node (lf 869299194036617376) (lf 1044936275599523896) (lf 869299194036617376) (lf 869299194036617376)) (lf 17114734831) (lf 1026938371845161046)) (node (node (lf 18144022454287) (lf 1144039664308224090) (lf 18144022454287) (lf 18144022454287)) (lf 122609439694991) (lf 140204243271902) (lf 139652204494878)) (node (node (lf 12550791339) (lf 7969714097152671875092) (lf 12550791339) (lf 12550791339)) (lf 119311374647448) (lf 3473751) (lf 7600896323561772761134))) (node (node (node (lf 1613957) (lf 139651667558454) (lf 1613957) (lf 1613957)) (node (lf 1098979476296204436) (lf 8191183119025716002848) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 9076870068535266394310) (lf 125353386082358)) (node (node (lf 12013756563) (lf 139652608032858) (lf 12013756563) (lf 12013756563)) (node (lf 8486430125394151096454) (lf 1044942872669356092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1085497268139327664) (lf 918828887084204062)) (node (node (lf 2214846489) (lf 972854491232043020) (lf 2214846489) (lf 2214846489)) (lf 941365585509941392) (lf 3195157) (lf 7822230229749414133804)) (node (node (lf 1062946280693907620) (lf 8560117993903508357140) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 999919527894007962) (lf 3539301) (lf 1144030865262280750))) (node (node (node (lf 1253521) (lf 954868686601748538) (lf 1253521) (lf 1253521)) (node (lf 105565532782744) (lf 828752495416639524) (lf 105565532782744) (lf 105565532782744)) (lf 1007727) (lf 139650460065850)) (node (node (lf 117657945956486) (lf 1144034165810479180) (lf 117657945956486) (lf 117657945956486)) (node (lf 6107537483) (lf 8191327260602071187536) (lf 6107537483) (lf 6107537483)) (lf 958549) (lf 112155286749214)) (node (node (lf 8412526037914533249156) (lf 7969714093854136991758) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8043744303020015894674) (lf 3309873) (lf 139650863038508)) (node (node (lf 131403384938639) (lf 7969714098252183502870) (lf 131403384938639) (lf 131403384938639)) (lf 6376087631) (lf 3506547) (lf 8043618184630142189620))) (node (node (node (lf 13624369291) (lf 1080980471284400186) (lf 13624369291) (lf 13624369291)) (node (lf 34638576082975) (lf 7674674288259443916838) (lf 34638576082975) (lf 34638576082975)) (lf 1071986468854513834) (lf 139651668025420)) (node (node (lf 50031738707987) (lf 1080981572540874836) (lf 50031738707987) (lf 50031738707987)) (lf 121509793849485) (lf 17114783959) (lf 117660629778462)) (node (node (lf 15637749927) (lf 8560262105793049591822) (lf 15637749927) (lf 15637749927)) (lf 122610110881991) (lf 3547567) (lf 1144034163662995500)) (node (node (lf 132504104607913) (lf 1044917583901851670) (lf 132504104607913) (lf 132504104607913)) (lf 6376071249) (lf 119855827861534) (lf 1080976072835170356)))) (node (node (node (node (lf 1335435) (lf 131953878057014) (lf 1335435) (lf 1335435)) (node (lf 29140480991253) (lf 7969930273233320935450) (lf 29140480991253) (lf 29140480991253)) (lf 107598678076773038304280612) (lf 139650057412660)) (node (node (lf 14026940559) (lf 139651668508748) (lf 14026940559) (lf 14026940559)) (node (lf 13624729795) (lf 8117450199120411656248) (lf 13624729795) (lf 13624729795)) (lf 16040911055) (lf 1026940570868416602)) (node (node (lf 34636831121431) (lf 139654084722788) (lf 34636831121431) (lf 34636831121431)) (lf 8191291231262545068174) (lf 1148553160883421374) (lf 131956696973342)) (node (node (lf 6862972516324592599178) (lf 7674584206371291693076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1794139) (lf 3440987) (lf 8412553062806469427246))) (node (node (node (lf 1237127) (lf 1026937269984591926) (lf 1237127) (lf 1237127)) (node (lf 34638307680295) (lf 7969885240535582031904) (lf 34638307680295) (lf 34638307680295)) (lf 7047274597) (lf 17046741046)) (node (node (lf 46732801155093) (lf 7822347340931912024140) (lf 46732801155093) (lf 46732801155093)) (node (lf 7047028807) (lf 8117504245614475083838) (lf 7047028807) (lf 7047028807)) (lf 2023669) (lf 131952938418206)) (node (node (lf 87650737709102135901454371) (lf 6789068429939049660430) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1728595) (lf 3440927) (lf 981879282806997036)) (node (node (lf 1433647) (lf 1044916484390223892) (lf 1433647) (lf 1433647)) (lf 51133398294605) (lf 3506535) (lf 139654084280366))) (node (node (node (lf 1646745) (lf 7896125300132025040954) (lf 1646745) (lf 1646745)) (node (lf 94905178124558541550665754) (lf 7969822192339821985828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 811051) (lf 16107700357)) (node (node (lf 3825410069) (lf 139654084526156) (lf 3825410069) (lf 3825410069)) (node (lf 14698520779) (lf 8560280160873489334360) (lf 14698520779) (lf 14698520779)) (lf 7852433461) (lf 16106569758)) (node (node (lf 56628540203047) (lf 7010510423617259749390) (lf 56628540203047) (lf 56628540203047)) (lf 48933972254741) (lf 3522869) (lf 1080976072298299436)) (node (node (lf 8781505959783715651726) (lf 6789149499130388987926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 6375989279) (lf 3424633) (lf 918839889180065844))) (node (node (node (lf 11611021453) (lf 8412697184591615311930) (lf 11611021453) (lf 11611021453)) (node (lf 140200686117039) (lf 7305766428382346068006) (lf 140200686117039) (lf 140200686117039)) (lf 7315497005) (lf 131955220865102)) (node (node (lf 10805797013) (lf 1080983771564163156) (lf 10805797013) (lf 10805797013)) (lf 8707854109071898083468) (lf 860217) (lf 16107700254)) (node (node (lf 12416589993) (lf 6789077440436839301140) (lf 12416589993) (lf 12416589993)) (lf 8191327264458147414166) (lf 3359055) (lf 139654084263980)) (node (node (lf 8855301943827497287824) (lf 7969930271034297679894) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 761945) (lf 94567060127788) (lf 8043735278220454035508)))) (node (node (node (node (lf 1597603) (lf 119859653066806) (lf 1597603) (lf 1597603)) (node (lf 33538661720085) (lf 6789140497428692369440) (lf 33538661720085) (lf 33538661720085)) (lf 9003074085041039229092) (lf 112159112134710)) (node (node (lf 14027071633) (lf 981901279884951636) (lf 14027071633) (lf 14027071633)) (node (lf 55531042086981) (lf 7969930289725995352120) (lf 55531042086981) (lf 55531042086981)) (lf 132507192074417) (lf 1035953267681312868)) (node (node (lf 34636696870935) (lf 118753900298300) (lf 34636696870935) (lf 34636696870935)) (lf 8781650092016033906830) (lf 3383707) (lf 7822203208151649861676)) (node (node (lf 33538393350157) (lf 747678906030800916) (lf 33538393350157) (lf 33538393350157)) (lf 104576584816600607743361050) (lf 3318163) (lf 131954281660462))) (node (node (node (lf 1187975) (lf 131955757334582) (lf 1187975) (lf 1187975)) (node (lf 93696104730989123407855654) (lf 8191291205416773091360) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 132506789404841) (lf 954865384510095418)) (node (node (lf 117110136316053) (lf 8412670172889455689804) (lf 117110136316053) (lf 117110136316053)) (node (lf 14027399365) (lf 8117540277710028996676) (lf 14027399365) (lf 14027399365)) (lf 2023651) (lf 837768490630152222)) (node (node (lf 11476983971) (lf 8559964868217642598414) (lf 11476983971) (lf 11476983971)) (lf 6107619411) (lf 3227943) (lf 7527109346167288709164)) (node (node (lf 91277957943850287122169870) (lf 8191327227616722354196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14832853197) (lf 3457387) (lf 981883680853508148))) (node (node (node (lf 9597722763) (lf 1144026468021010490) (lf 9597722763) (lf 9597722763)) (node (lf 104466155454618) (lf 972867685371576356) (lf 104466155454618) (lf 104466155454618)) (lf 1941731) (lf 17047224455)) (node (node (lf 14563877015) (lf 1144030867409764430) (lf 14563877015) (lf 14563877015)) (lf 8043708269824413548682) (lf 16443547829) (lf 981886979388424222)) (node (node (lf 1035923583082487942) (lf 8191183109130111352846) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 121510599237829) (lf 3473719) (lf 8043735273822407524396)) (node (node (lf 1369121227708629008) (lf 8560036930209727168534) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 52232641437727) (lf 3416479) (lf 981890283963367476))) (node (node (node (lf 25840603766799) (lf 8486529196882861523002) (lf 25840603766799) (lf 25840603766799)) (node (lf 139650796044462) (lf 8560145025396877279270) (lf 139650796044462) (lf 139650796044462)) (lf 16175177901) (lf 981901276059746388)) (node (node (lf 14832328845) (lf 139654084591700) (lf 14832328845) (lf 14832328845)) (lf 100949364644900102929465358) (lf 1007675) (lf 1026932871938015262)) (node (node (lf 3959791659) (lf 7969669061156398088212) (lf 3959791659) (lf 3959791659)) (lf 9076798001593970114710) (lf 3490127) (lf 1144013273075974190)) (node (node (lf 3959873587) (lf 8560289131788860375062) (lf 3959873587) (lf 3959873587)) (lf 729121) (lf 139649520541740) (lf 1144030865664933940))))) (node (node (node (node (node (lf 1204357) (lf 1080989266974900276) (lf 1204357) (lf 1204357)) (node (lf 12550824083) (lf 8560009910810986151962) (lf 12550824083) (lf 12550824083)) (lf 811043) (lf 98965106638900)) (node (node (lf 927837190347636870) (lf 139654084378682) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 106115624272048) (lf 882806686598266936) (lf 106115624272048) (lf 106115624272048)) (lf 7449927727) (lf 139652204896340)) (node (node (lf 120956615032972) (lf 1144040763551432790) (lf 120956615032972) (lf 120956615032972)) (lf 122609573945543) (lf 16376496348) (lf 981901273039798302)) (node (node (lf 11611234467) (lf 6789122476433113088020) (lf 11611234467) (lf 11611234467)) (lf 729173) (lf 3490133) (lf 131953072717870))) (node (node (node (lf 1155205) (lf 963882476215304246) (lf 1155205) (lf 1155205)) (node (lf 1098979476296319140) (lf 828750296393383968) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 108203214782563847118798918) (lf 117656670355510)) (node (node (lf 10134659219) (lf 1026940574693621850) (lf 10134659219) (lf 10134659219)) (node (lf 127007486189767) (lf 882809985133166652) (lf 127007486189767) (lf 127007486189767)) (lf 1085498367919587504) (lf 17047617671)) (node (node (lf 86441664369572614550798358) (lf 7969786150348663422988) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 132505178595529) (lf 3260685) (lf 810742494550982700)) (node (node (lf 97318390243469) (lf 7674674278363839266836) (lf 97318390243469) (lf 97318390243469)) (lf 999920078253867210) (lf 3424613) (lf 8043735274921919152174))) (node (node (node (lf 1253509) (lf 139653278367798) (lf 1253509) (lf 1253509)) (node (lf 105565532881064) (lf 6789149506826970382372) (lf 105565532881064) (lf 105565532881064)) (lf 1080992018976014504) (lf 1035930177802911802)) (node (node (lf 84022336846697872777953286) (lf 1144031966787190860) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15638143177) (lf 8191327255104513048646) (lf 15638143177) (lf 15638143177)) (lf 1108019663920054450) (lf 1026919677798285342)) (node (node (lf 125906229436579) (lf 6789122473134578204686) (lf 125906229436579) (lf 125906229436579)) (lf 14430134419) (lf 3440943) (lf 981890283426496556)) (node (node (lf 97318524477583) (lf 8559982887014198624278) (lf 97318524477583) (lf 97318524477583)) (lf 1810637) (lf 3391859) (lf 7527109350565335220276))) (node (node (node (lf 11476787339) (lf 8043735281518988918842) (lf 11476787339) (lf 11476787339)) (node (lf 1564735) (lf 8191327236412815376420) (lf 1564735) (lf 1564735)) (lf 1859787) (lf 1026932874287022156)) (node (node (lf 14564139161) (lf 1144034165944696910) (lf 14564139161) (lf 14564139161)) (lf 100344827939109294114947140) (lf 7986798647) (lf 112163071557662)) (node (node (lf 11342766245) (lf 8191246159524894654478) (lf 11342766245) (lf 11342766245)) (lf 103367511432038939215151174) (lf 3506491) (lf 8412679162496524402732)) (node (node (lf 132503030833321) (lf 8191183113528157863958) (lf 132503030833321) (lf 132503030833321)) (lf 122610177982670) (lf 112159246352414) (lf 7822338320538517733428)))) (node (node (node (node (lf 1335431) (lf 954865381221548086) (lf 1335431) (lf 1335431)) (node (lf 31339638579237) (lf 7969822186842263846938) (lf 31339638579237) (lf 31339638579237)) (lf 1876069) (lf 954862086109429812)) (node (node (lf 9731956877) (lf 981896881838440524) (lf 9731956877) (lf 9731956877)) (node (lf 106115221553312) (lf 7674701319752812838968) (lf 106115221553312) (lf 106115221553312)) (lf 16175194319) (lf 131955757736022)) (node (node (lf 34636831121435) (lf 1144040763819868250) (lf 34636831121435) (lf 34636831121435)) (lf 122609439662223) (lf 140204243271870) (lf 1026940568519524382)) (node (node (lf 11745452171) (lf 6789140490831622602772) (lf 11745452171) (lf 11745452171)) (lf 977398781112287384) (lf 3490135) (lf 7822257252446690033710))) (node (node (node (lf 188423) (lf 981897974504865846) (lf 188423) (lf 188423)) (node (lf 34638441930791) (lf 936836688792485920) (lf 34638441930791) (lf 34638441930791)) (lf 9076870068535266394278) (lf 126452763508790)) (node (node (lf 14161240211) (lf 131956697727076) (lf 14161240211) (lf 14161240211)) (node (lf 8486466154191170060422) (lf 972891874627551292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 974931) (lf 954857684640038942)) (node (node (lf 12953329817) (lf 7674701295563557027852) (lf 12953329817) (lf 12953329817)) (lf 1080978823360118928) (lf 3277077) (lf 8043591158634331406380)) (node (node (lf 1062946280693907596) (lf 855765297222090772) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1810525) (lf 3408231) (lf 8412697177994545545262))) (node (node (node (lf 1384593) (lf 131954281758778) (lf 1384593) (lf 1384593)) (node (lf 1531963) (lf 7010591500505180471332) (lf 1531963) (lf 1531963)) (lf 909387) (lf 116561118535764)) (node (node (lf 117657878806662) (lf 1080989268585513036) (lf 117657878806662) (lf 117657878806662)) (node (lf 6107553867) (lf 8560262142076933308496) (lf 6107553867) (lf 6107553867)) (lf 958517) (lf 116553870131230)) (node (node (lf 8412526040113556504708) (lf 8560009904213916385294) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1744981) (lf 3375413) (lf 7822338316140471222316)) (node (node (lf 7010555477762724118670) (lf 8560009908611962896406) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 6376087583) (lf 3252619) (lf 8412553066105004310580))) (node (node (node (lf 1155085) (lf 1144030866067587130) (lf 1155085) (lf 1155085)) (node (lf 34638307647519) (lf 7969822193439333613606) (lf 34638307647519) (lf 34638307647519)) (lf 1941613) (lf 139651667558407)) (node (node (lf 12550627467) (lf 1144031967324061780) (lf 12550627467) (lf 12550627467)) (lf 130306960629901) (lf 16577781975) (lf 119859653066782)) (node (node (lf 11879653541) (lf 8191345238716696985614) (lf 11879653541) (lf 11879653541)) (lf 122610110881943) (lf 3375437) (lf 8486529189186280128556)) (node (node (lf 132504104607889) (lf 7674701301061115166742) (lf 132504104607889) (lf 132504104607889)) (lf 778329) (lf 125353386082334) (lf 1144026467618357300)))) (node (node (node (node (lf 1597579) (lf 139650459451446) (lf 1597579) (lf 1597579)) (node (lf 33538930286629) (lf 8191291202118238208026) (lf 33538930286629) (lf 33538930286629)) (lf 107598678076771388835266596) (lf 102263507337270)) (node (node (lf 11879456909) (lf 954876383585796174) (lf 11879456909) (lf 11879456909)) (node (lf 1613893) (lf 7674737348549831868472) (lf 1613893) (lf 1613893)) (lf 17114718415) (lf 1035947770123173978)) (node (node (lf 52229017165847) (lf 972878681226281016) (lf 52229017165847) (lf 52229017165847)) (lf 8781587041621250719886) (lf 3227907) (lf 139653278367774)) (node (node (lf 1417261) (lf 7969732111551181389844) (lf 1417261) (lf 1417261)) (lf 104576584825608357357961290) (lf 3473755) (lf 1080966176827719726))) (node (node (node (lf 1368199) (lf 131955623100470) (lf 1368199) (lf 1368199)) (node (lf 30239992635415) (lf 8191246169420499304480) (lf 30239992635415) (lf 30239992635415)) (lf 7047258185) (lf 17046757430)) (node (node (lf 10182836929063844724740) (lf 1080977173957427276) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 13490512069) (lf 8560226103384309628990) (lf 13490512069) (lf 13490512069)) (lf 2007267) (lf 810743593928343582)) (node (node (lf 11208532131) (lf 6789077437138304417806) (lf 11208532131) (lf 11208532131)) (lf 5839167571) (lf 3473695) (lf 1026915279751790636)) (node (node (lf 34637904994343) (lf 7969849205141493235732) (lf 34637904994343) (lf 34637904994343)) (lf 6241820749) (lf 3539303) (lf 837768490630168628))) (node (node (node (lf 1646761) (lf 8412634134196832010298) (lf 1646761) (lf 1646761)) (node (lf 94905178115550791936065562) (lf 855774093315112996) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 614443) (lf 16107700231)) (node (node (lf 10268893333) (lf 8043735292514105196622) (lf 10268893333) (lf 10268893333)) (node (lf 14698537163) (lf 8560289168072744091736) (lf 14698537163) (lf 14698537163)) (lf 2007269) (lf 17046093854)) (node (node (lf 88859811120685952419553286) (lf 8191102044336818536462) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 51132995510293) (lf 3359031) (lf 1144026467081486380)) (node (node (lf 8781505959783715618958) (lf 747680005542428694) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 52232909938767) (lf 3449251) (lf 927847088434823220))) (node (node (node (lf 13758734477) (lf 8486484160886587736122) (lf 13758734477) (lf 13758734477)) (node (lf 140200551866543) (lf 7674701309857208188966) (lf 140200551866543) (lf 140200551866543)) (lf 16175177957) (lf 139651802259534)) (node (node (lf 10805797005) (lf 1144034166347350100) (lf 10805797005) (lf 10805797005)) (lf 1695823) (lf 729145) (lf 17047224350)) (node (node (lf 15637815465) (lf 675621311992741908) (lf 15637815465) (lf 15637815465)) (lf 9076798002144061571222) (lf 3408207) (lf 6862999539014284247086)) (node (node (lf 1466419) (lf 8117540252421261557782) (lf 1466419) (lf 1466419)) (lf 761937) (lf 954857687928700972) (lf 8412670159695316156468)))) (node (node (node (node (lf 7158066364012550996100) (lf 125357211287606) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64324987297813) (lf 738678303845810208) (lf 64324987297813) (lf 64324987297813)) (lf 9003074083391570215076) (lf 112159246352438)) (node (node (lf 14027202705) (lf 1026937276158738516) (lf 14027202705) (lf 14027202705)) (node (lf 7822338331541218279556) (lf 8117540271112959230008) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507057856721) (lf 139653278638180)) (node (node (lf 52228882915351) (lf 1044943973456347206) (lf 52228882915351) (lf 52228882915351)) (lf 1712209) (lf 3211529) (lf 8043564137036567134252)) (node (node (lf 33538124849165) (lf 7010510426915794632724) (lf 33538124849165) (lf 33538124849165)) (lf 104576584825607806998102042) (lf 3490145) (lf 139650863054894))) (node (node (node (lf 1253511) (lf 1026940568519524406) (lf 1253511) (lf 1253511)) (node (lf 93696104730989123407855638) (lf 8117540257918819696672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1080992019110461640) (lf 963872583764852794)) (node (node (lf 7822230218758660702340) (lf 8486457149184428113996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 14564270277) (lf 8560262135479863541828) (lf 14564270277) (lf 14564270277)) (lf 2023635) (lf 105565196288030)) (node (node (lf 8338730055520019054755) (lf 6789095451536813932558) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14430150867) (lf 3440941) (lf 7822257251347178405932)) (node (node (lf 91277957943850287122137102) (lf 8560262109091584475156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14832853197) (lf 3506539) (lf 1026919677798301748))) (node (node (node (lf 10403029131) (lf 7822347331036307374138) (lf 10403029131) (lf 10403029131)) (node (lf 104466155389082) (lf 990882084149493796) (lf 104466155389082) (lf 104466155389082)) (lf 1941707) (lf 954875276826345477)) (node (node (lf 12416393365) (lf 1080981572138221646) (lf 12416393365) (lf 12416393365)) (lf 1679437) (lf 974951) (lf 1026922976333217822)) (node (node (lf 2751782949) (lf 8560117990604973473806) (lf 2751782949) (lf 2751782949)) (lf 8117540287063797563540) (lf 3359035) (lf 8412670155297269645356)) (node (node (lf 106114751783085) (lf 828744798835245078) (lf 106114751783085) (lf 106114751783085)) (lf 140202699612375) (lf 3383707) (lf 1026926280237154356))) (node (node (node (lf 43433863667727) (lf 1080989267377553466) (lf 43433863667727) (lf 43433863667727)) (node (lf 106115691389105) (lf 7969876236634862157862) (lf 106115691389105) (lf 106115691389105)) (lf 1941733) (lf 1026937272199315540)) (node (node (lf 14832378005) (lf 8412697199984778100822) (lf 14832378005) (lf 14832378005)) (lf 100949364644900102929432590) (lf 16376496348) (lf 131955086163998)) (node (node (lf 3959808043) (lf 8559964871516177481748) (lf 3959808043) (lf 3959808043)) (lf 1777753) (lf 3375445) (lf 918829986595913774)) (node (node (lf 12550840499) (lf 6789122479731647971354) (lf 12550840499) (lf 12550840499)) (lf 663585) (lf 837765197262700590) (lf 8043744285419708792884))))) (node (node (node (node (node (lf 1335429) (lf 1144039661758087220) (lf 1335429) (lf 1335429)) (node (lf 837768498751226002) (lf 7969732114849716273178) (lf 837768498751226002) (lf 837768498751226002)) (lf 1876195) (lf 837768495663366196)) (node (node (lf 1140973581) (lf 927853686309896268) (lf 1140973581) (lf 1140973581)) (node (lf 106115624272032) (lf 936849882932019256) (lf 106115624272032) (lf 106115624272032)) (lf 7449731119) (lf 139652204494855)) (node (node (lf 120957017686156) (lf 139654084608086) (lf 120957017686156) (lf 120957017686156)) (lf 122609573945487) (lf 140204310257855) (lf 1026937269984591902)) (node (node (lf 12550774955) (lf 720657308266528788) (lf 12550774955) (lf 12550774955)) (lf 119311374647496) (lf 3408215) (lf 139649654112302))) (node (node (node (lf 1220741) (lf 981896874993221686) (lf 1220741) (lf 1220741)) (node (lf 1098979476296319124) (lf 7674674284960909033504) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 108203214782563847118798886) (lf 119855693643830)) (node (node (lf 10403111059) (lf 1035947773948379226) (lf 10403111059) (lf 10403111059)) (node (lf 127008023060679) (lf 936853181466918972) (lf 127008023060679) (lf 127008023060679)) (lf 1085498367919390896) (lf 837764092583575582)) (node (node (lf 86441664369572614550798350) (lf 7010591487311040937996) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 132505178595473) (lf 3293453) (lf 6862999537914772619308)) (node (node (lf 130304007577741) (lf 7969822183543728963604) (lf 130304007577741) (lf 130304007577741)) (lf 999920078253867162) (lf 3457381) (lf 8412670156396781273134))) (node (node (node (lf 1384581) (lf 131956831207478) (lf 1384581) (lf 1384581)) (node (lf 105565532881048) (lf 747687702123823140) (lf 105565532881048) (lf 105565532881048)) (lf 892971) (lf 131953878671418)) (node (node (lf 83573018345606) (lf 8412697194487219961932) (lf 83573018345606) (lf 83573018345606)) (node (lf 1663051) (lf 8560262136579375169606) (lf 1663051) (lf 1663051)) (lf 2007157) (lf 131953475354654)) (node (node (lf 6641602578041397330052) (lf 7305631307199385174030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14698569923) (lf 3457327) (lf 1026926279700283436)) (node (node (lf 105015240155279) (lf 6789122477532624715798) (lf 105015240155279) (lf 105015240155279)) (lf 1826911) (lf 3424627) (lf 7600896326860307644468))) (node (node (node (lf 13624270987) (lf 8412670162993851039802) (lf 13624270987) (lf 13624270987)) (node (lf 34638576148527) (lf 828753594928267302) (lf 34638576148527) (lf 34638576148527)) (lf 1859755) (lf 1035940073541779532)) (node (node (lf 1269787) (lf 1144039663502917710) (lf 1269787) (lf 1269787)) (lf 100344827939109294114947084) (lf 7986667575) (lf 113262583201822)) (node (node (lf 11879653543) (lf 8560226076996030562318) (lf 11879653543) (lf 11879653543)) (lf 103367511432038939215151126) (lf 3522875) (lf 1080981569856520236)) (node (node (lf 132504104607917) (lf 855766396733718550) (lf 132504104607917) (lf 132504104607917)) (lf 139652943790294) (lf 116557158711326) (lf 8043699249423435006004)))) (node (node (node (node (lf 1597575) (lf 981886979388424246) (lf 1597575) (lf 1597575)) (node (lf 31339638579221) (lf 7674701303260138422298) (lf 31339638579221) (lf 31339638579221)) (lf 57731139018789) (lf 1026919680147488820)) (node (node (lf 10805715087) (lf 1026932878112227404) (lf 10805715087) (lf 10805715087)) (node (lf 4765294659) (lf 7969849224932702535736) (lf 4765294659) (lf 4765294659)) (lf 16175194287) (lf 139652339130454)) (node (node (lf 52229017165851) (lf 139654084640858) (lf 52229017165851) (lf 52229017165851)) (lf 131406606491791) (lf 140204243140798) (lf 139652607197214)) (node (node (lf 12550758563) (lf 738671706776043540) (lf 12550758563) (lf 12550758563)) (lf 119311374549144) (lf 3359067) (lf 7896044228741662457902))) (node (node (node (lf 319495) (lf 131955220398134) (lf 319495) (lf 319495)) (node (lf 34638441930775) (lf 972865486348320800) (lf 34638441930775) (lf 34638441930775)) (lf 9076870067985174806694) (lf 16107216950)) (node (node (lf 1220629) (lf 139653279121508) (lf 1220629) (lf 1220629)) (node (lf 8486466157489772093574) (lf 7674728344649111994430) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 679987) (lf 981879282806915102)) (node (node (lf 12953329809) (lf 7969849200743446724620) (lf 12953329809) (lf 12953329809)) (lf 1080978823360086160) (lf 3211543) (lf 837764092583657516)) (node (node (lf 1062944631225090188) (lf 936830091722719252) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6241869909) (lf 3424615) (lf 1080983769014026286))) (node (node (node (lf 1646737) (lf 139650863153210) (lf 1646737) (lf 1646737)) (node (lf 34638710399003) (lf 7231952429390097743908) (lf 34638710399003) (lf 34638710399003)) (lf 909355) (lf 116561118552148)) (node (node (lf 1677910037) (lf 1144039663368699980) (lf 1677910037) (lf 1677910037)) (node (lf 6107521035) (lf 8560280156475442823248) (lf 6107521035) (lf 6107521035)) (lf 7852564565) (lf 119852807667742)) (node (node (lf 8412526040113757855876) (lf 6789140487533087719438) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 51133264076869) (lf 3424565) (lf 8043699245025388494892)) (node (node (lf 8781505959783715651750) (lf 6789140491931134230550) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6376054863) (lf 3375481) (lf 1080966177230372916))) (node (node (node (lf 9887652990688889487364) (lf 8486466146488078221370) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 106115691405487) (lf 855775192826740774) (lf 106115691405487) (lf 106115691405487)) (lf 7315693645) (lf 139651668041804)) (node (node (lf 14698373275) (lf 8412697198885266473044) (lf 14698373275) (lf 14698373275)) (lf 8117504253868195217548) (lf 7986815033) (lf 125357211287582)) (node (node (lf 12416524453) (lf 8560289127390813863950) (lf 12416524453) (lf 12416524453)) (lf 122609976533143) (lf 3457357) (lf 1080989266438029356)) (node (node (lf 7084346957107568115856) (lf 7969849206241004863510) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 778321) (lf 16107233310) (lf 7822347327737772490804)))) (node (node (node (node (lf 1335443) (lf 112163071557686) (lf 1335443) (lf 1335443)) (node (lf 33538930286613) (lf 8560262112390119358490) (lf 33538930286613) (lf 33538930286613)) (lf 134705812644005) (lf 102263641554998)) (node (node (lf 14026940557) (lf 131955221332046) (lf 14026940557) (lf 14026940557)) (node (lf 55531042021443) (lf 7969885253729721565240) (lf 55531042021443) (lf 55531042021443)) (lf 17114718383) (lf 131956026171482)) (node (node (lf 52229017165839) (lf 990893079735795768) (lf 52229017165839) (lf 52229017165839)) (lf 8781650092566125297806) (lf 3514795) (lf 17047617566)) (node (node (lf 33538393350181) (lf 8560027921910960783380) (lf 33538393350181) (lf 33538393350181)) (lf 104576584825608357357961242) (lf 3490139) (lf 1144016571610906670))) (node (node (node (lf 1630343) (lf 139652204494902) (lf 1630343) (lf 1630343)) (node (lf 34638307581975) (lf 7969930276531855818784) (lf 34638307581975) (lf 34638307581975)) (lf 132506789404901) (lf 105565599604794)) (node (node (lf 10182981044251920580612) (lf 1144027568740614220) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14027399367) (lf 8560262132181328658494) (lf 14027399367) (lf 14027399367)) (lf 2007251) (lf 131953072652318)) (node (node (lf 11476967587) (lf 7674521152677973508110) (lf 11476967587) (lf 11476967587)) (lf 6107603027) (lf 3359011) (lf 131952938500140)) (node (node (lf 34637770711055) (lf 8560145015501272629268) (lf 34637770711055) (lf 34637770711055)) (lf 14832853205) (lf 3359083) (lf 918833285130797108))) (node (node (node (lf 7379454317793767374980) (lf 8486421110491804434490) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 94905178124557991190806554) (lf 882795691481989156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 109412288176133264657432618) (lf 16107700359)) (node (node (lf 10805780631) (lf 8412670173988967317582) (lf 10805780631) (lf 10805780631)) (lf 14698504387) (lf 2007253) (lf 918836583665713182)) (node (node (lf 783718705347707014) (lf 828740400788733966) (lf 783718705347707014) (lf 783718705347707014)) (lf 102762974726248130400632900) (lf 3408183) (lf 8043708252224643252268)) (node (node (lf 8781505959233624260750) (lf 7674593214670058078230) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 52232909938719) (lf 3506553) (lf 954868686199095348))) (node (node (node (lf 7527046280383705464964) (lf 1080983769819332666) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105565935583406) (lf 7969849215037097885734) (lf 105565935583406) (lf 105565935583406)) (lf 1974509) (lf 963886877416013908)) (node (node (lf 14832378011) (lf 1144039663905570900) (lf 14832378011) (lf 14832378011)) (lf 44535523106831) (lf 13872483031964266987576) (lf 954875276826345502)) (node (node (lf 15637881001) (lf 7010438369321756573716) (lf 15637881001) (lf 15637881001)) (lf 9076770979996205891734) (lf 3440975) (lf 7822230230848925761582)) (node (node (lf 3691421747) (lf 8191327228716233981974) (lf 3691421747) (lf 3691421747)) (lf 761889) (lf 1026915279751708677) (lf 8486457135990288580660)))) (node (node (node (node (lf 106501) (lf 16107700278) (lf 106501) (lf 106501)) (node (lf 93091568025198314593337380) (lf 6789149504627947126816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1892455) (lf 113258623778870)) (node (node (lf 1543675923) (lf 131955623985236) (lf 1543675923) (lf 1543675923)) (node (lf 8412670172896167501956) (lf 8191327247407931654200) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 132507057856689) (lf 139653278654564)) (node (node (lf 34636696870927) (lf 6789068428839538032652) (lf 34636696870927) (lf 34636696870927)) (lf 5436465229) (lf 3227913) (lf 8412499018511429255212)) (node (node (lf 90673421238059478307651620) (lf 828743699323617300) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 122610379350171) (lf 3514795) (lf 7822338317239982850094))) (node (node (node (lf 1384583) (lf 131956025802806) (lf 1384583) (lf 1384583)) (node (lf 93696104730988573316399126) (lf 8191327234213792120864) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1080992019110461608) (lf 981886982274367546)) (node (node (lf 1237015) (lf 1080980472492359756) (lf 1237015) (lf 1237015)) (node (lf 15638012101) (lf 7969930297422576746566) (lf 15638012101) (lf 15638012101)) (lf 2023603) (lf 918833285130780702)) (node (node (lf 1351717) (lf 7674539167076483022862) (lf 1351717) (lf 1351717)) (lf 14698586323) (lf 3457325) (lf 8043618180232095678508)) (node (node (lf 91277957943849737030778894) (lf 6789095455934860443670) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1810651) (lf 3285391) (lf 1035926877187260468))) (node (node (node (lf 11476770955) (lf 8486430117691059191866) (lf 11476770955) (lf 11476770955)) (node (lf 102816283967642) (lf 7674701308757696561188) (lf 102816283967642) (lf 102816283967642)) (lf 1941675) (lf 954875276826345479)) (node (node (lf 14563877013) (lf 1144031966921408590) (lf 14563877013) (lf 14563877013)) (lf 44535388921925) (lf 974935) (lf 1035930175722176542)) (node (node (lf 3288670247) (lf 7969849201842958352398) (lf 3288670247) (lf 3288670247)) (lf 9003002017000365523092) (lf 3391803) (lf 1080980470344876076)) (node (node (lf 132503030849709) (lf 7010591492808599076886) (lf 132503030849709) (lf 132503030849709)) (lf 140202699612367) (lf 8925921310) (lf 1035933479491911732))) (node (node (node (lf 783705509597364358) (lf 1144039662160740410) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106115691389089) (lf 8117540261217354580006) (lf 106115691389089) (lf 106115691389089)) (lf 1941709) (lf 1026937272333533268)) (node (node (lf 14832377997) (lf 1080983771698380886) (lf 14832377997) (lf 14832377997)) (lf 100949364644899552838074382) (lf 1999084) (lf 139651667558430)) (node (node (lf 3959775267) (lf 6125012668180596998164) (lf 3959775267) (lf 3959775267)) (lf 5973401685) (lf 3391829) (lf 954858784151748654)) (node (node (lf 12148170915) (lf 7674566195271317061658) (lf 12148170915) (lf 12148170915)) (lf 12986931216839938277408) (lf 954858787574546478) (lf 1144031965176578100))))))
set_option maxRecDepth 524288 in
private def p15819 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x169612385ac8b2f0f7c41f84f906760b2c1d8859685c30cd419d85a510690b7e2ec8847090a100c236847d08fe120421e884310521cdc264843302f202d42cd829b05c20b7c1658835159e16961db883e87132b5c1c440c585960312094c3d30251168e0188aac884b100c212453584d214d20dec4030379167e2718b228a9313ec570443f890610fa208c47b1695055627c8b268287099c58040c589f2152205ac401082101be01080b48047008c0a1401f803e01ba038c01f00e100b601680c4805f00bc0aa40b7804202da213c403084d15fe2ed857e8ad7176c2d1451d8bba1472099c5dd026515562ee85548a7316fc29c45258b7e1492000c5cd000114ee2e6853a8aa715ac2a945418ad615022c6c59f0b1916162cf85848ae3167c2b8459b8b8216ea051c5d5014516062ea85d28a9f17542a745698baa16022a5c5d50b4914de2cd85688a53166c2a544b18b9612c2290c5c9096114762e184b088af16f422b41338a6e04ca051c529014500e629080388a2b147401c40018a2a000257dc29b08de133c174806d035e04fc20a425189f6094212bc4fb04ad094e27d825284ab13ec12a439989f20e621cec4f907390e5627c8394872f13e41cb439b89f20e6a209c40108251056200841483d311ec0f4469380661a4a54cc4091675256623c8b4e871700cc1c5440b82ca2bea0abc03502ad056601a8158855b00dc15642ab806e0aaa157c037055d056e01a815a829300a40a4413d881604f2042c031010910be204842e819300cc06440cd80660332065c0330195020e018808280ff00c403f40818062020203bc02500ed02f601380bc818f00cc063441b880e106a216c409085910ae204842a828f00a40a3414f8052053a0a5c02902950536014814c853b00ac14e429f80560a7a20ec40708390c0e01883028b7316e422b428b9076211c24a882f05461b4c1ed878500fa0abc54c895916aa1424047828a96af0cec41f4b558f0a20ec42386d3055e20bc041807d05462562585cb0b037d2ab603f806500cf019c235429386320c5c14982ac8323119c0c8818f098a28be1a18345003928b65568a2d07f228ba556c3fd07f62ab25a9c01900220b6a02ec1070206017403b430381260c0c033808096a311c40a0819e864f0b2418f82fa83d307a41934b4f891a0c8c2534327891a0c9c2534b4d880612142728153084d2d2e0f381b08a7f15442e0853e969312342524b4783b206e2554c48909492a965528aa88af317042bc4aa5881e2a921d1c00500060e8c0784b45804e00940028003020e04041cf80f0968713ec0be826704a12d0610f85a78b4e17042a84b3f8b4a175429e4b0b8456158a574cae9096106f624284e502a62c2c0de4b3d8916143259dc48908592ce624781e3094917662e085a68a3f173428f80388b8b176c2e284b08a57176429548df87920f2c46f4b0592020f3c472469381b6031a2acc5d50ab11a4626885c78baa171c258442589c60d9458284248b6f038c04c80568b131a4c348805686c3157c2ab41eb83da07ac02b435d86ba12dc1b04567892e16da29ac4f903f603a4570839705fb159c2b58598825314d417e83f907fa0da409485890baa14ca29ac5770af217542e085890a6a0da41fd8128966f13a4248850c964b139c5924b3589ae0f0c27e4b338baa162258dcb1b0a192b5e19f8ad68af7167c2bd4b31813a015a597c56b0acd2cb60ee81ce965707740e94b298ab616c62e085b0964f0cec1e483948ae713ec07483cd073113062ee857288cb119426083a8964b030c11f4b2385461092590c259097213fa56cc47709fd130e191831485af2b6412f84c30406081416b4ae58a02140c25c8ae495b311a40c7819115b116e62dc85db0ae92c7e19d8366963b11e42514b1b897e096258cc48f094d16ee2dd8456962f122c2854b15831609bc12e4b13831611aa2c7c5dd0b1d2c4623b848d09452c3e26b83c30a0129e623f83c50a05167624585108a2f145c2ce438b814e03321c3c15314f10de61c3805307150dce1bc84bd06e510a62018428961b13ac28545b784ea14322cbc59708ad146e28d85b708ad165e2de83950b23145c2cb42d98bb6164216bc2d905ae00722b7c5c10add152619b83b30729146628c85489617109c584c5450b5f17542d74b0782fa06e2123c24708ad2c162d885c10b152c0e22b85950b8216ea580c17d03f6095a57fc4d7076e13f22a3c58f0bba15b2115c5c10a8d088e11184b904552bf601a81670386055a108c1fd04b1082e105820f04222a22105c9b10416269a57dc13502912be60c3846a84f309dc24b8278800f00d40034af782ca00d409a815895eb070c579400782b2001c02b4af3806a059c0ad4af1892e09cc286412784d601f40934aef830e06bc07d825e95db11f426a84fe95d70b0c02b4ae98b8e17542b0455d8ae2115c28b85bc865b17742ae43298652013c19642e7863e0b241734929954a24a41718aa695cf12040d64adf880213442388ade95cb117c12c4ae383fa08a22bec58f066e0a6c28d857d06ad106620384188a0b096c12e84b908be1412570c0e904ad157e2ed855e95bf050420a42478bb616e2122c24700a2091256ec4d70a09130e1d484c304bd2b6e1da835695b30ea41a3834900392b5e1db83a4887f0f3c16482a305f110f621e8055087d) (q (ReplayFast.packedGroup 6 0x21242e984ff08b211f45868843107610cc1c18ad501ca0e3a2e9c4d509ae210c41a8433070a2b5407283908b2f061c12f444382ee110a1b8c1d303aa06240ac42af83160962026c09b108e1b4c026805101c2036407282af0886207c42483e11076165c1c1827306e217062198ad086e329044fc8113156d0abe04d804d01ca03840258051108e20bc197844306e220ec15782a30706174c55f43719092207c41788470da60dc427584d709aa2bc441a88430f0a020c1c2843300fa25aa026c09b0482211c026884907c20f7c41f85c109ae1354421843d086625822e0c83b107e0cec1c184dd0b822bfc41481550b26160459a847d1086132421984f6809b211c417804d10760abc1f282a3071e0e0c2ee8a9709aa210c21e8433158d1776417832910520c7c55f45d387fa0fe4519404d905e026c42386d3103e21242758af10f0a01f41b884d709b2135441a83910492210c21e8385009a10cc041896a86e3212440f84eb15e21e1427f85d305bd0c46219829388de0a4a170c4f509e22a8a156c5dd153d02ee1d983710189026e17086d3155a026c02580bb0e6e2d3c42485bb092a12cc27f845d08fe0cc41888317055a005403f496385360dfc19a84cf15b51cde41d804b108e20bc157832f05462b041fe83f9146a038c56240bb908e0b8441d84e30136014420184430706207c424859715e212cc25f873707be20fc27c833b12c60a2c41481550b2a164c2ec8581166a11b423e8843099210cc2e3841309ee08343e080bb044d258e41d883f06760e0c41a84cb075e170441481550b2615a41ab82950536210c23e8418928f28342798a168e6f212440f809b05c2165c57884b300a2110c41d804b108e20bc1f282af065e0a8c54b8829063e2a542798ac28b2f21240288443108e20ec3698aad08061e144a3848507be20fc57688430866258426b84ff051611b424088290e6e05e42cb496190760e0c41a8379075e2b4c1e28835108620a414f829b1579251e3c2883b0096211c369882f055e0cbc04182a300fa25841fe83f9128e038c4b142e18136014422186d3155a012c1708b4f10921e142ea882f010601f44ad84f312dd0b86369809b009601444238acf105e0cbc4248acd0f0a020c03e8443103e0b7c27f84d709aa20d44218385086625ac4b380e307fa253204dc09b05c22d3a5abc47d166905561d882cb02a92d561d88358969f207c4248b4b84e6125c2884b3b83f2095a170c2e110912c9e1db8500964702d4580c3570b0a16a2170c8470da60b84567883b155a026c1ef883f06760e0c40f8af1096612fc57f828b10520ec416583950b2a176459a846d08fa12044218737099210cc209813f028208943e04aff907e1b4c556883515c30ebc26585c1105203142c9856906ae0a6c568caed10852b3e1f0884885c30b844244a9788fe0eec27e42e1908e20bc24186d3155a026c566883b055e0a8c1c78383152e207c2798af1084a2b1c25982e1087a11f427e443f863e10fa566c4eb15e2207a04dc6d301362ab61e383d107a6212441d85d5105d29b60498082923b15e42ca45d5892a2c32145c47f078213f204dc28b0baa212424a809b0a162c34259883b071e13fc1c1847d153e10f42eec4f315a9026e42488470da60c1c1f080cb10760e3c1c18aed108610f4219896b13f20444520809b14f20cc22edc47f0a051756197809d01360a3440f45d38652170623f83c509f90d66165839485171b4c145884909d617041e3850b092a0f4c417420f841e0d622e6c3e107ba20bc2e4883e8b9705b40a742df89d60b7a2e0c78505162124576884309d6211c24286d3087a10cc40f85c1106a135c27f82df88b2143413888130a1611fc41483e107ba20bc41f84f9059a0b7c2ca83b10ae517061a6838507222b3456a83f507c20f742e08ad28b870f841ee882f107e01f41d785c90b2a15e4193882908fe170c27e45c9866e0b341ca45c3875a0f841ee85c1905e20fc03e8337059a0e54294c5950af20c9c1e2882886e30d5c2b4859286b7006406341db814e031a01cc0390a52076a1a2c37306e20d140634293853602d2145c28b0b8221242de88470f0a12141ad845908ba11b423e847f09020a4a1adc28b0b7a2bcc42385c30866210c26a8419071e0d6a2e1c28b0b7a20ec06586d3071e0e0c4fc8acd103e0fd41fe8ad314820a0455b80f70236285a2e0c83b07a21b4a2dfc17d04ad16f60ba84428b77125428545778aee2ccc1b245a58122020a1c4c1790b350c4e2308312851720ec36983d11092211c3c284850516116422e846d08fa11fc240843d0527210c4148737086605e4149883b108e100c157882f0546167c164891d0b490a4e41d84030b2e2a8c18884f505422b54212838916ad0a2e423828b086210cc42184d5083213f420d8af705260d6e1ad84f109e629b42118a9686b70a44156429386b60e32145c8470f0a1214369828b055e20bc03e85ba8517212414588471076138c20186d305260f7c41f84f90676207c281828509fe0eb413884c709b2204c3e084bb83f203a42e38593072d0a4e318850b052612ec2d1804d011e110c52183fd15a10a2e4238785090a18c43698495055e20bc03e85bb09e60a2c40f45bb908e20ec15184030b3e16cc2bd82ff05920b34414883f07762bfc27e8835071a13541c0843d158d) (ReplayFast.packedGroup 6 0x243c1df8366889f13640fe84ff08be097a1b3c01f078a23241e188f3075a0ce4576804d0f5e242423784cf0536113c47183e111fe0dfc19a80c309ce0d9c2bf8356889f0c7c164896105ca13042b6444788de22d21e0c04b03e50ce613a85d285cf0e0c1c288ea851f07dc11e426390c20c7c42c40b187f20b9200fc01f0161084624084fe816302c41e188fb018a0f14469417f892613b4154842a816301341e18aed016211fc0bf418182821344209417f91f6234c48980c1866e133c1c2844281632bb42c98acf09fe131c27084f911f6244c40483370802028e0fb85c6810f03dc143401f875a01343698567109a03a400f872104220e5c1f083c0803f01343698567109a03a40fd82690b2a164c2cc856f0af22ccc597854904a6111c2278455030205ec0bf801f0786225c1f0882e803f21340fd86510caa0eb41e28891063e0b9c19382e505f2021c00f85230a4e14dc1e1828f0002098c44f80c101620ce40514567809a1b4c2b38767112e0f844518155078a22423b3c3ad0b922b522b3c59316660134369856707c20f0c41745678b2a15e402686d307260f942758567078a1e6a369c3ad0bba1b4c39083e10ece03a4108839707830f0441a476790e205545664721875a0f0c46c46d389f20eb42c9859916662cbc369826903f603a40a1854902f61c8457884e1096613ac27f84810ecd1c8627c8721090213fc26384d709c2211c3d446d38b262ccc2ee86d307c221c406184e712cd1b4e1c985dd10c216542bc83e509d62bc43ca89611599177613885dd0da613fa56ac3c3113d2b4626e85c6959f136427f4acd878a2162563c26b02fa1522562c18303592b0e0c181d29583060c2354abf81d2095246cc8d901d221ac2e48860955b050410f4aa3866e0e5a45ac29b0829084645a839907c2084254bc2cd090e0bfa3cdc897112225843cd482f913e20bc45148d9872e0e6419b82cd11b12a56165857294830cd447f49698322097a2bfc57f0b0d211e19b88468ecf25a43b3418b84de062a4aec1fb12b928d606a80c6946713940a98b4d142f2ca411d48c384d222121c4c487071122d61cc839705960cec4614211859a0b2c45a418b831608420ddc07d090e06ea423c0e903f6211a506c1fb164925b602a8051072125a6061896787062c7a4b2c40309ca170a4b0c07d090e0c9a4aec1f70f9d25560618b1e908f14d41cb84530b8520ee23481ac906b0cec19b88ea905f030c273837f163d1f0606184e7163d0bee166807d090e0bea3c2c0db01951cde13682690f291b4e22c845f1635177625984b90a1a118c12c45d3892e062c58d45cd80960cc22e0c1fd044d168e4fb811112d1160e06b80c68977012c1c84085830e0962041c1fd098901960328084809b0134041884905af13a4248850a81070134369808309760b5a157c26f055d12ee26383c709b2135c26a87c1106a210c2008849103e2cdc1f083df04e220ec41f88130676137c27c83af09750d9626985c685af2c3c16b42078026081a16bc083109220d41e383e107be20ec41f833b06fe20d4570883e8107020c424424781de0b5a041c083105e0f1c02686d3166e0f7441d8247098e137c1c184d909ae13543e0883510860cd4200881f04ca1244274827304e21e14409848700fa05f427d81f90b8e12c42a2858d037e0d940a882a1085d091e041804d166e20bc1e386d3152e20a4164881f04e609c43c28813090e01f457684ff02fa13ec193884308da15d420082468a5311bc1bf84cf066a0ed4288c29b06ae0b942b7858288af163425842df89920cec1c0844282b71244274842f085605ac2224083809a0fa459b83e5107e20bc04186d2813705ac0ab408384ca0f1c40f827304e21e14409848700fa03a40be8aed1086100404184ff09b2135c3e0883503f20ebc2e682fd04ad020e16684f908da11fc22b88290af60c9a026c09b0da6013404182d5155a211c4248ad70baa16ec41a837909660e1427f847d108610f42198ad4810720fc27c804d0da62ab404d884708062d3c424881f0f0a175424a85bb090a20ec28885d3096609c414584ff102620a4236817d05962c0c0aa404d85be20fc41786d3155a026c0268055009e211c5a787850106056c2b4807d106a25541c2896905720b144b2842312dd0b7e41786d3155a026c026804f108e2d3c3c2808300fa0b7c41d82a30706259415c896885bf20bc5a7878500fa21244238483155a0b7c41a83af0b9214a44b6420d88fa135427e41f58b460c5204dc849078e211c201809b1076138c1c1881f0b8212541ef883f09f20cec2e984d7051620a40aa85950b2617642c08b3508da11f442184c90866171c27b841303ea04fc10687c1048208922e9c83b107e0cec27c8383108e138c20186d3106a132c1d78aff0966136428687c104e212ec40945c38b2212c22e0c83b07060f1c423882f07ca120c1518569106a0cd42e084248ad3135c5934443853602ea031c06300fd026e1e3804d00aa014c02788470da60f84275882f0906207c578878501060b7c41a85c30136136412442df89d6207c578878509ae0a2c27f832905bd026e1f0882f09d6207c578878500fa211c26e83dd107e13e424183c708060e1426585c3075e0cdc2e484d909aa164c3e08843087a15a42e38433041e2572026c04d0136211c3698443155a))) (q (ReplayFast.packedGroup 6 0x2df623d84a48da712243694b7b877e2db25bcc54f043d091e1df82469657125c5954b77809607c2591c39106ed23662758af085130efc59040e188ee2b3c0f38289050a0384124816f164623621b8c1530ac2156411d429188ee135414841cd86462c720b5c1cd02d60dc2369c4750da52dd6161832a95ef2bdc0e748ff91fe095a188c4cb06212ba613481fb09f60cdc0748351073a11542288ae90a910d4613481fb01d20d424acc1e312b12dce59f8b5096e305040c085a70441259e0fc817b028209544b3822096df0a6c55d4b1983c62c625b6c4810a05104e238841296d7171c5b4c59307292b5e23481d2882707e413082510282104a561c32d0b41246e1df88b589b21402369c4370949146e24382c90a35166e166859a8bb7078c0e643bd88c606b2169c3bd05a515b623d81ac8a5f07740d6852f15850dd6219818081cb03941ba455d89960cd41c084df1236171a287c09902ce07c227ec3bf02b9124e26c8210877711841dd446587ba195213cc50f04f20d1a20cc47709f903be1df8501096e12e407743bb86820f741d542e995ae11841a340ef81de0efc12f8469075108a6014802704510aa615484ed0926026a148c489086e0a4420c406d88de0a6c23b848f03be15740c182c70ada06b409f806d05d222d21b9c43109ed0bce237829b0596122c23b8b17078e03142ca85d90ade0dcc14942bb85e60a7c15d84a286e710c436943438776176a0c4c46503120ea2155c37506e60d0c15541ef82ce07ba589c4971625143e27583dd0a1d07ce02781f296cf0f7c2dd4ae188fe2b821a4c43115310d1e1ee8b0c83130d1c1a4818908d52d9617e8aa2805b027c067802c85df13841774ac1875e2d922aec48104962b0220ec31f0592101e243855d15b50afe015802908390516203808303fa0d0c4b482bf01da05145174b6587961722594c43102fd0b8619b82e095a3100c568459b890e166a1b3c035006e10ba016c367005906260c68189003924c61ab8585096110b6265842c85c72b2417189309613014c0288444820b01b4057810495f715841cd842788a2171a0dcc1b91612109a216c40309ba2d8a20dc49109d210b21a8c4fb0b2616642e38b2f08a6095a083c3b3020d0d3e1a8834f16c9048e521894d024627321a5c34b01e10c66014802503510afe18c841b057e0a7200cc01901e1028e27080a29457100c57d4095812a01da4a5c9cb0246252a1a8cb6506a20d5454849e593ca28aa1a7c9a3069e269a515ca2b138e048c4a249e59652279408b8934964f12f41d54afb82a62c9a083c337020d119e2ec856f15f5041e165839a80bb041c04a805c83eb118c233846903e92d9654e89a906a62a4a1a5c01506952d8e27c83370b892d860f38b5f88f6129a5aec17d03f6054c11d81b901b308ac2ad40d581b2032c06a822696b711dc59e8b59896613fa50bc153142e2d3e2198b4c9643140c280845909661432581c481030e2c82128c1f904c20942221c1dd03ce1ea2209c4d10ac615842ec854f082613cc10f40bb866e02ea170c4cf08850ab617082ac92c312445a7415d88ee140a011c15d0045236623d88d8803f0f1c00f440587a62582099c405026529b61838a6c882f0b0c581417182e2105a2cfc4830b3d050e27d81428a2713a4289440b8052102a5a7c4e901352ca6088811512b52b160ef8ac485f70f6417d4291852210aa0a3c16d028d128616184a115fd2c9e2e285570475072e0c681cb00cd2c8e22c8463035515ae0ba856a963f01ac034846a960712842de4aff82ea111229bc1350a6d024e183809306552bae2758b3c95c30f142b34adb85920b920eac2b7055507360ea846303992b5e1a083dd07492b561518433084902061838093010106c60718390835306a422f81b0856b0b141c840e581ca0dea148c291056a0a723cdc05900e1127619f83a882ef000c004805680c305dc220405f80be0184235416582ca1e6a010c02109391a4e26b85008bab0f842ea45ad814e1a4a178c32f065611e4178456b813a2baa15cc4d909aa052a125c48101a312d427f408d8ad616b2011c21b0045016e046805b00fd00e6068803881bb091406e824a81cb039415c8390959b1f5c3ee829b0fa5259e196854c8117022c01c48ff88aa0e6a475c46f05362c8a46cc1e502ee1292438c0970655211e268840f043d20d60ef84a484a716645978252905f116422f81d2862f0b5418b479b826a051a145c4d70515080e101818f04b1026e217809b0855023e04780628ecf0cec1ce40b5853602d2169c2d307491c860b7814e895711dc56744a989561164254459f8806167a06cc0d90195080610084128da70b9418e84a28cab122c58646518b3614822e9c5d90b290ba629582e8816b02d4172852b8ae216a228ac171029d0bce15f829e85df07dc28e425182f60942100c56b0ba102e610080b9044d0bb6179845d05dd0bae17682eb08d51276295851489330b0c198849d093211aa26dc47508810c6626d841c86270c4c18c45138922144a2bfc09d06610f0602883c083e701540f9456d88ba11a40d5456789b213f220bc417029514de0b28156816f028405b452b8a5602da297c05b011a020206ec0dd045104c626584cd0ff5008e0988022803f0efc00f4527830e084425c825e8983035c065436780de14ac297401f803e) (q (ReplayFast.packedGroup 6 0x1746326864f00ad02960528a348b8f0fe45594257876a095a2e2c4cf076a24c206ccb2501b206fa2e1c26914190ee619f83b907490c6e24a831a8b7312f41d0850a849b13941264365866e0d922bdc1830af503760b480dc8af7125c59644af91be2c121cec31110410e262418ad4864f207c036884c86431b6c03686ce85f7122c58e415f867603a41ce408b87a6022a095c40108de16e4193408b84d603a416681270116158c2ca84ae811704ac03e8487059a09ac0be84fb045615e41c481bb037e0bec0af83210115049e07482cd024e14c416c855f095f0e7425785be8adf122404d438988020e2228bc46f05220ed428b455d88f62b122aac84900da2212295c3d311c902260d08089033d0e2623883888a530e0c1b445178a562b6a058c3cd016104160738104896b09c459e44b18596194224ccaa514a911e61398b3c888f127c235443780da21ca215c47908f61d4220ec84500da21fa0e0c1c102ba22020e0c3c5077e0702164c31f059214a20e0c857075a0704587886910ea02c4576887a816303142ca856f05960a6c23780b105c1101e06285d30525070636f83d307a2217c0e0886e874b0b541ef83a486eb0efc281437383ee134c2e241c18baa220a09dc167027607040ab42ff8af20bfa1abc4f902aa0cec2e143118cb61964188884f048e22ac37a835706e3140c23b88b086af0f0c1e288a111260e141e682e115da22ba188c06d161e228215dc47106e90a4e26784468523133c149418188e2060213cc471030205045a0425788de2b6a126c1fb06e22d0a0f4c2690d71024e1618092817711d421b81ee80db02ec53c834d05220e14576806d16f60a241df84fd04ca22d4281850108b2117425984b7068e2d9c1d4837906520e2c0f483b5159227d418f8701018623720f4c8cd0fd62de43a9406d817601b45768385052229e4265834d09c207ec27d824d08ee05742458ad916b62b3c1d684b304ca09cc58b825704f20f841bc81e905760c443b4855d11f90c4626584e103f613ec1b98930857720042e387fc83d312d424581e716c207a42528301064a0c1424c818502e22584030c41100c203fc146427994f209e41ab82bb06221da43d688e104a210141ffc57b0ac90c4627d8401053611bc5bc871d080e1d5a15dc4fb10021cb43bc87f108020a6c237817b083909e60f38b61094a0b0c4388411035a06140b8425785222b642598b17078e2d6c139826502ba0eb423b8acf09162bb41c28a79099613840fd86f917161e84188824302fa079c5b084a5063a10c427b85d10b9e175c2af85550a2e095c11e810907fd093627d88c912120ed449887af148101b65768279077e22a423b8acf0fb6090c1228291091629e444683ad070a132c1a6824d114a0aec14d8a9106f22bac132827700da12c213cc385052229e426584e103f613ec126820d085609e40ae88ad1122228c1da85c7866a24c2215c20d069a229444688a905360ed423b848b159e0aec12287db04862a4a1b9cb79066a1d8a1abc70d0d862de43574311918e1d3c5bc87e6852329e4265824d05222bb4188847709fa057456788cb10061c3c48583ad04d22de43b580e100da09ea188caed121e244c38b83bf04d222d45b6880916f21dca148c8b109fa22aa0f7c4ed052102ee05d86fd066e132c27081fb09f611dc0ae8acf075a2bb456c838511fe12cc0f7848b16b62c5c13283c706ae24c406286c50b26090c2ac858115a208ec27b83110e210d5e53c84cb09c207ec35f86fb0d56090c20081e706e507be27084cb066e02ec37e815d075a23fc1c28aed08ee2b3c53c81fb09f62e5c12181ef12621c52148c48902fe1294251842b03da0a9c19541ef870a0cdc26584fb119e10040f78b630b8e09842e885930eaa13dc56081e708622d2445b40bb8dfa0d5c19b8a7909960d3427081fb09f60e141d788ff173a24c405d84eb0baa1bbc14886e70de2259456040bb88ee2b3c5ce8385048a0cdc53c84cb069a13840fd84fb06f22e7c1e380bb018a164c2e38ad1122a090c56687df09d20a425cfc47716b22c5a5cec4e109960cdc1d788ff14f21b92355c6ab0d7d0d5e26584e106ae1bd2574c2c106551bf626584e106ae29e427081fb09f60e141d7833709962bb437e89310e25211e22c84fe8d571aac5bc86fa8abb098427d82510aba1582258c8a516f21d121b9cb63094a17441b94357879a2ba20f7c337099610045b184b10a3a17442c2854d09ee211c1ab41c3838607ba402c43310092e6e0fd82690212095a480c337066a240235bc2670d6d0afe23e82be95b70a6c56d44bb809e12ea56dc31f15b52e66133877a8b730b242dc47af89d613ec5768a790baa2bc448488c911c61ebc200846f0536101e18f82c902fa101a47fc26911fd2d0e0fd8b42972f201c49887ec972b29e43f64add88ba2b725c9c38311d12e462408b34971f06140ab483588f6123c41a4b8d891a0c525bcc4c903f6090c0a0825104c22de42b04b8b88ee29e456787e6971311dc59a4b87882622720e6c48d03992e1623b8b389707060c0e84afd851a2bf41434b81887213b424482a7085524c6200829b12610a3e121828e87770eec1a3434983f6095a188c151069102365a7808d06212bee270838107ae255247fc1fb09f203a41a88afb11fd2c9e1ef82d5164e2d9a5bfc0a90199) (ReplayFast.packedGroup 6 0x11dc24584a286db08940ff815686cb11342248b6a85f311642854201891211dc235405f80be01da0e6c4c9040213da037c06f120a17640ca8903120e12ac56c87ff0966135c0a0818115be23b4218829b153223142058343039a0de41c283e3095e2992037c5d9120e12ac56c87ff09aa0aec481402d846200b2011c023043614e4296806e848f138c151848307aa0b3419d857705f1000e00182468313000c0c441458006051202ec00300b90d76001856a86a7000c4b4434f800628ba0c8c00303210d0600185b683d7000c0f5401d8006007202bc00300ad0c6e48180c310890ae615c84fe8633000c1608b3085c7133c171430f89f20d92093c26b024d02c61d780b0861705ec36d42ef84c214fa129c3d70f810936133824c819f0984129406f819e01ba176c3df06350afe23a842a842709cc10942b189b21702041c4d9010502e626c80b8844b1364112422789b2089a154c3dd068105c626c81708533133c4984291830614ba0fac45f03e909e62728a1681ab136406a426f870a2e4a129c4d112cd08a627c859a843b133417740a3899a028a109c1831655027e00182c502ea16da037c09f00dd06be22a845309f20cdc1b28b6882c300f401b8033008212cc25b84d7164504e622c845d0629034e25984b706ed031606285d3052102de0aa891d087d0286187830b08d501261b68784808f10ec554404587961c3a010c8f7028213442388209032a1a1c0fc817b04c201140c086db16e209e42d085ab01a60584196854104aa02240d080a1016e008429682b10a4a1e6c16e8299053e295c28a8aaa808b10c413088f711f6116c23b8489094a0764279853e808706cc15486ae8053136413e8223044e05b409c8148804f23ec25587fa804b116423181ae80070bb401280030c1217743038027008a2b62013c0250c22000e17684d9045212fc27f84590a161434013802915c6088c02184d9045212fc17684ff08b21434013802915c6000c13b404589ae180c036860a808709fc5a2402b80560fe41fd8988805726e41fe898a804b0bb401284ff08ee194c2ee8b0f069d009610e821305da011402180290056012426b8391008e009410d8a53149e0d4c1fc8a51070629e433b85d50655011e1048045008e0922012c04500920e4410e82130086009c0128029008e269c4c6891f033a0e1434185d104de17d210ec213008a009c0148049042a085c10e84ff09ae0e4427a8994843b00a401382bf008e012423b844509e6265a109cb0f0426087410c8045005201241c884f514b508761098241057e01140138029008e01244c784f304a6111423b84ff09ae0e4427a89b0842708240228027008e084c124899e842708240228047049200a4525821d042600ac54282bf008a009c0248b0f07222a241a984f106ba19f413c83190be90d761fc84f1150e1284129412b890e01f4095434f8c8e18bc0368682866b1344556431189be0d5a129c2531516086c4d542ed8cb20c4430982bf0d3a0114014802b00921a8c13785fb028229e4587868507220bb41c28a62862312ac35142f384ae151c56042f188ee122c25242ed8cd60a6c34242e387660bca137c1e70631094e10a86ce84671364571418b83ee0322001c00309ae000c0228027005601240c5833d071e0f0c1ae418b804e00ac1e1835e8193100434840878676115c3e040079436086c512400584a60e5a001c0870c96021c003818b0006178403685de8007062c24b8005000603c41a380c90092011424b8005000603c41a3838d0316010c012802b070208cc1ef83a3073e0c44178806d05da186c1da82e3157508ce1e88381008a00140638b4b13ee030c30c418b892e01140028003009218ec31085e701e209a41a3838d031619da003c087000e18ec2f3804500920e443108043008e09a40c5867709d62bc42e8418b808a001406386210086011c0248383018627bc13985d0800f01140248391000e09bc188806d0c3e062c31684e90465062e1e78335070a062a188c335070a18e41e7863704e62cdc322818b8712062a137c26f0c7a13ac578863684df01b431284eb04672bc430c40078baa001c064c62500da18f2003cb27070a09bc31f83c90c6e185426f8045000a17540648043008e01241398b37000e19142f089550186161c4f789d9046610b2137cb27070a011402180250052011c024806d0c4e18641398b37000e177c2bd80e90be2248450381991416078c317418b831601b415f864083170afc3144087867218cc34283110316184c1218047008a0924013802b0092021c1c8834e810f0c4458a8047008a062c124826f010d0c4618886328c9718cc342806d0c951b7e26788ea8db706041308b7288d30a6c56f42bf89aa0afa0ebc035006211a423081d68d9f08644d940b588de02d2031c09100c51b1606b81da80c7071c03146c3806200d40eb46bf89ca12141338b5c8ca3244c32888088d732e643e846af91f2054c41b46ab909e099c410467183022b0c128445b886623e2068c45b01a119460a087728a7f07e4268817b02822d4429f821e8c9f193c1fe83fb1591193e51e83f91471130e16582cd110d0dee1e68398868313ac1a0837a86370b5418d42d1891a00dc01882d109850d9e24884e906cd1936246845d0602128a0b4c16902ad0dee019803706f5175e33986710039)))) (q (q (ReplayFast.packedGroup 6 0xb6c00ac0150031043e1878109021e27ea187c9c5022a2862181c36b085d0bfe17f8a8d13da08c453a42ff85fe278411689d685ff08bc11b8a6a81e303c40c9401d963e007217dc2e5139e086c4ee4007800e085c10c8a1c85cb085c10c89d085b30cec47f41bf87e206fa0f4c01301e3005c078417782ee01da0e8c1e90f0d05ce0b681730445019e0c6806703a10afe08889c0857704444b542b3822e04444fd42af812e0cc2151c36f019902e606b80b9018d0a861e6852a808b01143814299834a025211ec217043629320abc16702ad08ee11d823c840f0ebc103429387622a5206cc15307b60a8c06c425f897e12e4423850c84a7125c28640d980fa121c59280d90ab6115417f405180a22dda123c14116a22cfc149423d94060ff450a423b87de0fc44ff423394260ff450042298f6e07ec3e2420f841e28a41fc8a26841f0ff41fd8a9a840f0f340748b65157d041e267857d020d07fe10380f083df05ec1a441cf899e134c40341c985fa16fa0dfc3fd07f62b2a0d9c1fb02f615220ccc3350b4e2b7a02ac19d081e009a027c04f00aa07c20c7c199125500863fd8761004221b20bfc45f08b21b0a0aac81502a3099c13586d4829305940a781e1039d04a63e481f7101904960e4830308d502de52a8a83043226b2021c1ff0291009e013877080730c3c2c94027804e1c7c01c84eb008500e63b780270e3e00e43b684e900872bc43a340398eca1cd401c80430ed21ac406183df0eb2139c1e382a3016e10c42cf85b30b1a14a205bc7650072010c3b483df0eb20a8c39a86b10186139c013871f078e0e0c1b4858b0af210fc15f8b390e8d010e39a80270e3e1d1c1c180430eb21ac4129858705b205543a889590edd010e013871f0e8e0e0c57884e90eda0cec01c83c7090602dc1518751048e109418e843105f61dba013c7350d6209b401c817f0eda13a424880270ed22d9c1ee87590eca121c03e84e7018604a4150842f02a21d1c001874102fa07ec06c402782fe1db435880270baa1d64243807d024a1cd41368741008605f40fd854902a22c2a013c3930e6a09b40d987650e8e000c013874082ff1cd4358826d007213940a9817f0eca030c0c7875907be1da43a380030e8205f40fd854906c2170a0c7c48500fa0a8c094417f8d621cd401c85d507ba1d643b4807d00f61d04092c0030e8d01ee0a9848504da05f40fd8b0b0a91010e3a086b10e6a07ec133817d00720f1c2748491085e0a8402187650baa0f743ac876900fa15241ff8a9680871cd413381b300720d8c27380c300f61d641ef8769004f009c07483f7008501ee243807d025100e639a874700061d04036875d0ede1d1c5a5871f00061d040fd826702fa0b5c3b68153090a19542ce876500721ac43b480d900fa0ee43ac4039890a05f42fb85f904ca1cd435884e502a607ec56385630ac208ac2d88559037e2c1c5a68429047608fc03d8163056600e2072c0d10989010e06183d1024a14cc2988b3305b22bec0aa875d05161d42013c7650ed20cec38f83d102fa14d439a40038bba010c0138b950bba009c0218aed100e000c40180e515b2135c36480b10ff503962ee802700862022013caed00061774255844f15c222d456783ad08da2c3c07c8233122604fc46984c9004e0194487402780861774013404395da010a037c9ad133e08b44cd40438bba0394021806f1225039602184810006177459a806f14f2212446984e103ee13442008481030e243c47d84f905960ec419b84670a4101be0c3815d03ce149c07d8ae68087000c2ee82990712010c485814108e21774001890b09a20eb41e183c511ea232c1c282bb095a240442080030bba090c0e6890f086210cc23b81ef1219010e14c85dd071a07dc02184cd04860f0c1e288f7119e0e1419b806f09722b64489406f89c213e415787b10e2a09b41e68a2b16aa24442ca85930af215642c08405047a13dc4738b290635010e14c83c3071211c40a084d108020e340fb84f905320eb42ee8043066e01941c2824309c2028c10781cd06e614842c984310b0e2b041e288d1116e05fc0378afb0dfd019619b82cb05360a4c20382bb0b520fac2b882e48087177402182af09722b6447d4043871a1774270838908e2134420081f709f21eac0bc80430146087429085930b4208a41cb818111b623b421888fb16220c8c0aa88c080870e242ee87ab02f20e34121840103ee0a641d6800306660cec47683970ab616541e288c10596010c47d8ad90972097c38580e706f5010e46082cb0f5613840c7838f07321c2c1368279047608f447c8043017e046427683e900ca03944ad438f879a1c2a1c6c5dd071a0cdc1c78836872f11c42ec82290302236c218817f08b50e3e1e18298871b0e3414c85dd078620da1c6c38905321774422814109a60eb41c282bb078a20aa15dc29b16020a4a107c4710282100426984dd08660aec0e685a10b5214742c2820e87130a642ee87390bba1dc427081f7000617743b584f90ee62b6426b8761066e0e142e283c50ea90a6614c85dd02ba1dca14cc2990bba0574489429982ba000c2ee890f009a07dc270838909f213c43498a7911f6234c19b83b305310e2627c84010302168410e83370d2623ea001c5dd000613f4352438180a61732064c1f9019106a60c18b8e82df05cc0b781a886ef) (q (ReplayFast.packedGroup 6 0x2db402e405f814a079c0f6805e80f30cc4080405f891611dc53c805f09fa00540804013850209c4139827d00f2070404886e115da124400985d5068e026c0f48a7904c60ca4086409b92c205a415381a680270b5c009834316ce098c194810d073e1a4c1bc832680270b5c248801307ca0444152804f0136124c0f4810882232bb457f841b02ce2bf429b81e906da042611982430f9d0246140827104e609f403c81c105ae124400981e705ae2bb42558b8914f213f40488109048608cc36e86d906960b8c19041098f9a1f2c3e482e30f8902460f4806912c206c4184801880271694048807f061a004c04d407984e609c4272807915da1e4c219879515da1e4c0f3847709561c6459a877508e21e340a08243070a073203cc48502a609f4138828100f22bb436e8b4f0b6a14640b7811703ce1b8203cc153083e2bd413e827105020764132811100f2018c0de823f09e6274c0848a08847f13cc50f4111890a054c20f81d9051a090c27a84f3037a2d3411f85b50a3205bc0bc81111442048c0f3849f159e1c9a088c41702220ff44eb428d943e254408889d2847f054c11f411984e609c414081d904ca010401f8033006a0d9c08c81c10bfa178c30b815315da11043218433047f06f4511811113b5046613e82730502099408c8aed0c5618c40f3828d082617ca08cc367007600fc1d1811900da08fc2ff43a3807600fc0368681047f135c56c821103e104660be81fb09ca054c242816f0a8a150c2ac85af0abe08fc2df811915da2d3c2f64119806a00c45cd811912850a362558477166a1834036860482df0a1c1468265168d01d60f38b61051a05bc03a887086b7222c46285dd161e0e8c429416b82f607e41308206812711dc0f18b8504e62d2c58c809302d50d160fc8ac683a314dc1b64155850e018c146415183a205440aa86e28557126405b89290fd1061e0c3859701f615b20ffc47b03fd07561a282b703aa0d6c155428f89c20a3a20cc4730ee51046239874886cb01b43db434b8dae01b436542eb822a13d44f240d181a21042160c0d10581068e06881a2812f034404b401581a20052033c0d100cd0496068812480bf034402f40a181a2028215fc0d11625072e06881ca8107034404142bb81a20baa0ffc0d115f1071e27984f505760daa08bc17d02f21a9a08ac1c71296045c08a8938838f168c51f410d857e071c086416d86960c4a032c3af00c903565bf80d4829b20bc0b6408789ce021a0a2c4d9028905260a6814880d7112c1b24065899e019200cc06b003102ae05581fe8663004404a4159808200ec198405780ae2e040ac416b905e05aa1fdc48b07f5104624d84468813102439b804c8813013435b86e087ff02640f842c1891a11ac18084a684670b0411989450232271a119c10b021224d2089c11304650fee25484db094d0fa61f28aeb07d10fde245848d07d10fc61f884f507ed0fc64d384f113550c6e1f8831b13ce08c453743f789e626f21f8c31b045e08b44ea434992e6266411b89a086671c9c395806d0e49085611e8991042a2682125c24b030e1204199834908d50c7e464831f11c50f8e0a0847103410f6e3fb81c100da1efa1ecc7f30f9601b43dd4039807217221eac329064d0f3e3eb82431031041e47d88d3020e244a1e5c7db0486206a1dec83900da23a21dcc06d10590ede3f984930eb50e8e45c806d10490e5e0ec8b7c871f123c0ef8b5e86c30edc1c7434b8c9a2e320b4c16915f904de09b8170865f079c5be40ad815a0d2a078c383072d012e029804b065d01a603480f0821b04341b04397870a22e208fc3a3023e27bc08c895e823f046c08f8938837f06fc1dc411387f6044a0dfc1bf072d0ee60df8a3f07de28da1d1c941142204844e1429987f60a621d0c3f30b8d015655a8a5f154e24b402a8aae82ab09b40aa43998c46030c33c439787f20fb451d429987da280a089c3f913fd001e1048007053206940098146821b044c086810913d9044e5078113138106b60d2814e832f2db4281847f06dd063e0cb8a5b031e2a020b7c1e708f610440d6816f030a052a1c7cadd09390e3602688c30e2d065e0cb8925033a29220cdca8914e208c44f441978336065c4914389925e2ac455b805514c107460e8879686f71ae43e14373870a0e0c3d1436f809e15fa15dc2bb13f1032627d80c886d30e0c1c28898864f193c1fa83f707e628da04bc09700bd0be62aa88fa858b106445840a7903e090c3f0401d864e227a00ac1e9002a029c00e416b891e05ac25242c1937e24f408889fc854300c401b831284031aac3ce400581d20012083c3b3020d06ce13481b2824f0f6409341b188120802022c2a10089062616081b082db2b5c0c4414f82da010c0a742b38a02140c25982f882470b142de411d8566048a087c10f0239001619b800486970e841a540d984da036215fc36906de042c15f436f927e042449b436b929a281408c89cc838f071c2d243699392252408c89fe86c328c44e4811b13fd0ace15983611275010e1138043044504764e68a43023a28121b0c11512dd069e57f841a8347068c0d3846a8693117441d433388b20ef2191c513092e2bda0a6c13702990c6e4ee8a83046e299a003c0071306261410a8986861f0c6c18789af0432296218dc30f042e08544c9430f94a2269410d8a868033) (ReplayFast.packedGroup 6 0xfc22080ad007a00ec1c280250b121a6c26583af0031009601286630cce0ebc03dc43315a500961da8b6e803300f401d8035006600fc02085890cca1a2c1bf84e306ae29fc4fa82350c5500361ad85e501861872004c0190d4a0064006800906ce00dc01886a10c9219cc09c82a1092a0f7c1f08315078e1a5c34685ef058e18c4074833b09c61d9c1a884c709fd003600c800d0cae0094300827315e205fc5ac402580120d9c03e86a10c9218c40fd807b01b20242006c0190bdd002605280950c6200941b3803b006e002c004800d001e1a8430081530142175c24a81f5163502961388656804b0094318826d0bdd009613280250c0202560eb817f057d009601286490c0209ac2f7402584ca05fc5ac82528033006405580c7007a00ec01b8035001600340078033007e010404a8b8908ee0dd40ae8acf14f202940708aed017a0a741c88ad9057209240bb84b30972058417f831b050e15bc1fc83ef01ee11041c483e704b600941bd40c7814a18d2050c037006a00c405040ad8802100c34d4019803202ae32d80a595da031a00cc03f008202b400c82f5007a00dc0198041171211dc53c8aed072213fc06980a4803302ac01b8031019605b41688b8d08620b545c48aed018e0062065caed0cea031e01f804106ce11041bb40ab806e00c41e38313015502b608c836707f502ae5cf8674814b19d434786890cde0b2434f40a192a629cc17b8a74812b00d401885da81231a341548696811b0efc387405183f61afc0288a3280f3101413585750abe16fa03ac47b03be2e0c09a81aa80d30f145b64063866e0b2c288405f892e09cc109818303ba0a44050832303550176074829305fa07ba029c7dd04862072028c431072d012e5b0832f05862dd40978074804706740114025953e085c4dd40198cde1a2434c80c50d3d004e0128b0f000e023400981e70031012603682430d8100a62428153037100965878007011a004c132802500da1ab457684ab0e0e2de43604025961e001c0468013003301b43844007802602340fd827105020764132806300a217545768069000e2c3c00c8b0d078e00940f3815d09560eb453c804907b201b412188ef05de1d6a012c0510502018c003827104e609f40098b0f00322c341e380690baa02340fd81d904ca0094193820f075a29e4024831f04860f64249802900f203e4086404982fa03a456385630aca08ac2c881bb0091009653c83288033175427585090922012a003cb0f00c60144009806902fa2bb42ea84eb011a09cc138828103b2099425d896d14f22ba400380e703d200640a181690ac6159402f822b0b22014c0dd837703e2124c5b6814b075a03ec0128b0d078e01241dc88d480930a4c55188b2800f014425d85d5050229e457482730b4a09f400380a501be08cc08682b507fa13cc1b5400780c6014425d85d5050209c400984eb14f22ba4034817d15da023413e805d005204041d681ad01220f1c024810d07fa001c1ec8535024e0cdc3f74091962e08ec07483d9063e0c3a034c2730026018c0468b0f14f201b43d2879f0526110c2cc871b165e06ca025c48b009606fa029c43d03ce01a4068405184e60a040638051064e05740cb4051850209cc04a827104fa004c0318495018e2c3c576808d03f609941d68a7900a2039c0aa81e901f205a4014805306e603c42df85650b220a4c137405381560e2c073819b022a141c05680e5098e014c048835b05261664597814300da1e8a029c3bd07b2030c4f1821712f500a657684930051014606680a501aa032c028810100a6079c1578113041e28b407483d9042e00aa066c0cd01d20ef406183d104de27dc4e5810b07fa24e418389f2819b044c250894702260a6453681c70465031e5878378812b0a0403183e514f22c3c1bc81bf173e0ca2031c28100c60f741ef83430ad20de427e83bf07a9018e53c8063173e031c16b827d05020ca406683bb037e16b404a40cd85ae02543c281be818f12545b382ed062e12f415b82d30afd018e1398063164e169204dc495164e16e41d2409593ca0bac27981230239024627382d88097012c0ea408d809a13f41398013009a079c13881d904ca2bb456c815d095612cc26b83ad14f2024404686d10d960b8c36640918f0220f441887330f76209c0be8261048d023658b83c701221664597808d0f061df4171877e812303a41498aa3104502360be80e9158e2cec11487bd05c61ee2009c2710026204c576881103ce2b64255872f09ae1ed4238880d028229e440584fd00ca203a02fc2d709220c0a028c38b019a04040818017002202540c982ba802b059c0e8401384e2004c259801515b21b8200ac01309662b64138801309d20704283827d05020054576843d00a210cc43e4051821e055408e4015802613ac259827301960844028401384e2005416b81c10a16118422c85bb05020464009805f05662b3c27f8b35075a12dc04681db07561b84435886109ca100c1e987cf10ee257401c408d81b6012c0df4015850209c4139827d0232004c02f80a50a122bb453c8b0f00ba0efc03c84930902005408081a3034a024402983811612023415180cd02b617540e08263061e20143e387cd0f8a145c3e4408d802e05a420d81c110d621643ca808d10f9024606380cb0baa2d4a03cc0a500a2076c03c80c680bb))) (q (q (ReplayFast.packedGroup 6 0x5e0018283002e002400c821703c6017c57884bf044e1f3c1348b0f0091017e00b81e30719006600b801900771b142608b150065006611784f309ea27ac01b89e8802f08b4117800905060a0400c8209042e086400b82e50a6e0c6a00bc583002e055c523801b028d0066001801904ce09a435a84d902e6017a00cc2830502012c13686bb0dc6097c113400980c20a0400c86c50b0602a412d8011098201d4141800900de02641168981049e00cc03f803b0095018614080190d8a160c054825b050602e42608075001201bc4bf8999049e0184025803383c600ca030c26d04861aea01dc22d036e24ca004c283050201cc00c86c5050204ec12e809901ae059c2608583002e055c004803391b20e3200cc033050600644b9897b006e13cc4be401980660a0c1408061002a01c403a80690276059c117807d131a269c00c80e3007600dc15e89a51356268c207807b04ba26041278aed0db901ee1fa80f7135100ce141807506fa0fe403d83f1025a00ca03ec22f023604844c08933038a023a03dc9a5045e25e203ac283050201ce4d084f309ea26dc01b89b480e314dc0ee8164802b0a0c00a822303ba2bb42054069933e26b4117897480c30d24030899d046225da030c22f045a25c202fc21115b20ffa02cc25b040a160a023c215016d00be1e2815c801b29e4000c01b00c20034268840d080213e40348021066e011c33686690eaa216c238814103f209840bd843500e62d4404481a102c6017c02c80710166148c11080cf0a7615442a680eb0bb20cb428e841504a20a5c0008133047206d4017407384c207e40a0833709a201ca02fc17b04c207e40a08471066e134428f852300be0684039c53d0a9e0324277821e805f1084017405f80e201661308059059e017a023c40d00d2008400684d100ea011a034c073000601a203ac14100cb11bc032404787621d8402383ef018101ce001889280d32284237800d0e960504032406387ae057a030c061081a0e4c015801b004101860308337001a13e400d875503021684200821d1055018619b800d09a20b2c1d980c50dbe0fac05a400d8ff601843f6840d039e0ecc17083ef001901861f687fb01821fb202fc33702f607e406782550ac615942ec859115be0d541cd402b805612ac001889e805700ac00188a0805700fc27c80030036227c5cf8ad915da0ce453c83c70966131c02087d700561e643a18819113a13840bc81f708020d5c44c85d50256225202bc4cb099a13243fa405384e62cdc049405184e62c82025c04b0f2213f43ca404b80961e3c1e48a79161e2bb43c4878d05be1e4a025c7950f2e13ac58b846508ee0f843c88b350f161e3453c84ff0f1213541798792808f03041f6800c80571b9437786ed05c61ba200dc047172212040288b5b0916124c27e815d15b22bb45cf8a790a0e12e41e3804b048a015c13b852703fe2bbc0c380ed01ee03e409f81e50296006c16d85d506020de4015820f145a014c1e782170796101c3e940578306077c2ae8835071e0b040398b748097122c02f81e7065e2d8402582c3060a0b040c281370ade0182028c481073a079c56c80e1000609ec247818316722c640d58171024a01d2023c051008e2db41df88a880a3011c5c8848100a20dd401f4051808e01442ee8b7b00c621da028c04716f6243a023c04700a201a402b806380da013202bc3850dc221641e682e115da21f2028c05101ce149a028c527008e000c1c28b910902124c2818a7915da2c0c07b80fb020e09d41258245078207cc053857f0722083a023cb91008e0144001886a80a32e44384804716da0f140208481052623ec2cc805f165e124c3d483450ff1011e5c8889e80831bdc44488bf09561f9402088bd1182000c2458851104609a412180930f3e014412682610e99010645f80411182011c27684890cba197c44484b508f2175405d8851068e1e7c37b88b31176022c01f4047808e230427488b90fca208c0fb8889167a12d423c826510a21e7c37b80c3051e155c2af8ac716f600fa023c74d118213a43f2882311122cf425a8265002621443698b791175010625588be807f23d4003c03f10ca2bb44778831000e23cc2558b5b0fe609945bc400791361d6c10884b315e21e9401f8865076e07e4240849315da23bc418824304ce09e4478849105ae2cdc382800714f223cc5b0804b008e0c1416081a9085d00fe001889a8013002402b403d8012053201dc009063100de004809e806b00240a2403380120d72018c00906a500b6004834e804b00240c8401980120d02007c00903d5002e4da8a8f14ee00b44f7400980160a2c0048b8902b1002e004831d00161a2426583850d4a11dc1ba8a7902ba2bb434c866f075a1a7c006c46f00c5002e53c8367007a01041c88009007600dc005800f006200cc01f832b02b20a742ea82ed00320eb423b8aed159e110405e800d0cf21a0433f85e9070610cc1cc89f8801b01041b3803f088200dc018803b00120cac176831d070a132c01a800d004a11bc03185ea806b0d9c056803d007600fc02085890d361994345860f09ba0d5c124820a804b0d9c01b8035001a0a6c0588ab914fa2af42118694801b0d9c0198667086600344fc4019841a003c020829d06ce00f41c8803f0882006433c86810cf6198433f83b1070601ea00cc04106ce) (ReplayFast.packedGroup 6 0xc1ad400f89f2163c1ac8395102e114410e400d841200240058001113e0ebc00d874902d621340068337079a13e4266804d014e07dc270806b035e003c1e2801f1122246420884b0801f000444f8a9d122e2a841bc803907c2225a006c0010489002e00080288013002c104800101de2c3c4558aed0011002e00d80010dea002c26b800107860b12005c0010e96213c13081f902f6228410388ab077e0b14458820d096e11dc4578015028211c4209853d0ac2067c132820104aa076424780e7004600f42538081074d001e000800700361d12003c0011156000445281950796206c27088a9000e10cc00584e9114d001e0a08471039a0e145c48006801700044528431086622a445382f1167a0ddc54c809d0385002600688ae800b137c19d842700c5000e0fb800a8003003c00280010006004c0988009110a2bb4404801b0ee609840bd81f911f600644898651077e11a42d085ab065a15042a9825507c604141104009800a003c0008003003613f45768021004e1074006829b100621e40fc82610332090420982650011009e013800d0ed5004e5c4800f000a000400188851012006c5ab8b35078613340fc87730832244c328845902f60984009890f06c200cc07380af019d004e404877304c219441d88a5d0e42004c424403389ae0cfc1b0835f01ce0a5412a8ac30829004e404877304c219444898b79048609941338a4b02921eca007c005000612ac58782f8800b2c3c002800105ba000c00d8aed001e12ac23b848b00a62e7c5ad805704ca004c28382f1094e10c428a809700660e141718027031e0de425d85d515d100ce019802710ce00dc383403389f210042378033009604a43e4873d062206040bc88630b42175428d885c806700cc33887b900221b02019c6ad0e561c6c14980e903f20722007c001000a2bb400d8003009a003c43e886b01621b82007c06d0ebe00443844005961e000416e80030066010c00283bf013613f414482e906520de4193827f001e0b9c1218a9b07ea2a72002c005161e00cc02184e1003600042378003007e0f641c2806d04861cfc43b814116b60734009803a8087000c25588b5077e00fc0368876806700cc25588b5077e20fa019c01b161e0014001803309fa0132019c80f0e660f6441f8b5b04ca104a002c001000600141068033161e057402885030a02117425b804301360ea4073887d00da07ec38387a700f2235a021c437007d00160018b0f077e2bb4003800510e500ee21882f08067083401940018006000453c8b0f00822bb442a800580da00ca000c0030002001442d802f1109001653c800509562162002ca790f8a2c3c00d80410e760e142388141000a202c27081cd08622164178801316b50016121880a800329e40018043000a103446588d309562e240004005807629e4587804100da006c255815d173e2d6c1b283ad078e0994413834b0e6207e41308004808713f401dcb0f14f201040368828806f0044019c8430da2207425580030f7a204458784fd003620cc41e816b004d00b60fe84d9044a037409e80ed005900a60148b890de500a657686f50dde006c3548a790dca1ba401485a908d21af425586f2805329e437286e90ae2161412b89630dce17543754023831a019c0e581d28033243c00689128003000446740178ae60bf455f40158a96153c0c084f306690046134805c80130a140048286801713e404340098006002c004815d171203f40f38aed0b9611dc1408b5b03c60a0c0ec8011002a011c403800d06ea200a00ac15d16b613f400a826b10fe003443c4015811a003438a401180961ec43bd872305de13cc185400980120132005c00909560132004c00b00120a0407e80f30a0a002407e8b0f02ba0be2005c009050203f4590400980120a04005801104ba03dc57240118972117c27f40098502002c008820305060ac400b800904b6096404280f50276051c18d8019124e277c526802314d1004636280588017002c0ee81e303c2005c141828115da2c3c0a78043008e003e3fc806d0f9d002e5768015002e0a0c14081d9025a006c5878a79029e088c023833309c205e4005800f002210c421c802907b500461408283002e2bb400d8b0f14f2053c11180470016057407f812d001e13f423b8037002a00441bc82bd03122e0402a84a315e60f6c1f783f7070d0046019832507d20042019c47709462c441fb8011808a0ab2005c14f008e02641ff804f0a1e0dbc0ba896d053e00cc02d80f500ee03fc00883a10b06047c0054033844600ca01bcaed05060a0459b8b5b164210f400d8b0f14f203fc1ff804f029e0dbc14f817312da00ce02a82ab07f20e2200cc019006613cc4f84033806e13d44f74019846213cc27a8a7b006e29da00ac04b002e0a0c1408aed0066005400d8b0f029e011c00c4033802e0024141828100362bb4587814f044608f400cc06d0eed005e001801702a210241408b5a802f005c141828103b2078c0ee8019002a00cc024803b13b9012605f8121063607144ab403395da000c02486c6802b0a0c14080b9002a0c6a00cc1e305060a0400c8227056212fc129838c8033005c004801904360774141805f15da000c01984c10b960bec11b8121148a07144a7405f83ba078c0ec8aed0006012637086b305de1c4a00cc1e310121b1c19c82690f9d)) (q (ReplayFast.packedGroup 4 0xd3425580010039003e004800f0956004c0068001003213ac00a8017027e019445640198002228a00bc4d9000207f40418025005a00c200ac34d0029003e000839c8013004c006800100061f64003800909d60b8c007401588fa00d2009c003002a1364009401580021f4a009c00115b22242006ca79000a0004001800d0fb60f2458787d706fe1f4c170800f95da1f72006c4ab161e002c570836300022bb41b4889f11220f2400082e11159002e0028001095622a2003c00100061f82002c3430006001c00083bf000a15a4005847708ca159c10687d90faa1f4c3eb82c90fb9002e001800112361f82002c0030009002600080030fc5001e1df809b00020dc2002c00112361f8a001cb0f0002000c00288a901de0072002c20909fa2bb4003400380160024000839300060e141b4889f005619541f0801b109622543a181f902f6098416683f3002d000e00584f907260024266800100360034001802b0e86212c0fc817b04c22afc2b085650b220014149889900822bac1e28265041a2e1a001c20900020914004800b005e0ebc19b83cd09f21334000800f0b9e000c1ca859300260b8400a8aed10390056266824309c2028c27b8919122a10c41bc84bb06ee0f8457440138002205c270818b15da223a001c00108a2130c16585d5102e) (ReplayFast.packedGroup 2 0xa001c255801b0002000c3944007803600140008748800b000c0048001000a1f5c255889e800b00345c480050002001c45888a911462b84275833d1122020c40f884d002200a2004ca790012002c002800100061f6a004c009001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15819 : (runProg 6 (evenMask 217) (s15819,get4 s15819 0) p15819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h48 h60 h64 h78 h79 h91 h94 h112 h124 h126
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u48 Z3270 48) 60) 64)
  have u56 := (R u64 (R u60 (R u48 Z3281 48) 60) 64)
  have u32 := (R u64 (R u60 (R u48 Z3283 48) 60) 64)
  have good : Claims4 f s15819 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5391,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1271 121),Z7302,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 (R u53 Z2512 53) 57),(R Z4240 u56 56)⟩,⟨⟨(R Z329 u79 79),(R Z5577 u56 56),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1640,(R Z7647 u94 94),Z1640,Z1640⟩,(R u126 (R u117 Z2788 117) 126),Z4572⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5795 u63 63),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,Z2005,(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R Z5008 u56 56) u79 79)⟩,⟨⟨(R u53 Z1043 53),Z7057,(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R u60 Z2245 60),Z3710,(R Z5214 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5442 u32 32) u63 63) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1313,Z7418,Z1313,Z1313⟩,Z2622,(R Z4330 u91 91)⟩,⟨⟨(R u1 Z392 1),(R (R Z5616 u32 32) u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1765,Z7727,Z1765,Z1765⟩,Z2904,(R Z4696 u56 56)⟩,⟨⟨Z722,Z6774,Z722,Z722⟩,(R u48 Z2035 48),Z3357,(R Z5069 u56 56)⟩,⟨⟨Z1101,Z7119,Z1101,Z1101⟩,Z2334,Z3775,Z5250⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5487 u63 63) u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1394,Z7481,Z1394,Z1394⟩,(R Z2716 u124 124),Z4398⟩,⟨⟨Z505,(R Z5671 u63 63),Z505,Z505⟩,⟨(R u68 Z1862 68),Z7820,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2942 121),(R Z4942 u79 79)⟩,⟨⟨Z882,Z6927,Z882,Z882⟩,(R u121 Z2121 121),Z3534,Z5109⟩,⟨⟨Z1156,Z7182,Z1156,Z1156⟩,(R u126 Z2391 126),Z3830,(R (R Z5323 u56 56) u91 91)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5538 u56 56),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1505,Z7534,Z1505,Z1505⟩,(R u117 Z2744 117),Z4476⟩,⟨⟨(R u68 Z589 68),Z5726,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1929,(R u60 (R u57 Z3003 57) 60),(R (R Z4975 u56 56) u79 79)⟩,⟨⟨(R u4 Z987 4),Z7016,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2188,Z3593,(R Z5156 u63 63)⟩,⟨⟨Z1213,Z7242,Z1213,Z1213⟩,Z2444,(R Z4066 u79 79),(R (R Z5348 u32 32) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5414 u56 56) u63 63),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1288,Z7321,Z1288,Z1288⟩,(R u121 (R u117 Z2544 117) 121),(R Z4262 u32 32)⟩,⟨⟨(R u4 Z346 4),(R Z5588 u32 32),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7692 u94 94),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u117 Z2833 117),(R Z4588 u63 63)⟩,⟨⟨Z706,(R Z5824 u56 56),Z706,Z706⟩,Z2014,Z3257,(R (R Z5017 u56 56) u79 79)⟩,⟨⟨(R u117 Z1062 117),Z7076,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2290 u112 112),Z3719,Z5223⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5450 u56 56) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1339 u94 94),Z7439,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2639,(R Z4346 u91 91)⟩,⟨⟨(R u65 Z427 65),(R (R Z5628 u32 32) u56 56),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1808,(R Z7739 u94 94),Z1808,Z1808⟩,(R Z2910 u128 128),(R (R Z4908 u32 32) u79 79)⟩,⟨⟨Z730,(R Z6839 u94 94),Z730,Z730⟩,(R Z2077 u112 112),Z3405,(R Z5075 u32 32)⟩,⟨⟨(R Z1123 u94 94),Z7124,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2346 u125 125),Z3782,(R Z5273 u56 56)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5505 u56 56) u63 63) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z7507,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R u53 Z2726 53),(R Z4408 u56 56)⟩,⟨⟨(R Z543 u91 91),(R Z5683 u56 56),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u53 Z1874 53),Z7833,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u60 (R u57 Z2948 57) 60),(R (R Z4951 u63 63) u79 79)⟩,⟨⟨Z913,Z6940,Z913,Z913⟩,(R u121 Z2128 121),Z3543,(R (R Z5123 u32 32) u56 56)⟩,⟨⟨Z1169,Z7196,Z1169,Z1169⟩,(R u48 Z2402 48),Z3839,Z5330⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5546,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1565,Z7579,Z1565,Z1565⟩,(R u117 Z2751 117),(R Z4509 u63 63)⟩,⟨⟨Z615,Z5753,Z615,Z615⟩,Z1949,(R u121 Z3036 121),(R (R Z4981 u32 32) u79 79)⟩,⟨⟨(R u68 Z1004 68),Z7028,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2214,Z3603,Z5166⟩,⟨⟨Z1224,(R Z7252 u94 94),Z1224,Z1224⟩,(R (R Z2451 u79 79) u112 112),(R Z4084 u79 79),Z5357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5425 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1294,Z7365,Z1294,Z1294⟩,Z2581,(R Z4298 u56 56)⟩,⟨⟨(R u68 Z366 68),(R (R Z5594 u32 32) u56 56),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u65 Z1689 65),Z7707,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2843 117),Z4626⟩,⟨⟨Z710,(R Z5856 u63 63),Z710,Z710⟩,Z2024,(R (R Z3261 u125 125) u128 128),(R Z5042 u79 79)⟩,⟨⟨(R u117 Z1069 117),Z7086,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R (R Z2294 u112 112) u124 124),Z3735,Z5227⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5465 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1349,Z7455,Z1349,Z1349⟩,Z2666,(R (R Z4356 u56 56) u91 91)⟩,⟨⟨Z450,(R (R (R Z5649 u32 32) u56 56) u63 63),Z450,Z450⟩,⟨Z1818,Z7771,Z1818,Z1818⟩,(R u57 Z2929 57),(R Z4915 u79 79)⟩,⟨⟨(R u1 Z814 1),Z6874,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2082 u112 112),Z3462,(R Z5090 u91 91)⟩,⟨⟨(R Z1128 u94 94),(R Z7132 u94 94),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u48 Z2350 48),Z3789,(R Z5302 u63 63)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5522,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1469,Z7516,Z1469,Z1469⟩,(R u53 Z2731 53),(R (R Z4453 u32 32) u56 56)⟩,⟨⟨(R u4 Z554 4),(R Z5701 u63 63),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u117 Z1900 117),Z7840,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2955 57),(R (R Z4960 u79 79) u91 91)⟩,⟨⟨Z917,Z6960,Z917,Z917⟩,Z2149,Z3568,Z5132⟩,⟨⟨Z1178,(R Z7205 u94 94),Z1178,Z1178⟩,(R u48 Z2408 48),Z3859,(R Z5339 u63 63)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5555 u56 56),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1583,(R Z7592 u94 94),Z1583,Z1583⟩,(R u53 Z2760 53),(R Z4538 u56 56)⟩,⟨⟨(R Z651 u79 79),Z5763,(R Z651 u79 79),(R Z651 u79 79)⟩,Z1975,(R u64 (R u60 Z3069 60) 64),(R (R Z4986 u32 32) u79 79)⟩,⟨⟨(R u68 Z1012 68),Z7040,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2236,Z3677,(R Z5182 u63 63)⟩,⟨⟨Z1231,Z7263,Z1231,Z1231⟩,(R u64 (R u48 Z2464 48) 64),(R Z4130 u91 91),Z5365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5433 u32 32) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1302,Z7395,Z1302,Z1302⟩,Z2607,(R (R Z4318 u32 32) u91 91)⟩,⟨⟨(R u68 Z377 68),(R Z5608 u32 32),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1724,Z7715,Z1724,Z1724⟩,Z2891,(R Z4648 u63 63)⟩,⟨⟨Z716,Z6521,Z716,Z716⟩,Z2028,Z3339,Z5059⟩,⟨⟨Z1088,Z7096,Z1088,Z1088⟩,Z2319,Z3741,(R Z5237 u32 32)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5473 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1359,Z7475,Z1359,Z1359⟩,Z2698,Z4378⟩,⟨⟨(R u78 Z472 78),Z5663,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u68 Z1853 68),Z7798,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2934 121),(R (R Z4936 u63 63) u79 79)⟩,⟨⟨(R u65 Z845 65),Z6912,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u57 Z2093 57),Z3493,(R (R Z5101 u63 63) u91 91)⟩,⟨⟨Z1151,Z7158,Z1151,Z1151⟩,(R u78 Z2381 78),Z3803,(R Z5317 u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5528 u56 56),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7525 u94 94),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u117 Z2737 117),(R (R Z4466 u32 32) u63 63)⟩,⟨⟨(R u68 Z580 68),(R Z5713 u56 56),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u117 Z1917 117),(R u126 (R u121 Z2979 121) 126),(R Z4969 u79 79)⟩,⟨⟨(R Z967 u91 91),Z6985,(R Z967 u91 91),(R Z967 u91 91)⟩,Z2159,Z3575,Z5142⟩,⟨⟨Z1182,Z7222,Z1182,Z1182⟩,Z2416,Z3868,(R Z5343 u32 32)⟩⟩,⟨⟨⟨Z281,(R Z5565 u63 63),Z281,Z281⟩,⟨(R (R Z1602 u79 79) u91 91),Z7602,(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,(R u117 Z2782 117),Z4556⟩,⟨⟨(R u78 Z685 78),(R Z5782 u63 63),(R u78 Z685 78),(R u78 Z685 78)⟩,Z1998,(R u57 (R u53 Z3122 53) 57),(R Z4994 u79 79)⟩,⟨⟨(R u53 Z1027 53),Z7047,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2240,Z3684,Z5200⟩,⟨⟨(R u57 Z1242 57),Z7285,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u64 (R u48 Z2471 48) 64),Z4167,(R Z5378 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5396 u63 63),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1279 121),Z7304,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 (R u53 Z2518 53) 57),(R Z4254 u91 91)⟩,⟨⟨(R Z332 u79 79),(R Z5580 u63 63),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1649,(R Z7688 u94 94),Z1649,Z1649⟩,(R u53 Z2818 53),(R Z4574 u56 56)⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5806 u63 63),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,Z2007,(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R Z5011 u63 63) u79 79)⟩,⟨⟨(R u117 Z1053 117),Z7068,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u60 (R u48 Z2248 48) 60),Z3712,(R Z5216 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5444 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1335 u94 94),Z7421,(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2623,(R Z4332 u91 91)⟩,⟨⟨Z410,(R (R Z5621 u32 32) u56 56),Z410,Z410⟩,⟨Z1782,Z7730,Z1782,Z1782⟩,(R Z2906 u128 128),(R (R Z4718 u56 56) u63 63)⟩,⟨⟨Z723,Z6801,Z723,Z723⟩,Z2059,Z3375,(R Z5072 u63 63)⟩,⟨⟨Z1105,Z7120,Z1105,Z1105⟩,Z2336,Z3776,Z5268⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5495 u56 56) u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u60 Z1398 60),Z7486,(R u60 Z1398 60),(R u60 Z1398 60)⟩,(R Z2717 u124 124),Z4400⟩,⟨⟨Z512,(R Z5676 u56 56),Z512,Z512⟩,⟨(R u68 Z1863 68),Z7821,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2944 121),(R Z4944 u79 79)⟩,⟨⟨Z885,Z6933,Z885,Z885⟩,(R u121 Z2123 121),Z3538,(R Z5117 u32 32)⟩,⟨⟨Z1160,Z7183,Z1160,Z1160⟩,(R u126 (R u78 Z2393 78) 126),Z3833,(R (R Z5326 u63 63) u91 91)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5542,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z7541,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,(R u117 Z2745 117),Z4484⟩,⟨⟨(R u68 Z590 68),(R Z5728 u56 56),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1937,(R u57 Z3013 57),(R (R Z4978 u63 63) u79 79)⟩,⟨⟨(R u4 Z989 4),Z7017,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2189,Z3594,Z5157⟩,⟨⟨Z1217,Z7243,Z1217,Z1217⟩,(R Z2448 u112 112),(R Z4068 u79 79),(R (R Z5351 u32 32) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5419 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1289,Z7338,Z1289,Z1289⟩,(R u121 (R u117 Z2551 117) 121),Z4274⟩,⟨⟨(R u4 Z351 4),(R Z5589 u32 32),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1657 u128 128),(R Z7695 u94 94),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u117 Z2834 117),Z4600⟩,⟨⟨Z707,(R Z5827 u63 63),Z707,Z707⟩,Z2018,(R (R Z3258 u125 125) u128 128),(R (R Z5020 u63 63) u79 79)⟩,⟨⟨(R u117 Z1064 117),Z7077,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R Z2291 u112 112) u124 124),Z3721,Z5224⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5453 u63 63) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1340 u94 94),Z7441,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2660,(R Z4348 u91 91)⟩,⟨⟨(R u65 Z430 65),(R (R Z5631 u32 32) u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1814,(R Z7746 u94 94),Z1814,Z1814⟩,(R Z2911 u128 128),(R Z4909 u79 79)⟩,⟨⟨(R u48 Z765 48),(R Z6843 u94 94),(R u48 Z765 48),(R u48 Z765 48)⟩,(R Z2078 u112 112),Z3413,Z5078⟩,⟨⟨(R Z1124 u94 94),Z7126,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2347 u125 125),Z3783,(R Z5276 u63 63)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5511 u32 32),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1445 u91 91) u124 124),(R Z7512 u94 94),(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩,(R u53 Z2727 53),(R Z4418 u63 63)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5686 u63 63),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u53 Z1879 53),Z7834,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u60 (R u57 Z2949 57) 60),(R (R Z4954 u79 79) u91 91)⟩,⟨⟨Z914,Z6941,Z914,Z914⟩,Z2131,Z3550,(R (R Z5126 u32 32) u63 63)⟩,⟨⟨Z1174,Z7197,Z1174,Z1174⟩,(R u48 Z2403 48),Z3840,Z5332⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5547 u56 56),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1567,Z7582,Z1567,Z1567⟩,(R (R u117 Z2752 117) u125 125),(R Z4510 u63 63)⟩,⟨⟨Z618,(R Z5757 u56 56),Z618,Z618⟩,Z1959,(R u121 Z3037 121),(R (R Z4982 u32 32) u79 79)⟩,⟨⟨(R u68 Z1006 68),Z7029,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2220,Z3620,(R Z5171 u63 63)⟩,⟨⟨Z1226,(R Z7255 u94 94),Z1226,Z1226⟩,(R u48 Z2459 48),(R Z4092 u79 79),(R Z5359 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5427 u56 56) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1296,Z7383,Z1296,Z1296⟩,Z2582,(R Z4310 u63 63)⟩,⟨⟨(R u68 Z367 68),(R (R Z5597 u32 32) u63 63),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u65 Z1698 65),Z7708,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2844 117),Z4628⟩,⟨⟨Z711,(R (R Z5859 u56 56) u63 63),Z711,Z711⟩,Z2025,(R Z3263 u125 125),(R (R Z5043 u56 56) u79 79)⟩,⟨⟨Z1070,Z7089,Z1070,Z1070⟩,Z2295,Z3737,Z5229⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5467 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1352,Z7469,Z1352,Z1352⟩,(R u60 Z2668 60),(R (R Z4366 u63 63) u91 91)⟩,⟨⟨Z456,Z5653,Z456,Z456⟩,⟨(R u4 Z1828 4),Z7783,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2930 121),(R (R Z4917 u56 56) u79 79)⟩,⟨⟨Z833,Z6890,Z833,Z833⟩,Z2083,Z3463,(R Z5094 u91 91)⟩,⟨⟨Z1129,(R Z7135 u94 94),Z1129,Z1129⟩,Z2353,Z3791,(R (R Z5309 u56 56) u63 63)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5523,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1470,Z7517,Z1470,Z1470⟩,(R u53 Z2732 53),(R (R Z4454 u32 32) u56 56)⟩,⟨⟨(R u4 Z560 4),(R (R Z5704 u56 56) u63 63),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u117 Z1905 117),Z7844,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2956 57),(R (R (R Z4962 u56 56) u79 79) u91 91)⟩,⟨⟨Z935,Z6962,Z935,Z935⟩,Z2151,Z3570,(R Z5134 u56 56)⟩,⟨⟨Z1179,Z7216,Z1179,Z1179⟩,(R u48 Z2410 48),Z3860,(R Z5340 u32 32)⟩⟩,⟨⟨⟨(R u78 Z268 78),Z5560,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1588,Z7598,Z1588,Z1588⟩,(R u53 Z2763 53),(R Z4540 u56 56)⟩,⟨⟨(R u78 Z679 78),(R Z5764 u56 56),(R u78 Z679 78),(R u78 Z679 78)⟩,Z1976,(R u64 (R u60 Z3070 60) 64),(R (R (R Z4987 u32 32) u56 56) u79 79)⟩,⟨⟨(R u68 Z1013 68),Z7042,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2237,Z3680,(R (R Z5189 u56 56) u63 63)⟩,⟨⟨Z1233,Z7278,Z1233,Z1233⟩,(R u64 (R u48 Z2466 48) 64),(R Z4132 u91 91),Z5374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5435 u32 32) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1305,Z7400,Z1305,Z1305⟩,Z2608,(R Z4322 u91 91)⟩,⟨⟨(R u68 Z378 68),(R Z5609 u32 32),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1729,Z7718,Z1729,Z1729⟩,Z2892,Z4676⟩,⟨⟨Z717,(R Z6549 u94 94),Z717,Z717⟩,Z2029,Z3341,Z5063⟩,⟨⟨Z1090,(R Z7097 u94 94),Z1090,Z1090⟩,Z2320,Z3756,(R (R Z5243 u32 32) u56 56)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5477 u56 56) u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1363,Z7476,Z1363,Z1363⟩,Z2699,Z4382⟩,⟨⟨Z482,Z5666,Z482,Z482⟩,⟨(R u68 Z1857 68),Z7808,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2936 121),(R Z4938 u79 79)⟩,⟨⟨(R u65 Z849 65),Z6915,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u57 Z2095 57),Z3501,Z5103⟩,⟨⟨Z1153,Z7164,Z1153,Z1153⟩,(R u126 Z2382 126),Z3806,(R Z5319 u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5531 u63 63),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7526 u94 94),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u117 Z2738 117),(R (R Z4468 u32 32) u63 63)⟩,⟨⟨(R u68 Z581 68),(R Z5716 u63 63),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1919,(R u121 Z2981 121),(R Z4971 u79 79)⟩,⟨⟨(R Z968 u91 91),Z6989,(R Z968 u91 91),(R Z968 u91 91)⟩,Z2173,Z3577,Z5149⟩,⟨⟨(R (R Z1208 u32 32) u56 56),Z7225,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,Z2419,Z3875,(R Z5344 u32 32)⟩⟩,⟨⟨⟨Z289,Z5572,Z289,Z289⟩,⟨(R (R Z1605 u79 79) u91 91),Z7603,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R u117 Z2783 117),Z4560⟩,⟨⟨(R u78 Z687 78),(R (R Z5785 u56 56) u63 63),(R u78 Z687 78),(R u78 Z687 78)⟩,Z2001,(R u57 (R u53 Z3123 53) 57),(R Z4996 u79 79)⟩,⟨⟨(R u53 Z1032 53),Z7048,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2241,Z3686,(R Z5207 u63 63)⟩,⟨⟨(R u57 Z1248 57),Z7290,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u64 (R u48 Z2473 48) 64),(R Z4186 u63 63),(R Z5381 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5404 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1280 121),Z7305,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 (R u53 Z2525 53) 57),(R Z4256 u91 91)⟩,⟨⟨(R Z333 u79 79),(R (R Z5583 u56 56) u63 63),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7689 u94 94),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u53 Z2819 53),(R Z4586 u63 63)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5810 u63 63),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,Z2008,(R u126 (R (R Z3209 u94 94) u125 125) 126),(R Z5013 u79 79)⟩,⟨⟨(R u117 Z1056 117),Z7071,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u60 (R u48 Z2254 48) 60),Z3713,(R (R Z5218 u56 56) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5445 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1336 u94 94),(R Z7434 u94 94),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2634,(R Z4334 u91 91)⟩,⟨⟨(R u65 Z415 65),(R Z5626 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1797,(R Z7733 u94 94),Z1797,Z1797⟩,(R Z2907 u128 128),(R (R Z4720 u56 56) u63 63)⟩,⟨⟨Z728,Z6824,Z728,Z728⟩,Z2062,Z3376,(R Z5073 u91 91)⟩,⟨⟨Z1114,Z7122,Z1114,Z1114⟩,(R Z2342 u125 125),Z3778,Z5269⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5498 u63 63) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1442 u91 91) u124 124),Z7490,(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩,(R Z2718 u124 124),Z4402⟩,⟨⟨Z514,(R Z5679 u63 63),Z514,Z514⟩,⟨(R u68 Z1864 68),Z7824,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R u121 Z2945 121) u125 125),(R Z4946 u79 79)⟩,⟨⟨Z899,Z6935,Z899,Z899⟩,(R u121 Z2125 121),Z3539,(R Z5119 u32 32)⟩,⟨⟨Z1161,Z7186,Z1161,Z1161⟩,(R u126 (R u78 Z2394 78) 126),Z3835,Z5328⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5543,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1553,Z7558,Z1553,Z1553⟩,(R u117 Z2747 117),Z4492⟩,⟨⟨(R u68 Z592 68),(R Z5731 u63 63),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1945,(R u57 Z3014 57),(R (R Z4979 u32 32) u79 79)⟩,⟨⟨(R u68 Z999 68),Z7019,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2210,Z3595,Z5159⟩,⟨⟨Z1221,Z7245,Z1221,Z1221⟩,(R (R Z2449 u79 79) u112 112),(R Z4076 u79 79),Z5353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5421 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1290,Z7348,Z1290,Z1290⟩,Z2560,Z4276⟩,⟨⟨(R u68 Z361 68),(R Z5590 u32 32),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1658 u94 94) u128 128),Z7699,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u117 Z2835 117),(R Z4608 u56 56)⟩,⟨⟨Z708,(R Z5831 u63 63),Z708,Z708⟩,Z2021,(R (R Z3259 u125 125) u128 128),(R Z5030 u79 79)⟩,⟨⟨(R u117 Z1065 117),Z7084,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R Z2292 u124 124),Z3722,Z5225⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5456 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1346,(R Z7447 u94 94),Z1346,Z1346⟩,Z2661,(R Z4350 u91 91)⟩,⟨⟨(R u65 Z431 65),(R (R Z5639 u32 32) u56 56),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1815,(R Z7754 u94 94),Z1815,Z1815⟩,(R u57 Z2921 57),(R Z4911 u79 79)⟩,⟨⟨(R u78 Z796 78),Z6850,(R u78 Z796 78),(R u78 Z796 78)⟩,(R Z2080 u112 112),Z3417,Z5080⟩,⟨⟨(R Z1126 u94 94),(R Z7128 u94 94),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2348,Z3786,Z5286⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5517 u32 32) u56 56),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1447,Z7513,Z1447,Z1447⟩,(R u53 Z2728 53),(R Z4430 u32 32)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5694 u56 56),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u53 Z1885 53),Z7835,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u60 (R u57 Z2950 57) 60),(R (R Z4956 u79 79) u91 91)⟩,⟨⟨Z915,Z6944,Z915,Z915⟩,Z2136,Z3563,Z5128⟩,⟨⟨Z1176,Z7200,Z1176,Z1176⟩,(R u48 Z2405 48),Z3854,Z5334⟩⟩,⟨⟨⟨Z228,(R Z5550 u63 63),Z228,Z228⟩,⟨Z1570,Z7583,Z1570,Z1570⟩,Z2753,(R Z4511 u63 63)⟩,⟨⟨(R u78 Z633 78),(R Z5760 u63 63),(R u78 Z633 78),(R u78 Z633 78)⟩,Z1970,(R u121 Z3039 121),(R (R Z4983 u32 32) u79 79)⟩,⟨⟨(R u68 Z1008 68),Z7031,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2222,Z3671,Z5178⟩,⟨⟨Z1228,Z7259,Z1228,Z1228⟩,(R u64 (R u48 Z2460 48) 64),(R Z4100 u79 79),(R Z5362 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5430 u63 63) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1299,Z7385,Z1299,Z1299⟩,Z2585,(R Z4314 u91 91)⟩,⟨⟨(R u68 Z372 68),(R Z5598 u32 32),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1712,Z7712,Z1712,Z1712⟩,(R u117 Z2846 117),Z4632⟩,⟨⟨Z712,Z6513,Z712,Z712⟩,Z2026,Z3321,(R (R Z5046 u63 63) u79 79)⟩,⟨⟨Z1076,Z7090,Z1076,Z1076⟩,Z2316,Z3738,(R Z5231 u56 56)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5469 u56 56) u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1355,Z7471,Z1355,Z1355⟩,(R u60 Z2680 60),(R (R Z4368 u63 63) u91 91)⟩,⟨⟨(R Z461 u14 14),(R Z5659 u56 56),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u68 Z1848 68),Z7785,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2932 121),(R Z4921 u79 79)⟩,⟨⟨(R u65 Z840 65),Z6906,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2086 57),Z3464,(R Z5096 u91 91)⟩,⟨⟨Z1134,Z7140,Z1134,Z1134⟩,(R u48 Z2359 48),Z3792,(R Z5313 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5526,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1472,(R Z7522 u94 94),Z1472,Z1472⟩,(R u53 Z2735 53),(R (R Z4455 u32 32) u56 56)⟩,⟨⟨(R u68 Z574 68),Z5709,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u117 Z1911 117),Z7846,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 (R u121 Z2977 121) 126),(R (R (R Z4965 u63 63) u79 79) u91 91)⟩,⟨⟨Z942,Z6968,Z942,Z942⟩,Z2154,Z3572,(R Z5137 u63 63)⟩,⟨⟨Z1180,(R Z7217 u94 94),Z1180,Z1180⟩,Z2412,Z3861,(R Z5341 u32 32)⟩⟩,⟨⟨⟨(R u78 Z274 78),Z5561,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1594,Z7599,Z1594,Z1594⟩,(R u117 Z2780 117),(R Z4552 u63 63)⟩,⟨⟨(R u78 Z680 78),(R Z5767 u63 63),(R u78 Z680 78),(R u78 Z680 78)⟩,Z1977,(R u64 (R u60 Z3071 60) 64),(R (R (R Z4990 u32 32) u63 63) u79 79)⟩,⟨⟨(R u68 Z1015 68),(R Z7043 u94 94),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2238,Z3682,Z5194⟩,⟨⟨Z1235,Z7283,Z1235,Z1235⟩,(R u64 (R u48 Z2468 48) 64),Z4150,Z5376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5437 u32 32) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1308,(R Z7401 u94 94),Z1308,Z1308⟩,Z2611,(R Z4324 u91 91)⟩,⟨⟨(R u68 Z379 68),(R Z5611 u32 32),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1760,Z7723,Z1760,Z1760⟩,Z2897,(R Z4690 u63 63)⟩,⟨⟨Z718,Z6647,Z718,Z718⟩,Z2030,Z3352,Z5065⟩,⟨⟨Z1093,Z7098,Z1093,Z1093⟩,Z2321,Z3762,(R (R Z5246 u32 32) u63 63)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5482 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1364,Z7479,Z1364,Z1364⟩,(R Z2713 u124 124),Z4386⟩,⟨⟨Z490,Z5667,Z490,Z490⟩,⟨(R u68 Z1859 68),Z7810,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2937 121),(R (R Z4939 u32 32) u79 79)⟩,⟨⟨Z859,Z6921,Z859,Z859⟩,(R u121 Z2112 121),Z3530,Z5105⟩,⟨⟨Z1154,Z7165,Z1154,Z1154⟩,(R u78 Z2383 78),Z3808,(R Z5321 u91 91)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5532,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7527 u94 94),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u117 Z2740 117),Z4473⟩,⟨⟨(R u68 Z586 68),(R Z5721 u56 56),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1924,(R u60 (R u57 Z3001 57) 60),(R Z4973 u79 79)⟩,⟨⟨(R u4 Z973 4),Z6990,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2184,Z3589,Z5151⟩,⟨⟨Z1210,(R Z7238 u94 94),Z1210,Z1210⟩,Z2439,Z3881,(R Z5346 u32 32)⟩⟩,⟨⟨⟨Z301,(R Z5573 u56 56),Z301,Z301⟩,⟨Z1637,Z7607,Z1637,Z1637⟩,(R u126 (R u117 Z2784 117) 126),Z4566⟩,⟨⟨(R u78 Z691 78),Z5790,(R u78 Z691 78),(R u78 Z691 78)⟩,Z2002,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z4998 u56 56) u79 79)⟩,⟨⟨(R u53 Z1038 53),Z7051,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2242,Z3707,(R Z5210 u91 91)⟩,⟨⟨(R u121 Z1268 121),Z7296,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u64 (R u48 Z2474 48) 64),Z4200,Z5382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5407 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1282 u91 91),Z7315,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u121 (R u117 Z2538 117) 121),Z4258⟩,⟨⟨(R u4 Z335 4),(R Z5587 u32 32),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7691 u94 94),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u53 Z2822 53),(R Z4587 u63 63)⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5813 u56 56) u63 63),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,Z2012,Z3256,(R Z5015 u79 79)⟩,⟨⟨(R u117 Z1058 117),(R Z7072 u94 94),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R Z2289 u112 112) u124 124),Z3718,(R (R Z5221 u63 63) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5446 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1337 u94 94),Z7438,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2635,(R Z4338 u91 91)⟩,⟨⟨(R u65 Z424 65),(R Z5627 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1799,(R Z7735 u94 94),Z1799,Z1799⟩,(R Z2909 u128 128),(R Z4907 u79 79)⟩,⟨⟨Z729,Z6830,Z729,Z729⟩,Z2066,Z3378,Z5074⟩,⟨⟨Z1118,Z7123,Z1118,Z1118⟩,(R Z2344 u125 125),Z3780,Z5271⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5499 u56 56) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1443 u91 91) u124 124),(R Z7491 u94 94),(R (R Z1443 u91 91) u124 124),(R (R Z1443 u91 91) u124 124)⟩,(R u53 Z2725 53),(R Z4406 u56 56)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5681,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1871,Z7825,Z1871,Z1871⟩,Z2946,(R (R Z4948 u56 56) u79 79)⟩,⟨⟨Z911,Z6939,Z911,Z911⟩,(R u121 Z2126 121),Z3540,(R Z5121 u32 32)⟩,⟨⟨Z1163,Z7191,Z1163,Z1163⟩,Z2401,Z3837,Z5329⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5545,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1564,(R Z7578 u94 94),Z1564,Z1564⟩,(R u117 Z2748 117),Z4496⟩,⟨⟨Z599,(R Z5742 u63 63),Z599,Z599⟩,Z1948,(R u57 Z3015 57),(R (R Z4980 u32 32) u79 79)⟩,⟨⟨(R u68 Z1002 68),Z7025,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2212,Z3596,(R Z5161 u56 56)⟩,⟨⟨Z1223,(R Z7248 u94 94),Z1223,Z1223⟩,(R (R Z2450 u79 79) u112 112),(R Z4082 u79 79),Z5355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5423 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1291,Z7364,Z1291,Z1291⟩,Z2576,Z4292⟩,⟨⟨(R u68 Z365 68),(R Z5592 u32 32),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u1 Z1663 1),Z7700,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2836 117),(R Z4620 u63 63)⟩,⟨⟨Z709,(R (R Z5834 u56 56) u63 63),Z709,Z709⟩,Z2023,(R (R Z3260 u125 125) u128 128),(R (R Z5035 u63 63) u79 79)⟩,⟨⟨(R u117 Z1067 117),(R Z7085 u94 94),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R Z2293 u112 112) u124 124),Z3733,Z5226⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5460 u56 56) u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1347,(R Z7448 u94 94),Z1347,Z1347⟩,Z2665,(R (R Z4354 u56 56) u91 91)⟩,⟨⟨Z440,(R (R Z5642 u32 32) u63 63),Z440,Z440⟩,⟨Z1816,Z7770,Z1816,Z1816⟩,(R u57 Z2928 57),(R Z4913 u79 79)⟩,⟨⟨(R u78 Z798 78),Z6851,(R u78 Z798 78),(R u78 Z798 78)⟩,(R Z2081 u112 112),Z3424,(R Z5088 u91 91)⟩,⟨⟨(R Z1127 u94 94),(R Z7131 u94 94),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u48 Z2349 48),Z3787,(R Z5288 u56 56)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5520 u32 32) u63 63),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1450,Z7514,Z1450,Z1450⟩,(R u53 Z2729 53),(R Z4432 u32 32)⟩,⟨⟨(R u4 Z548 4),(R Z5697 u63 63),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u53 Z1891 53),Z7838,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2954 57),(R (R Z4958 u79 79) u91 91)⟩,⟨⟨Z916,Z6948,Z916,Z916⟩,Z2147,Z3566,Z5130⟩,⟨⟨Z1177,Z7204,Z1177,Z1177⟩,(R u48 Z2406 48),Z3858,(R Z5336 u56 56)⟩⟩,⟨⟨⟨(R Z249 u14 14),Z5554,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1581,(R Z7588 u94 94),Z1581,Z1581⟩,(R u53 Z2759 53),(R Z4512 u63 63)⟩,⟨⟨(R u78 Z635 78),Z5762,(R u78 Z635 78),(R u78 Z635 78)⟩,Z1972,(R u60 Z3061 60),(R (R Z4985 u32 32) u79 79)⟩,⟨⟨(R u68 Z1010 68),Z7034,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2233,Z3675,(R Z5179 u56 56)⟩,⟨⟨Z1229,Z7260,Z1229,Z1229⟩,(R u64 (R u48 Z2462 48) 64),(R (R Z4108 u56 56) u79 79),Z5363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5431 u32 32) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1300,Z7390,Z1300,Z1300⟩,Z2601,(R Z4316 u91 91)⟩,⟨⟨(R u68 Z373 68),(R (R Z5604 u32 32) u56 56),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1720,Z7713,Z1720,Z1720⟩,(R u117 Z2847 117),(R Z4636 u56 56)⟩,⟨⟨Z714,Z6517,Z714,Z714⟩,Z2027,Z3337,(R (R (R Z5053 u56 56) u63 63) u79 79)⟩,⟨⟨Z1087,Z7093,Z1087,Z1087⟩,Z2318,Z3739,(R Z5234 u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5472 u63 63) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1358,Z7474,Z1358,Z1358⟩,Z2693,(R Z4370 u32 32)⟩,⟨⟨(R Z462 u14 14),(R Z5662 u63 63),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u68 Z1851 68),Z7789,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2933 121),(R (R Z4933 u56 56) u79 79)⟩,⟨⟨(R u65 Z843 65),Z6911,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2089 57),Z3477,(R (R Z5098 u56 56) u91 91)⟩,⟨⟨Z1146,Z7143,Z1146,Z1146⟩,(R u126 Z2380 126),Z3801,(R Z5315 u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5527,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1473,(R Z7523 u94 94),Z1473,Z1473⟩,(R u53 Z2736 53),(R (R Z4456 u32 32) u56 56)⟩,⟨⟨(R u68 Z577 68),Z5711,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u117 Z1914 117),(R u126 (R u121 Z2978 121) 126),(R Z4967 u79 79)⟩,⟨⟨(R Z964 u91 91),(R Z6982 u94 94),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2157,Z3574,Z5140⟩,⟨⟨Z1181,Z7221,Z1181,Z1181⟩,Z2414,Z3863,(R Z5342 u32 32)⟩⟩,⟨⟨⟨Z277,(R Z5562 u56 56),Z277,Z277⟩,⟨(R (R Z1600 u79 79) u91 91),Z7600,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,(R u126 (R u117 Z2781 117) 126),Z4554⟩,⟨⟨(R u78 Z682 78),(R Z5778 u63 63),(R u78 Z682 78),(R u78 Z682 78)⟩,Z1984,(R u60 Z3076 60),(R Z4992 u79 79)⟩,⟨⟨(R u68 Z1016 68),Z7044,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2239,Z3683,Z5198⟩,⟨⟨(R u57 Z1239 57),Z7284,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u64 (R u48 Z2470 48) 64),Z4165,Z5377⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5439 u32 32) u56 56) u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1310,Z7412,Z1310,Z1310⟩,Z2613,(R Z4326 u91 91)⟩,⟨⟨(R u1 Z389 1),(R (R Z5613 u32 32) u56 56),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1764,Z7724,Z1764,Z1764⟩,Z2898,(R Z4692 u63 63)⟩,⟨⟨Z719,Z6737,Z719,Z719⟩,(R u48 Z2032 48),Z3353,Z5067⟩,⟨⟨Z1098,(R Z7118 u94 94),Z1098,Z1098⟩,Z2325,Z3763,Z5248⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5484 u56 56) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1367,Z7480,Z1367,Z1367⟩,(R Z2714 u124 124),Z4390⟩,⟨⟨Z493,(R Z5668 u56 56),Z493,Z493⟩,⟨(R u68 Z1860 68),Z7818,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2938 121),(R Z4940 u79 79)⟩,⟨⟨Z864,Z6926,Z864,Z864⟩,(R u121 Z2115 121),Z3531,Z5107⟩,⟨⟨Z1155,Z7177,Z1155,Z1155⟩,(R u126 (R u78 Z2384 78) 126),Z3823,(R Z5322 u91 91)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5537,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7533,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u117 Z2741 117),Z4475⟩,⟨⟨(R u68 Z587 68),(R Z5724 u63 63),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1925,(R u60 (R u57 Z3002 57) 60),(R Z4974 u79 79)⟩,⟨⟨(R u4 Z976 4),Z7004,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2187,Z3591,(R Z5153 u56 56)⟩,⟨⟨Z1212,Z7239,Z1212,Z1212⟩,Z2441,(R (R Z4062 u79 79) u91 91),(R Z5347 u32 32)⟩⟩,⟨⟨⟨(R Z328 u79 79),(R Z5576 u63 63),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1638,Z7623,Z1638,Z1638⟩,(R u126 (R u117 Z2787 117) 126),Z4568⟩,⟨⟨(R u78 Z693 78),(R Z5792 u56 56),(R u78 Z693 78),(R u78 Z693 78)⟩,Z2003,(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R Z5001 u63 63) u79 79)⟩,⟨⟨(R u53 Z1041 53),Z7055,(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R u48 Z2243 48),Z3708,(R Z5212 u91 91)⟩,⟨⟨(R u121 Z1270 121),Z7301,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u48 Z2476 48),Z4216,(R Z5389 u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15819 ok15819)
