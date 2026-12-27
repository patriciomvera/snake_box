import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s38289 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8121032761) (lf 7231862348601457147924) (lf 90117)) (node (lf 10671546511) (lf 1144013269854748679) (lf 7969876248729490063420) (lf 10671546511)) (node (lf 833265998702641304) (lf 117660227125306) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564384981) (lf 1022420480512458788) (lf 14564384981) (lf 14564384981))) (node (node (lf 1646745) (lf 3277077) (lf 7305658333195195957270) (lf 1646745)) (node (lf 3288670247) (lf 1144052852743716988) (lf 3288670247) (lf 3288670247)) (node (lf 13624713411) (lf 138553766936676) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1044953867785887832) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3162431) (lf 828747000005984282) (lf 1543675923)) (node (lf 8707655931444491223180) (lf 8855464062964560855070) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107553867) (lf 1080980466855444564) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 8560117989505461846028) (lf 1958115) (lf 1958115))) (node (node (lf 12416458905) (lf 3457383) (lf 6936804524210208047140) (lf 12416458905)) (node (lf 101716973740181) (lf 9371783757939645825076) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107586579) (lf 1022408384810631188) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 6789140487533087719438) (lf 974947) (lf 974947)))) (node (node (node (lf 1335431) (lf 8389369917) (lf 8560081965106489327636) (lf 1335431)) (node (lf 1335331) (lf 14362402902) (lf 891820484533469252) (lf 1335331)) (node (lf 94905178115550791936065562) (lf 8043735281518988918842) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398294605) (lf 1022420481317765168) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 13624369291) (lf 3293473) (lf 7969822184643240591382) (lf 13624369291)) (node (lf 12416589993) (lf 100066161770526) (lf 12416589993) (lf 12416589993)) (node (lf 117111747289283) (lf 7896161338824648720460) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 6051198665889813790732) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7748434236364146507923) (lf 3457357) (lf 6493992592248802672672) (lf 7748434236364146507923)) (node (lf 16040583311) (lf 8043600165833586163756) (lf 16040583311) (lf 16040583311)) (node (lf 59929625501773) (lf 9298240002412830916708) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315693645) (lf 76971988615180) (lf 7315693645) (lf 7315693645))) (node (node (lf 14698373275) (lf 3391859) (lf 6936804525309719674918) (lf 14698373275)) (node (lf 1499191) (lf 927840487338524724) (lf 1499191) (lf 1499191)) (node (lf 64327672078421) (lf 1022413882503069718) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056419) (lf 828740402936217614) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1613957) (lf 8523849841) (lf 7969876226739257507860) (lf 1613957)) (node (lf 55528894341157) (lf 16912449543) (lf 1044953867785830488) (lf 55528894341157)) (node (lf 68723570860085) (lf 116562057658446) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114554583) (lf 855787289937690684) (lf 17114554583) (lf 17114554583))) (node (node (lf 1171471) (lf 3440941) (lf 882787995705966614) (lf 1171471)) (node (lf 12550758563) (lf 112160789856286) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821732469624815622) (lf 9298185946023162839116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 7305586270103599759372) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 47830836387863) (lf 3473749) (lf 6936804522011184791584) (lf 47830836387863)) (node (lf 16174686377) (lf 11543707692) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 1022405085738827788) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 5903633721598635327502) (lf 7584211047) (lf 7584211047))) (node (node (lf 103364831690892) (lf 3441021) (lf 8560172052492199690288) (lf 103364831690892)) (node (lf 105015777091751) (lf 102266795671606) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098997070630109380) (lf 1022408385213284378) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7852564533) (lf 8560262105793049591822) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 335897) (lf 3293449) (lf 6051252714582900473878) (lf 335897)) (node (lf 8412526040113757855876) (lf 963886877550231636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216705591) (lf 119861129461846) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 1044959920871243838) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473615) (lf 3178809) (lf 720660608948895770) (lf 3288473615)) (node (lf 103915728511147) (lf 9298077834343338311710) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436416069) (lf 981897976518230094) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 8560009903114404757516) (lf 893027) (lf 893027))) (node (node (lf 2214797335) (lf 3440987) (lf 8560145022098342395936) (lf 2214797335)) (node (lf 12550824099) (lf 8855473077860397006892) (lf 12550824099) (lf 12550824099)) (node (lf 62127843418185) (lf 1022407284896333838) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 6936669404126758780942) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10551816850382935736334) (lf 1035914784774340638) (lf 855785090444673080) (lf 10551816850382935736334)) (node (lf 9076653869361651826838) (lf 927841586850152502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577667287) (lf 1022418281220735008) (lf 16577667287) (lf 16577667287)) (node (lf 7986798679) (lf 7231817312605183361044) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 548871) (lf 1024123) (lf 6789149498030877360148) (lf 548871)) (node (lf 1318945) (lf 918834388602028086) (lf 103360267681852) (lf 1318945)) (node (lf 34638710399027) (lf 131953878499386) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368537) (lf 90166598008868) (lf 14564368537) (lf 14564368537))) (node (node (lf 1006739467) (lf 3211543) (lf 6789194535126662774806) (lf 1006739467)) (node (lf 3825541157) (lf 7527046288075924013086) (lf 3825541157) (lf 3825541157)) (node (lf 14161633475) (lf 138553901154406) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 5534662810227242549260) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812127763) (lf 3195205) (lf 855768597770256410) (lf 1812127763)) (node (lf 11879669927) (lf 9372026940224896368670) (lf 11879669927) (lf 11879669927)) (node (lf 14698520779) (lf 8855464093750886432854) (lf 14698520779) (lf 14698520779)) (node (lf 1859787) (lf 846753701934104588) (lf 1859787) (lf 1859787))) (node (node (lf 50029859659787) (lf 3228009) (lf 846766895268331556) (lf 50029859659787)) (node (lf 103916265447573) (lf 117659824472116) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 846758100450377748) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 6789149494732342476814) (lf 811059) (lf 811059)))) (node (node (node (lf 1597579) (lf 139105000128700) (lf 7969822183543728963604) (lf 1597579)) (node (lf 87650737709102135901454371) (lf 15301640199) (lf 1044942872669454404) (lf 87650737709102135901454371)) (node (lf 105016045559963) (lf 9298140900131284402234) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567320846287667276) (lf 124806381666352) (lf 1567320846287667276) (lf 1567320846287667276))) (node (node (lf 9887797105876965343236) (lf 3178789) (lf 7231970436092025864214) (lf 9887797105876965343236)) (node (lf 1400875) (lf 8043600158137004769310) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 954875279242330188) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 666609716033650700) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10182836929063844724740) (lf 3440975) (lf 8560027928508030550048) (lf 10182836929063844724740)) (node (lf 1071961176731369614) (lf 102266124582956) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 59929625468941) (lf 9298240003512342544486) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315497005) (lf 5682263785514463297550) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805797013) (lf 3539315) (lf 7010609516003201613862) (lf 10805797013)) (node (lf 65425170178103) (lf 8412670159695316156468) (lf 65425170178103) (lf 65425170178103)) (node (lf 51132995510293) (lf 1130506870629826582) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859763) (lf 846754801445732366) (lf 1859763) (lf 1859763)))) (node (node (node (lf 319495) (lf 3162371) (lf 1044916484390387732) (lf 319495)) (node (lf 99517145063587) (lf 17046683655) (lf 99517145063587) (lf 99517145063587)) (node (lf 1423205656064065580) (lf 131955220676686) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1777825) (lf 1022425979681292348) (lf 1777825) (lf 1777825))) (node (node (lf 9961593089371192508422) (lf 3244337) (lf 891795194960723990) (lf 9961593089371192508422)) (node (lf 33538124898317) (lf 119857371365406) (lf 33538124898317) (lf 33538124898317)) (node (lf 127008023044291) (lf 9371981929517390020684) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608659625) (lf 8559964867118130970636) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 84023517546404981246148614) (lf 3424599) (lf 7969822190140798730272) (lf 84023517546404981246148614)) (node (lf 1080961228892078224) (lf 9371864818334892130348) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12322920481182758551566) (lf 1022421578413490188) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927759) (lf 6789077437138304417806) (lf 7449927759) (lf 7449927759))) (node (node (lf 18144022454295) (lf 3383707) (lf 96763197915184) (lf 18144022454295)) (node (lf 135802102669479) (lf 113261912113206) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 1022420479841370138) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549813) (lf 6493929535256949604372) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1187975) (lf 3244301) (lf 6936696430122569564182) (lf 1187975)) (node (lf 10847144904496058220550) (lf 1026938371845161046) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1432213954964668446) (lf 14362280022) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 130307766132933) (lf 1022435875822960708) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5435957261) (lf 3309881) (lf 8560036932408750424090) (lf 5435957261)) (node (lf 103915728511141) (lf 8412643126002923978782) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047094345) (lf 9298194954321929224270) (lf 7047094345) (lf 7047094345)) (node (lf 1007727) (lf 8560027917512914272268) (lf 1007727) (lf 1007727))) (node (node (lf 3825410069) (lf 3277149) (lf 8560172043696106668064) (lf 3825410069)) (node (lf 31339638579221) (lf 9372026947921477763116) (lf 31339638579221) (lf 31339638579221)) (node (lf 101553901283135817486237712) (lf 846754801915494414) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 693632413309550606) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88521357582479) (lf 11543830572) (lf 882806688208945208) (lf 88521357582479)) (node (lf 31339772813337) (lf 9298122883533751631926) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415255) (lf 1022421579755667488) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 6051252713483388846100) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 548883) (lf 2072827) (lf 8560036929110215540756) (lf 548883)) (node (lf 158331889238032) (lf 963872583764852794) (lf 1044938474623041596) (lf 158331889238032)) (node (lf 33539064487963) (lf 9298077849736501100602) (lf 33539064487963) (lf 33539064487963)) (node (lf 12765696388745191374922) (lf 846767996055027750) (lf 12765696388745191374922) (lf 12765696388745191374922))) (node (node (lf 9597722763) (lf 3326231) (lf 792716003158392854) (lf 9597722763)) (node (lf 7046897705) (lf 8855211861385427648542) (lf 7046897705) (lf 7046897705)) (node (lf 55530505183301) (lf 139654083887216) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777063) (lf 6789041407241773760524) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403094675) (lf 3342661) (lf 882790195534528538) (lf 10403094675)) (node (lf 11879637135) (lf 6715425585324827770924) (lf 11879637135) (lf 11879637135)) (node (lf 13893197963) (lf 9372081014206750490710) (lf 13893197963) (lf 13893197963)) (node (lf 1663147) (lf 7305793435686459179020) (lf 1663147) (lf 1663147))) (node (node (lf 10404224882845061103626) (lf 3359083) (lf 882795693092667428) (lf 10404224882845061103626)) (node (lf 134702591025301) (lf 131953475846196) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569923) (lf 124804502519828) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 792711605111881742) (lf 2056437) (lf 2056437)))) (node (node (node (lf 7158066364012550996100) (lf 8523800639) (lf 7231970434992514236436) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 16107044871) (lf 108857825820742) (lf 12013854883)) (node (lf 105015911211163) (lf 116561923440716) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794207) (lf 1130506872911527992) (lf 1794207) (lf 1794207))) (node (node (lf 9731940491) (lf 3309861) (lf 846759199492243478) (lf 9731940491)) (node (lf 3959775243) (lf 102265185058846) (lf 3959775243) (lf 3959775243)) (node (lf 8412670170696942895236) (lf 8412697194487219961932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243881) (lf 5903633720499123699724) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10182981059645284720644) (lf 3211601) (lf 747685505248051232) (lf 10182981059645284720644)) (node (lf 62125695672361) (lf 112161729380396) (lf 62125695672361) (lf 62125695672361)) (node (lf 112713566560397) (lf 9372081023002843512934) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 6789068429939049660430) (lf 16175177901) (lf 16175177901))) (node (node (lf 12684845205) (lf 3424633) (lf 1044926379995037734) (lf 12684845205)) (node (lf 65425170161703) (lf 8855401024664405458996) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726248130400518164) (lf 124804636737558) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389599349) (lf 7305793436785970806798) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1368199) (lf 3293443) (lf 6493947550754970746902) (lf 1368199)) (node (lf 99517413531813) (lf 1035940073541779532) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685107373) (lf 117661971955796) (lf 12685107373) (lf 12685107373)) (node (lf 811075) (lf 1022435875286089788) (lf 811075) (lf 811075))) (node (node (lf 10671497359) (lf 3391797) (lf 972859989058846742) (lf 10671497359)) (node (lf 33538124849165) (lf 10604183582) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466154191170060422) (lf 1135019264605880396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388457) (lf 693631313797922828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 118209782210711) (lf 3178841) (lf 7231970441589584003104) (lf 118209782210711)) (node (lf 3959873587) (lf 927836089292013612) (lf 3959873587) (lf 3959873587)) (node (lf 13893165199) (lf 124803965648908) (lf 13893165199) (lf 13893165199)) (node (lf 16175194319) (lf 7305586271203111387150) (lf 16175194319) (lf 16175194319))) (node (node (lf 34636831121431) (lf 3506559) (lf 7231970454783723536440) (lf 34636831121431)) (node (lf 100617327796375) (lf 125356540198966) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104419557713788998) (lf 1022435873004388378) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1135041811574325428) (lf 7231799298206673846292) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1187973) (lf 3162383) (lf 720658409925640214) (lf 1187973)) (node (lf 127005875314855) (lf 1035947770123173978) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819325087) (lf 126458467762266) (lf 12819325087) (lf 12819325087)) (node (lf 128108474179749) (lf 124807857963078) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9731956877) (lf 3440955) (lf 7969786158045244817434) (lf 9731956877)) (node (lf 130304812916909) (lf 8043735266125826129950) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012103) (lf 963886876543598676) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 7969786150348663422988) (lf 811051) (lf 811051))) (node (node (lf 5973155865) (lf 3375461) (lf 1044923081460154400) (lf 5973155865)) (node (lf 33538930286613) (lf 100067638165556) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 124804099866638) (lf 1728595) (lf 1728595)) (node (lf 132507124990184) (lf 6493974567954688507918) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10805829775) (lf 12080021511) (lf 8560181064089500958776) (lf 10805829775)) (node (lf 94300641405253634983526424) (lf 9371981917422762115126) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804116066455) (lf 1022435873407041568) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 6936696429023057936404) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1335429) (lf 2072701) (lf 7305703368091958116372) (lf 1335429)) (node (lf 10805829777) (lf 13691297868) (lf 1044939574134571070) (lf 10805829777)) (node (lf 32439015923739) (lf 8412643141396086767674) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696388194831515674) (lf 1022435873809694758) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 10403045515) (lf 3178785) (lf 6936804516513626652694) (lf 10403045515)) (node (lf 15637749927) (lf 7527082316872943042590) (lf 15637749927) (lf 15637749927)) (node (lf 97926681079912863791333380) (lf 8486430127586663841868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 8559928838321111941132) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013723795) (lf 3260743) (lf 84668570009626) (lf 12013723795)) (node (lf 16040468623) (lf 7822230229749414133804) (lf 16040468623) (lf 16040468623)) (node (lf 1679437) (lf 8855473108646722584676) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 8560172032700990390284) (lf 8389533805) (lf 8389533805))) (node (node (lf 12550627475) (lf 3506539) (lf 1044925280483508260) (lf 12550627475)) (node (lf 9002857885867424759956) (lf 9371864822732938641460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51133264076883) (lf 1130531059751780372) (lf 51133264076883) (lf 51133264076883)) (node (lf 2056439) (lf 6936804512115580141582) (lf 2056439) (lf 2056439)))) (node (node (node (lf 565253) (lf 17114783935) (lf 8560136008302017871892) (lf 565253)) (node (lf 29140078338083) (lf 983047) (lf 1044943972181180486) (lf 29140078338083)) (node (lf 9224218816401005428890) (lf 131955086458956) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2089167) (lf 101161714286648) (lf 2089167) (lf 2089167))) (node (node (lf 11611021453) (lf 3227943) (lf 7969849206241004863510) (lf 11611021453)) (node (lf 11611234443) (lf 7896044219945569435678) (lf 11611234443) (lf 11611234443)) (node (lf 56630687899719) (lf 9371927886321861476428) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 6789077436038792790028) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295441557) (lf 3342673) (lf 7231916398394055458848) (lf 14295441557)) (node (lf 1369155862660448272) (lf 119858310889516) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1062962225558880396) (lf 138001326563388) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980484301) (lf 666610815545278478) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684894349) (lf 3219847) (lf 8560136023695180660784) (lf 12684894349)) (node (lf 93696104730989123407757334) (lf 1035926878395613236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771141) (lf 1044959918186889238) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566565) (lf 8560181040999756775438) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 204805) (lf 3178761) (lf 7231817313704694988822) (lf 204805)) (node (lf 6641602578041397330052) (lf 1144026463994478599) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091053) (lf 131955623329876) (lf 16980091053) (lf 16980091053)) (node (lf 1859779) (lf 1044959920737026108) (lf 1859779) (lf 1859779))) (node (node (lf 7600770206283894702214) (lf 3408183) (lf 6936696432321592819738) (lf 7600770206283894702214)) (node (lf 90673421238059478307651596) (lf 7822338308443889827870) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 954876378753957966) (lf 4899528773) (lf 4899528773)) (node (lf 1049465172316979368) (lf 6789122472035066576908) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7896026205551489900678) (lf 3293529) (lf 8560136014899087638560) (lf 7896026205551489900678)) (node (lf 12148170899) (lf 963864886311043116) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 1022398488803180558) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958119) (lf 8559964868217642598414) (lf 1958119) (lf 1958119))) (node (node (lf 34636696870927) (lf 10604306462) (lf 846777891189915704) (lf 34636696870927)) (node (lf 7010591510958326464662) (lf 138550679928886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384979) (lf 1022407286104293408) (lf 14564384979) (lf 14564384979)) (node (lf 8121147447) (lf 8559964871516177481748) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1253521) (lf 3326223) (lf 738672808435154966) (lf 1253521)) (node (lf 15503646887) (lf 125353252028516) (lf 15503646887) (lf 15503646887)) (node (lf 17114325151) (lf 139652607492186) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041039229092) (lf 124809065988176) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11879456909) (lf 3195197) (lf 7010591495007622332442) (lf 11879456909)) (node (lf 130303739076749) (lf 963857189729648670) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258756) (lf 8855464092651374805076) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941731) (lf 7010591487311040937996) (lf 1941731) (lf 1941731))) (node (node (lf 14563877015) (lf 3506533) (lf 6789194542823244169252) (lf 14563877015)) (node (lf 93091568025198314593337364) (lf 7600896326860307644468) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 1022399588717477908) (lf 6107619411) (lf 6107619411)) (node (lf 132507124957360) (lf 7231844330904412749838) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 105014032031887) (lf 1035926879268028468) (lf 1044936275599786040) (lf 105014032031887)) (node (lf 101717107974297) (lf 9372080996614564446262) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426865689) (lf 1044959918857977888) (lf 66526426865689) (lf 66526426865689)) (node (lf 66528440295513) (lf 720657310414012436) (lf 66528440295513) (lf 66528440295513)))))) (node (node (node (node (node (lf 286725) (lf 8120901689) (lf 738671708118220820) (lf 286725)) (node (lf 12819095703) (lf 837769595174993974) (lf 882808887232200764) (lf 12819095703)) (node (lf 101717040758936) (lf 119859250413626) (lf 101717040758936) (lf 101717040758936)) (node (lf 14564384969) (lf 1022424878559035428) (lf 14564384969) (lf 14564384969))) (node (node (lf 1646761) (lf 3293461) (lf 747680006884605974) (lf 1646761)) (node (lf 3825541159) (lf 1144052852273938439) (lf 3825541159) (lf 3825541159)) (node (lf 14161584323) (lf 139653278580836) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 1044959922616074328) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812111379) (lf 3350935) (lf 8560117997202043240474) (lf 1812111379)) (node (lf 8707709976289488486540) (lf 1026907584512950302) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107521035) (lf 1135023662652391508) (lf 6107521035) (lf 6107521035)) (node (lf 2056431) (lf 7231970430594467725324) (lf 2056431) (lf 2056431))) (node (node (lf 14563942553) (lf 3506535) (lf 7231952429390097743908) (lf 14563942553)) (node (lf 103915996995749) (lf 112162266251316) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430150867) (lf 1022413882368851988) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 6936714440123032567822) (lf 974931) (lf 974931)))) (node (node (node (lf 1597575) (lf 114852565098911132447113276) (lf 6936804515414115024916) (lf 1597575)) (node (lf 2617548835) (lf 14630821978) (lf 8560181070686570725444) (lf 2617548835)) (node (lf 94905178124557991190806554) (lf 954865383637680186) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605909) (lf 1022424879364341808) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 7453250302387237781643) (lf 3326241) (lf 828744800982728726) (lf 7453250302387237781643)) (node (lf 15637815465) (lf 7527091324072197799966) (lf 15637815465) (lf 15637815465)) (node (lf 125907840311491) (lf 8412670172889455689804) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 6493920523659648335884) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3490125) (lf 6789140497428692369440) (lf 1220629)) (node (lf 855780697633505422) (lf 819749698234925100) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 51132727140365) (lf 1135032458745413732) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693613) (lf 1044912086343876620) (lf 7315693613) (lf 7315693613))) (node (node (lf 102815008776339) (lf 3424627) (lf 828753596270444582) (lf 102815008776339)) (node (lf 31339772796951) (lf 9298086853637220974644) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133264076821) (lf 828744801452490774) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056403) (lf 8560117990604973473806) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1105927) (lf 8523817073) (lf 882786896999645204) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 16912539772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570860077) (lf 117661569302606) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114554575) (lf 882808887701962812) (lf 17114554575) (lf 17114554575))) (node (node (lf 43432789811215) (lf 3457325) (lf 7969876227838769135638) (lf 43432789811215)) (node (lf 12550758539) (lf 113260301500446) (lf 12550758539) (lf 12550758539)) (node (lf 127007486189767) (lf 8855473095452583051340) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807751456828358694338600) (lf 675616915288408076) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 47832447049751) (lf 3490133) (lf 7010591498306157215776) (lf 47832447049751)) (node (lf 16174686353) (lf 138550008840236) (lf 16174686353) (lf 16174686353)) (node (lf 44535523139655) (lf 1022413881831981068) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523751535) (lf 6051207674188580175886) (lf 8523751535) (lf 8523751535))) (node (node (lf 103364428988556) (lf 3473789) (lf 891809488611885104) (lf 103364428988556)) (node (lf 105015777091735) (lf 837769594302578742) (lf 105015777091735) (lf 105015777091735)) (node (lf 972894631594852500) (lf 1022413882771505178) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7852433461) (lf 1044913185855602702) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 598041) (lf 3326217) (lf 6125039690877872898070) (lf 598041)) (node (lf 1368103) (lf 1144030862511161428) (lf 1368103) (lf 1368103)) (node (lf 69823216705567) (lf 125358687682646) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280644) (lf 1022425980218163268) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5435957263) (lf 3211577) (lf 8560009910810986151962) (lf 5435957263)) (node (lf 97318390292621) (lf 9371864810638310735902) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286981) (lf 9298140911126400680014) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 6789140486433576091660) (lf 893003) (lf 893003))) (node (node (lf 3825410071) (lf 3473755) (lf 7305793446681575456800) (lf 3825410071)) (node (lf 12550824083) (lf 1035922480349102124) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418129) (lf 1022408384407977998) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584210993) (lf 7010456380421731205134) (lf 7584210993) (lf 7584210993))) (node (node (lf 88521357615255) (lf 86870479274014) (lf 8560145035292481929272) (lf 88521357615255)) (node (lf 9076653868811560468630) (lf 9298086854736732602422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384919) (lf 846764697520144416) (lf 14564384919) (lf 14564384919)) (node (lf 7986798647) (lf 693635711844433940) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 155659) (lf 1040507) (lf 7231871355800711905300) (lf 155659)) (node (lf 1297054836638023696) (lf 963870384875814966) (lf 1044938474622943292) (lf 1297054836638023696)) (node (lf 34638710399019) (lf 12483231802) (lf 34638710399019) (lf 34638710399019)) (node (lf 977398781112287384) (lf 124805576359972) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 1812045835) (lf 3227927) (lf 6936768487716607623190) (lf 1812045835)) (node (lf 7046766629) (lf 7600833264370896437278) (lf 7046766629) (lf 7046766629)) (node (lf 8338874188302428700867) (lf 139653412798566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 5903597691702104670220) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5570224147) (lf 3227973) (lf 8560145018799807512602) (lf 5570224147)) (node (lf 12819243179) (lf 1134993975838441502) (lf 12819243179) (lf 12819243179)) (node (lf 13758980235) (lf 9298185951520720978006) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 8560136003903971360780) (lf 1859755) (lf 1859755))) (node (node (lf 50031738740763) (lf 3260777) (lf 846766896073637924) (lf 50031738740763)) (node (lf 134702859493557) (lf 119858847760436) (lf 134702859493557) (lf 134702859493557)) (node (lf 14698602707) (lf 1022420479438716948) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 747675608838094862) (lf 679987) (lf 679987)))) (node (node (node (lf 1335443) (lf 139105000063164) (lf 828743701471100948) (lf 1335443)) (node (lf 11208532131) (lf 15301927012) (lf 972885277826285636) (lf 11208532131)) (node (lf 103916399648923) (lf 1135009369001230394) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794263) (lf 1044959919931719728) (lf 1794263) (lf 1794263))) (node (node (lf 81000834017446539126980612) (lf 3195173) (lf 7305757412386998288406) (lf 81000834017446539126980612)) (node (lf 3959791659) (lf 8486322015906839314462) (lf 3959791659) (lf 3959791659)) (node (lf 125908377247941) (lf 9298113888429124780108) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498665) (lf 7969660049559096819724) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10182981044251920580612) (lf 3457359) (lf 6789149504627947126816) (lf 10182981044251920580612)) (node (lf 1071961176731336846) (lf 8855274919476792344620) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100344827939109294114947140) (lf 9372026979807314968678) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177957) (lf 5903624714399380570126) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805797005) (lf 3252619) (lf 8560136018197622521894) (lf 10805797005)) (node (lf 31339772698647) (lf 954862085102796852) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632900) (lf 855766399216762902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1728691) (lf 7231979438893234110478) (lf 1728691) (lf 1728691)))) (node (node (node (lf 581639) (lf 3195139) (lf 972858889547218964) (lf 581639)) (node (lf 99517413499043) (lf 17046757502) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665325) (lf 13825409102) (lf 103916399665325) (lf 103916399665325)) (node (lf 1769632) (lf 103360737443900) (lf 1769632) (lf 1769632))) (node (node (lf 9961593097067841052678) (lf 3260721) (lf 7969885235038023893014) (lf 9961593097067841052678)) (node (lf 33538393350181) (lf 125354929586206) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023109831) (lf 1080976068808933452) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404873) (lf 6493947545257412608012) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 84023517546408279781031942) (lf 3473751) (lf 828750298540867616) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 7896134299634698403884) (lf 1466419) (lf 1466419)) (node (lf 12322920480632667160590) (lf 882782499422896140) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735119) (lf 6936651389728249266190) (lf 8523735119) (lf 8523735119))) (node (node (lf 18144022454287) (lf 3408255) (lf 1044931877553176624) (lf 18144022454287)) (node (lf 135802102669463) (lf 116560447045686) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098997070629994644) (lf 1022424877887946778) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16443547861) (lf 6789077440436839301140) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1253511) (lf 3260685) (lf 7010483406417541988374) (lf 1253511)) (node (lf 88859811120682653817520134) (lf 1035945570965700694) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819325111) (lf 138552827412566) (lf 12819325111) (lf 12819325111)) (node (lf 130307766132901) (lf 124807723843652) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3288604689) (lf 3326265) (lf 6789194537325686030362) (lf 3288604689)) (node (lf 97318390243469) (lf 927828392710619166) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047159881) (lf 1135020364117508174) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 6789194529629104635916) (lf 909387) (lf 909387))) (node (node (lf 5972893717) (lf 3342685) (lf 891800692518862880) (lf 5972893717)) (node (lf 33538661834773) (lf 1135001672419835948) (lf 33538661834773) (lf 33538661834773)) (node (lf 12396716465226540220432) (lf 1022420479036063758) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7583965233) (lf 7969687072256372719630) (lf 7583965233) (lf 7583965233))) (node (node (lf 105014166282391) (lf 963864887317676076) (lf 8560172056890246201400) (lf 105014166282391)) (node (lf 66524279136309) (lf 9298140897932261146678) (lf 66524279136309) (lf 66524279136309)) (node (lf 14430134423) (lf 1022424878290599968) (lf 14430134423) (lf 14430134423)) (node (lf 17114783927) (lf 6125039689778361270292) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089211) (lf 6789194534027151147028) (lf 77978150488493595035746308)) (node (lf 1297054836638023696) (lf 963872583899070522) (lf 882809986743828542) (lf 1297054836638023696)) (node (lf 33539064422427) (lf 9371864826031473524794) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765696388745191374874) (lf 1022420480646676518) (lf 12765696388745191374874) (lf 12765696388745191374874))) (node (node (lf 10403029131) (lf 3195163) (lf 7969786155846221561878) (lf 10403029131)) (node (lf 11342766245) (lf 774706005379743774) (lf 11342766245) (lf 11342766245)) (node (lf 55531042054213) (lf 16912449656) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288199) (lf 639588118269378572) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 12013707411) (lf 3162439) (lf 891797393983979546) (lf 12013707411)) (node (lf 16040468647) (lf 6862999537914772619308) (lf 16040468647) (lf 16040468647)) (node (lf 14698504387) (lf 1035947769116541018) (lf 14698504387) (lf 14698504387)) (node (lf 9224444023323630321834) (lf 882782498147827724) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10404368998033136959498) (lf 3391851) (lf 8560172045895129923620) (lf 10404368998033136959498)) (node (lf 103915996881045) (lf 12080578612) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569875) (lf 1022435872601735188) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 7969786151448175050766) (lf 2007267) (lf 2007267)))) (node (node (node (lf 106501) (lf 8523735103) (lf 846758099175309332) (lf 106501)) (node (lf 12013887651) (lf 16107233392) (lf 1044943972181082182) (lf 12013887651)) (node (lf 9224227824150620029098) (lf 117661435084876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1761487) (lf 1022424879901212728) (lf 1761487) (lf 1761487))) (node (node (lf 11610988683) (lf 3326245) (lf 8560136009401529499670) (lf 11610988683)) (node (lf 1417387) (lf 7527109338470707314718) (lf 1417387) (lf 1417387)) (node (lf 8412670172895966150788) (lf 8855419052257054507084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 6051207673089068548108) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12147925139) (lf 3244369) (lf 8560036935707285307424) (lf 12147925139)) (node (lf 62125695672337) (lf 113261241024556) (lf 62125695672337) (lf 62125695672337)) (node (lf 130305886822541) (lf 1135039055815180400) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484325) (lf 6936642382528994508814) (lf 16980484325) (lf 16980484325))) (node (node (lf 12684845197) (lf 3449251) (lf 6936804530807277813808) (lf 12684845197)) (node (lf 93696104730989123407855654) (lf 8855464075059188760628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530437) (lf 82470016614422) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121131109) (lf 882783597659455502) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1630343) (lf 3416479) (lf 6789095455934860443670) (lf 1630343)) (node (lf 125905692598437) (lf 112159246712908) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091067) (lf 119860995244116) (lf 16980091067) (lf 16980091067)) (node (lf 811043) (lf 103360737542204) (lf 811043) (lf 811043))) (node (node (lf 13892722831) (lf 3424565) (lf 1044917583902113814) (lf 13892722831)) (node (lf 90671650296583557193433100) (lf 138549069316126) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466157489772093574) (lf 1144026463994839116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1080992019110461640) (lf 7969687071156861091852) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 6715326495144419672198) (lf 3211609) (lf 7305757417884556427296) (lf 6715326495144419672198)) (node (lf 12282405043) (lf 9371873825534146887724) (lf 12282405043) (lf 12282405043)) (node (lf 131405532684431) (lf 1022435872064864268) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974511) (lf 675618014800035854) (lf 1974511) (lf 1974511))) (node (node (lf 34636831121423) (lf 3539327) (lf 7305757431078695960632) (lf 34636831121423)) (node (lf 105015642742935) (lf 126456051843126) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104419557713788950) (lf 124804905271322) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523817079) (lf 675621313334919188) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1253509) (lf 3211535) (lf 8560009908611962896406) (lf 1253509)) (node (lf 12282290339) (lf 119855693889626) (lf 12282290339) (lf 12282290339)) (node (lf 17114325179) (lf 131956025983066) (lf 17114325179) (lf 17114325179)) (node (lf 130307497435301) (lf 1022435875957178438) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10805715087) (lf 3473723) (lf 792718202986954778) (lf 10805715087)) (node (lf 130304007577741) (lf 8412670147600688250910) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564270277) (lf 9298122900026426048596) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 792710506405560332) (lf 614443) (lf 614443))) (node (node (lf 10268893333) (lf 3391845) (lf 1044923081460252704) (lf 10268893333)) (node (lf 31339638464533) (lf 9371765743541136310324) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1022435872199081998) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587504) (lf 6789122473134578204686) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 87421577519247) (lf 12080701492) (lf 101161244426296) (lf 87421577519247)) (node (lf 11511308765289750265880) (lf 9372026953419035902006) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076770979996205891734) (lf 124805307924512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050110474928310) (lf 7010483405318030360596) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1597573) (lf 8389566557) (lf 792714903646765076) (lf 1597573)) (node (lf 1319071) (lf 13825531982) (lf 8560262132181328658494) (lf 1319071)) (node (lf 94905178124558541550665770) (lf 927843785873408058) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14698569883) (lf 1044959919260631078) (lf 14698569883) (lf 14698569883))) (node (node (lf 11476787339) (lf 3211553) (lf 7010591492808599076886) (lf 11476787339)) (node (lf 11879653541) (lf 7600869293167915466782) (lf 11879653541) (lf 11879653541)) (node (lf 97926681115941660810297348) (lf 8855365009061525962828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394310) (lf 5534689831825006821388) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161207443) (lf 3293511) (lf 1044919782925271066) (lf 14161207443)) (node (lf 12819194023) (lf 810742498980167724) (lf 12819194023) (lf 12819194023)) (node (lf 51132727140421) (lf 1035953266674679908) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 7969885229540465754124) (lf 7584194637) (lf 7584194637))) (node (node (lf 14698111123) (lf 3285391) (lf 6789194543922755797030) (lf 14698111123)) (node (lf 9002839869819446395028) (lf 8043708256622689763380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369477) (lf 1022401787874983958) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 7010591488410552565774) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1155205) (lf 17114718399) (lf 8560145015501272629268) (lf 1155205)) (node (lf 29140078370853) (lf 1106040) (lf 118753430536272) (lf 29140078370853)) (node (lf 9224227823600260169882) (lf 13691191372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1695903) (lf 124806918537272) (lf 1695903) (lf 1695903))) (node (node (lf 13758505101) (lf 3309863) (lf 855766398747000854) (lf 13758505101)) (node (lf 1400995) (lf 8043618172535514284062) (lf 1400995) (lf 1400995)) (node (lf 56630687948871) (lf 8486529206778466173004) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 6936651388628737638412) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14295670933) (lf 3375445) (lf 792721500716531744) (lf 14295670933)) (node (lf 11216124826914660876304) (lf 125355869110316) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 129756131049612) (lf 1022395190134030348) (lf 129756131049612) (lf 129756131049612)) (node (lf 16980484269) (lf 666610816350584846) (lf 16980484269) (lf 16980484269))) (node (node (lf 12684796045) (lf 3375485) (lf 8560145030894435418160) (lf 12684796045)) (node (lf 93696104730988573316399126) (lf 1080962874669400116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311307415701) (lf 1044917585177280534) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566549) (lf 78071500242958) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 204817) (lf 3211529) (lf 693636811356061718) (lf 204817)) (node (lf 8412490009117514285188) (lf 963883578881130574) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1135011022429913260) (lf 14228062292) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859747) (lf 1022424880303865918) (lf 1859747) (lf 1859747))) (node (node (lf 1187857) (lf 3424567) (lf 7010483408616565243930) (lf 1187857)) (node (lf 90673421238057828838834188) (lf 8043699237328807100446) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416071) (lf 963883578008715342) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110232232) (lf 7231844329804901122060) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7896026205551422750854) (lf 3342681) (lf 7231979448788838760480) (lf 7896026205551422750854)) (node (lf 12550856883) (lf 8855419034664868462636) (lf 12550856883) (lf 12550856883)) (node (lf 44535523155985) (lf 1022399588314824718) (lf 44535523155985) (lf 44535523155985)) (node (lf 2089199) (lf 5903651735997144842254) (lf 2089199) (lf 2089199))) (node (node (lf 34636696838159) (lf 918821194462494750) (lf 8560136028093227171896) (lf 34636696838159)) (node (lf 9076653869361651925158) (lf 139650191573046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 1022408385615937568) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 5903651739295679725588) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1384593) (lf 3178773) (lf 8560027923010472411158) (lf 1384593)) (node (lf 8486322021408760414342) (lf 125353386246244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1144019321196298398) (lf 126459138850916) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8707908163813707907236) (lf 15234465872) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11879587985) (lf 3244349) (lf 7305739400187512029210) (lf 11879587985)) (node (lf 130304812884109) (lf 981871588239163422) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 1026937271326900308) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 7231952416195958210572) (lf 2056429) (lf 2056429))) (node (node (lf 10805780629) (lf 3539301) (lf 6936768495413189017636) (lf 10805780629)) (node (lf 93091568025196665124454420) (lf 7822257255745224917044) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839151171) (lf 1022401787740766228) (lf 5839151171) (lf 5839151171)) (node (lf 132506990739632) (lf 720654011073822734) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10671579279) (lf 98964972961844) (lf 7969849227131725791292) (lf 10671579279)) (node (lf 833265998702641304) (lf 112162668904506) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12691760790363645214744) (lf 1022408385884373028) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 66528440295481) (lf 8560009907512451268628) (lf 66528440295481) (lf 66528440295481)))))) (node (node (node (node (node (lf 90119) (lf 66527500640313) (lf 738671708923527188) (lf 90119)) (node (lf 12819095695) (lf 12214902838) (lf 8560172059089269456956) (lf 12819095695)) (node (lf 101716906541208) (lf 125356808634426) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384921) (lf 1022425978070679588) (lf 14564384921) (lf 14564384921))) (node (node (lf 7379454317793767374980) (lf 3326229) (lf 747680007689912342) (lf 7379454317793767374980)) (node (lf 7046766631) (lf 6715389548831227346974) (lf 7046766631) (lf 7046766631)) (node (lf 13624729795) (lf 131956831289446) (lf 13624729795) (lf 13624729795)) (node (lf 65427989127207) (lf 127558583386204) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 3422724115) (lf 3547567) (lf 846761397710192666) (lf 3422724115)) (node (lf 8707709974640019669132) (lf 1035914783767707678) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893214411) (lf 9372081013107238862932) (lf 13893214411) (lf 13893214411)) (node (lf 1958091) (lf 7305757406889440149516) (lf 1958091) (lf 1958091))) (node (node (lf 14564139161) (lf 3178857) (lf 828752496758816804) (lf 14564139161)) (node (lf 99517816152213) (lf 113261777895476) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698586323) (lf 828743701940862996) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 738668409583337486) (lf 974899) (lf 974899)))) (node (node (node (lf 1204363) (lf 139105000128748) (lf 7231952420594004721684) (lf 1204363)) (node (lf 2885984291) (lf 14630838362) (lf 972885277557784644) (lf 2885984291)) (node (lf 105016045559987) (lf 963872582892437562) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718605901) (lf 1022425978875985968) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 1155085) (lf 3359011) (lf 8560117995003019984918) (lf 1155085)) (node (lf 15637881001) (lf 7600878300367170224158) (lf 15637881001) (lf 15637881001)) (node (lf 125908377182403) (lf 8486457149184428113996) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243941) (lf 6789068428839538032652) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46732801122323) (lf 3359055) (lf 6936714450018637217824) (lf 46732801122323)) (node (lf 1071961176731369638) (lf 9297978762848117375020) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 51132458639373) (lf 1144039658134372452) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501005) (lf 972854491500707852) (lf 8389501005) (lf 8389501005))) (node (node (lf 102815008776331) (lf 3473779) (lf 828753597075750950) (lf 102815008776331)) (node (lf 34638441930791) (lf 7896161325630509187124) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327403610181) (lf 846759199962005526) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056371) (lf 7010609502809062080526) (lf 2056371) (lf 2056371)))) (node (node (node (lf 122887) (lf 8389599345) (lf 972858889278717972) (lf 122887)) (node (lf 88255274378863047984037892) (lf 17046683653) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570810925) (lf 119860592590926) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114456223) (lf 1022424880169648188) (lf 17114456223) (lf 17114456223))) (node (node (lf 9961376916589078724614) (lf 3522861) (lf 882787996511272982) (lf 9961376916589078724614)) (node (lf 1417261) (lf 116558836432926) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 1035940072535146572) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487591464) (lf 7969669056758351577100) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 84022336846697872777953286) (lf 3359063) (lf 7305739403486046912544) (lf 84022336846697872777953286)) (node (lf 132503030833321) (lf 139649520484396) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535523106831) (lf 846753702403866636) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 6124994650483552600078) (lf 7584211023) (lf 7584211023))) (node (node (lf 103364831641740) (lf 3506557) (lf 8560181059691454447664) (lf 103364831641740)) (node (lf 135802505339063) (lf 9371783759039157452854) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098997070630109332) (lf 1022418280818081818) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980549861) (lf 5682272796012252938260) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 598057) (lf 3178765) (lf 6493974572352735019030) (lf 598057)) (node (lf 56628540137507) (lf 981902375571374166) (lf 56628540137507) (lf 56628540137507)) (node (lf 69823216672799) (lf 126458199326806) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076773038304280612) (lf 107758783955012) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214731789) (lf 3227961) (lf 6789140494130157486106) (lf 2214731789)) (node (lf 103915460059301) (lf 7822347315643144585246) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047028805) (lf 9298185947122674466894) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 7231862344203410636812) (lf 892971) (lf 892971))) (node (node (lf 5972893719) (lf 3490139) (lf 882793493264105504) (lf 5972893719)) (node (lf 6863008549520194945170) (lf 9298194935630231552044) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396716465226540220488) (lf 1022413881966198798) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584161873) (lf 7231817309306648477710) (lf 7584161873) (lf 7584161873))) (node (node (lf 88521357615247) (lf 11543814188) (lf 882806687403638840) (lf 88521357615247)) (node (lf 1515577) (lf 954863184614424630) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 1022420480244023328) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 693635712649740308) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 548875) (lf 1007707) (lf 747678907372978196) (lf 548875)) (node (lf 1297054836638023696) (lf 12483354682) (lf 972880879779774524) (lf 1297054836638023696)) (node (lf 34638710399003) (lf 138550948364346) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 1044959919126413348) (lf 1794139) (lf 1794139))) (node (node (lf 2885787659) (lf 3277079) (lf 7010555464011580047382) (lf 2885787659)) (node (lf 3825606697) (lf 7822194193255813709854) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 16107110512) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 6051171644292049518604) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5570256915) (lf 3260741) (lf 882790194729222170) (lf 5570256915)) (node (lf 11879669903) (lf 1144001175227400222) (lf 11879669903) (lf 11879669903)) (node (lf 13893198019) (lf 1135024762164019286) (lf 13893198019) (lf 13893198019)) (node (lf 2056395) (lf 855760901188861964) (lf 2056395) (lf 2056395))) (node (node (lf 50031738707987) (lf 3309929) (lf 8560145024297365651492) (lf 50031738707987)) (node (lf 101716973625493) (lf 125356405981236) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 1022424877485293588) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 7969741115451901263886) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597587) (lf 1139548161054703804) (lf 8560117993903508357140) (lf 1597587)) (node (lf 11476967587) (lf 15436144742) (lf 1044942872669552708) (lf 11476967587)) (node (lf 103916399583387) (lf 9372080998813587701818) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794255) (lf 846777891659677752) (lf 1794255) (lf 1794255))) (node (node (lf 9887797121270128132100) (lf 3227941) (lf 846759198686937110) (lf 9887797121270128132100)) (node (lf 3020251147) (lf 819742001653530654) (lf 3020251147) (lf 3020251147)) (node (lf 7822338331541218279556) (lf 9371900864724097204300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642343) (lf 666609716838957068) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 83418980840614172431630340) (lf 3490127) (lf 7231871362397781671968) (lf 83418980840614172431630340)) (node (lf 1071961176328683662) (lf 837764096744439852) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100344827939109294114947084) (lf 1135033558257041510) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980517101) (lf 6124985643284297842702) (lf 16980517101) (lf 16980517101))) (node (node (lf 12684894363) (lf 3375481) (lf 855775194034716710) (lf 12684894363)) (node (lf 30239992635415) (lf 9298113875234985246772) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632852) (lf 1022424877619511318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056518695862450) (lf 855762000700489742) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1171591) (lf 3227907) (lf 1044916484390486036) (lf 1171591)) (node (lf 125905692565667) (lf 927853682484691020) (lf 125905692565667) (lf 125905692565667)) (node (lf 12685107381) (lf 138552290541646) (lf 12685107381) (lf 12685107381)) (node (lf 827491) (lf 124807186874428) (lf 827491) (lf 827491))) (node (node (lf 9961593097067773902854) (lf 3309873) (lf 82469546754070) (lf 9961593097067773902854)) (node (lf 26941055082509) (lf 126454441230366) (lf 26941055082509) (lf 26941055082509)) (node (lf 7896134315035445444742) (lf 9298239989218691383372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404841) (lf 6789095450437302304780) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 100615985504407) (lf 3490135) (lf 8560118000500578123808) (lf 100615985504407)) (node (lf 3691421747) (lf 8412643133699505373228) (lf 3691421747) (lf 3691421747)) (node (lf 13893198023) (lf 1022424876948422668) (lf 13893198023) (lf 13893198023)) (node (lf 16175194343) (lf 7010438366023221690382) (lf 16175194343) (lf 16175194343))) (node (node (lf 34636831121435) (lf 3441023) (lf 1044931877553274928) (lf 34636831121435)) (node (lf 105015642841255) (lf 117659958689846) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 1022425977399590938) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 6936651393026784149524) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1384583) (lf 3293453) (lf 7231844335302459260950) (lf 1384583)) (node (lf 10847144912192706764806) (lf 1080981567239487574) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 105015911309471) (lf 139652339056726) (lf 105015911309471) (lf 105015911309471)) (node (lf 134705812644037) (lf 107760394666052) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 5436088337) (lf 3359035) (lf 7010555466210603302938) (lf 5436088337)) (node (lf 130304007577765) (lf 9298086841542593069086) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512069) (lf 1144027563506466894) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 7231916387398939181068) (lf 909355) (lf 909355))) (node (node (lf 3825475609) (lf 3318163) (lf 8560181050895361425440) (lf 3825475609)) (node (lf 29140480991253) (lf 1144008871808794668) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716465226540187664) (lf 1022424877082640398) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507192074417) (lf 693632414114856974) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805829783) (lf 94566926450732) (lf 891813886658396216) (lf 10805829783)) (node (lf 66524279119897) (lf 1026920778652483638) (lf 66524279119897) (lf 66524279119897)) (node (lf 118211661586583) (lf 1022425977802244128) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 6493974571253223391252) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1138821) (lf 2056411) (lf 6936768486617095995412) (lf 1138821)) (node (lf 158331889188880) (lf 102263642062906) (lf 891817185998585918) (lf 158331889188880)) (node (lf 34638576115739) (lf 7822347331036307374138) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696388745191309338) (lf 1022424878693253158) (lf 12765696388745191309338) (lf 12765696388745191309338))) (node (node (lf 11476770955) (lf 3277083) (lf 792716003963699222) (lf 11476770955)) (node (lf 11879653543) (lf 6715425577628246376478) (lf 11879653543) (lf 11879653543)) (node (lf 55531042086981) (lf 17046683768) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288167) (lf 7969633027961332547596) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14161191059) (lf 3211591) (lf 7969885237237047148570) (lf 14161191059)) (node (lf 12819243151) (lf 98967589650476) (lf 12819243151) (lf 12819243151)) (node (lf 14698504331) (lf 1135026961187274842) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 7969876222341210996748) (lf 1941613) (lf 1941613))) (node (node (lf 10671579283) (lf 3441003) (lf 90166128148516) (lf 10671579283)) (node (lf 6936804533563976614036) (lf 138550545711156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8043744303020015894674) (lf 124804502618132) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 792711605917188110) (lf 2007251) (lf 2007251)))) (node (node (node (lf 172037) (lf 14093884496544902529086) (lf 7969840197942238478356) (lf 172037)) (node (lf 8338730055520019054755) (lf 983045) (lf 972886377337913414) (lf 8338730055520019054755)) (node (lf 9224227824150620029082) (lf 119860458373196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2089175) (lf 124806918438968) (lf 2089175) (lf 2089175))) (node (node (lf 13758472331) (lf 3162407) (lf 7231979443291280621590) (lf 13758472331)) (node (lf 11611234467) (lf 7600896314765679738910) (lf 11611234467) (lf 11611234467)) (node (lf 8412670172896167501956) (lf 981896877006602316) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454227529) (lf 6124994649384040972300) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14295408787) (lf 3260753) (lf 6789194540624220913696) (lf 14295408787)) (node (lf 1369121227708629008) (lf 116559775957036) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 129756131049668) (lf 9372081028500401651824) (lf 129756131049668) (lf 129756131049668)) (node (lf 15906676941) (lf 7010429358823966933006) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805747853) (lf 3473785) (lf 828759093828583472) (lf 10805747853)) (node (lf 93696104730989123407855638) (lf 1026919679140855860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530389) (lf 124804636835862) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121131093) (lf 7969876223440722624526) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 204807) (lf 3514795) (lf 6936669408524805292054) (lf 204807)) (node (lf 125906229469349) (lf 1144026463994478597) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685058221) (lf 125358553464916) (lf 12685058221) (lf 12685058221)) (node (lf 1876195) (lf 124807186972732) (lf 1876195) (lf 1876195))) (node (node (lf 13892706443) (lf 3473717) (lf 6493974574551758274586) (lf 13892706443)) (node (lf 90673421238059478307651620) (lf 139648580960286) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466157489704943750) (lf 9372081008709192351820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461608) (lf 693631314603229196) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7895918115861830975622) (lf 3227993) (lf 846764696245076000) (lf 7895918115861830975622)) (node (lf 12550840499) (lf 7896161321232462676012) (lf 12550840499) (lf 12550840499)) (node (lf 16040714383) (lf 124803965747212) (lf 16040714383) (lf 16040714383)) (node (lf 17114718439) (lf 7969669057857863204878) (lf 17114718439) (lf 17114718439))) (node (node (lf 17044242358287) (lf 3211649) (lf 846777890384609336) (lf 17044242358287)) (node (lf 135802505322647) (lf 131953610063926) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104419557713690646) (lf 137999044804634) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121147495) (lf 7969669061156398088212) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1384581) (lf 3244303) (lf 6789140491931134230550) (lf 1384581)) (node (lf 15503515811) (lf 1035953267681312868) (lf 15503515811) (lf 15503515811)) (node (lf 12819292319) (lf 14630715482) (lf 12819292319) (lf 12819292319)) (node (lf 134705543946405) (lf 124807858061382) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 11879456911) (lf 3506491) (lf 8560081968405024210970) (lf 11879456911)) (node (lf 103915460010125) (lf 8486457123895660675102) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012101) (lf 9298140914424935563348) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 8560081960708442816524) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805780631) (lf 3424613) (lf 747687703466000420) (lf 10805780631)) (node (lf 33538661720085) (lf 102266661453876) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107603027) (lf 124804099964942) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919587504) (lf 6936696425724523053070) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 105014032031895) (lf 927840488345157684) (lf 1044936275599687736) (lf 105014032031895)) (node (lf 11511308765289616048152) (lf 1135007169977974838) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777753) (lf 137999447457824) (lf 1777753) (lf 1777753)) (node (lf 8121147497) (lf 7231844334202947633172) (lf 8121147497) (lf 8121147497))))) (node (node (node (node (lf 1138823) (lf 8389566525) (lf 7969786154746709934100) (lf 1138823)) (node (lf 1319065) (lf 14228168788) (lf 891820483728162884) (lf 1319065)) (node (lf 94905178124558541550665754) (lf 9298086856935755857978) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698504347) (lf 1022418282294476848) (lf 14698504347) (lf 14698504347))) (node (node (lf 13624270987) (lf 3244321) (lf 7231952421693516349462) (lf 13624270987)) (node (lf 12416524453) (lf 7822230222052832739358) (lf 12416524453) (lf 12416524453)) (node (lf 97926681115943860034904068) (lf 9298086866831360507980) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394278) (lf 5682263784414951669772) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013756563) (lf 3342663) (lf 972862188082102298) (lf 12013756563)) (node (lf 12819193999) (lf 6863008545114027376684) (lf 12819193999) (lf 12819193999)) (node (lf 59928820162629) (lf 9298194966416557129828) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194605) (lf 891789698207891468) (lf 7584194605) (lf 7584194605))) (node (node (lf 12550627467) (lf 3482023) (lf 792724799251415078) (lf 12550627467)) (node (lf 9002857884217955877012) (lf 8412643138097551884340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972369429) (lf 1022405086409916438) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023635) (lf 828740402130911246) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1220741) (lf 1148555360443678910) (lf 7305793440084505690132) (lf 1220741)) (node (lf 55528357437477) (lf 16912449541) (lf 1044953867785797712) (lf 55528357437477)) (node (lf 1548349) (lf 138552156323916) (lf 1548349) (lf 1548349)) (node (lf 2089119) (lf 1044959920468590648) (lf 2089119) (lf 2089119))) (node (node (lf 13758734477) (lf 3326247) (lf 8560145016600784257046) (lf 13758734477)) (node (lf 1532075) (lf 837756400163045406) (lf 1532075) (lf 1532075)) (node (lf 98530627489893313900199942) (lf 8855464088253328293964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 7010438364923710062604) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7822230218758660702340) (lf 3391829) (lf 792721501521838112) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 126455380754476) (lf 11879686289) (lf 11879686289)) (node (lf 1062962225558880396) (lf 1022399588180606988) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 8559955861018387841038) (lf 15906480301) (lf 15906480301))) (node (node (lf 87971266199692) (lf 3391869) (lf 882802289357127728) (lf 87971266199692)) (node (lf 105015777091763) (lf 1144013269855305780) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704738771093) (lf 1022405086678351898) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566517) (lf 1044913185855504398) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 335889) (lf 3227913) (lf 693636812161368086) (lf 335889)) (node (lf 8412526037914533249156) (lf 1035941173053407310) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 138552693194836) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 124807321092158) (lf 1876069) (lf 1876069))) (node (node (lf 1140973581) (lf 3473719) (lf 7231844337501482516506) (lf 1140973581)) (node (lf 90673421238059478307602444) (lf 8412634118803669221406) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973286983) (lf 8412697195586731589710) (lf 5973286983) (lf 5973286983)) (node (lf 1080992018976014504) (lf 720652911562194956) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1253401) (lf 3359067) (lf 855771895499833376) (lf 1253401)) (node (lf 12282388643) (lf 981879284820557868) (lf 12282388643) (lf 12282388643)) (node (lf 62127843434569) (lf 1022401787338113038) (lf 62127843434569) (lf 62127843434569)) (node (lf 1958095) (lf 6493947546356924235790) (lf 1958095) (lf 1958095))) (node (node (lf 10551816850933027127318) (lf 963857190736281630) (lf 855785089639366712) (lf 10551816850933027127318)) (node (lf 9076653869361651925142) (lf 918834387595395126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 1022413883174158368) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 6493947549655459119124) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1646737) (lf 3195157) (lf 6789149499130388987926) (lf 1646737)) (node (lf 1384489) (lf 1144039658604183652) (lf 1384489) (lf 1384489)) (node (lf 4765294659) (lf 131956697071716) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 127558583386192) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 792721505079378060) (lf 3277117) (lf 828746999200677914) (lf 792721505079378060)) (node (lf 6936768500368374268044) (lf 9298140884738121613342) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302231115) (lf 8855473099850629562452) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 828739302619283468) (lf 1941707) (lf 1941707))) (node (node (lf 12416393365) (lf 3408231) (lf 792723699739787300) (lf 12416393365)) (node (lf 103916265447603) (lf 7896044232040197341236) (lf 103916265447603) (lf 103916265447603)) (node (lf 5839151123) (lf 1022405086275698708) (lf 5839151123) (lf 5839151123)) (node (lf 958547) (lf 720654011879129102) (lf 958547) (lf 958547))) (node (node (lf 12819095707) (lf 1144013269854748677) (lf 855787289467928636) (lf 12819095707)) (node (lf 101717040857256) (lf 113262180548666) (lf 101717040857256) (lf 101717040857256)) (node (lf 12691900403601495359512) (lf 1022418281489170468) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121131097) (lf 6493992585651732906004) (lf 8121131097) (lf 8121131097)))))) (node (node (node (node (node (lf 155655) (lf 113643491687329514818043960) (lf 8560027921910960783380) (lf 155655)) (node (lf 7010483411371519295630) (lf 12214919222) (lf 972880879511273532) (lf 7010483411371519295630)) (node (lf 1531963) (lf 126456320278586) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 124805576261668) (lf 14564368585) (lf 14564368585))) (node (node (lf 1138699) (lf 3162391) (lf 8560036930209727168534) (lf 1138699)) (node (lf 3288670245) (lf 94568603549726) (lf 3288670245) (lf 3288670245)) (node (lf 14161600707) (lf 15436021862) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 5460875833932270125068) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5570207763) (lf 3178821) (lf 846761398515499034) (lf 5570207763)) (node (lf 8707709976289488437388) (lf 9298239963929923944478) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980291) (lf 981902374564741206) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 7969840193544191967244) (lf 1958059) (lf 1958059))) (node (node (lf 1269787) (lf 3211625) (lf 828752497564123172) (lf 1269787)) (node (lf 103916265447589) (lf 116560312827956) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916739) (lf 1022418280415428628) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 8560027918612425900046) (lf 811091) (lf 811091)))) (node (node (node (lf 1335435) (lf 1139548161054703804) (lf 828743700665794580) (lf 1335435)) (node (lf 3422855203) (lf 15301910628) (lf 107758314192964) (lf 3422855203)) (node (lf 105016045559979) (lf 9298122885732774887482) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718556749) (lf 124806381568048) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 9887652990688889487364) (lf 3424547) (lf 7010609507207108591638) (lf 9887652990688889487364)) (node (lf 8560118009301034123428) (lf 7896026205547059920926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117111747322053) (lf 8855392030659290234956) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755045) (lf 7231790286609372577804) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801155093) (lf 3408207) (lf 738678305187987488) (lf 46732801155093)) (node (lf 1071953479747289230) (lf 9371765739143089799212) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 59928551661581) (lf 9372081021903331885156) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389500973) (lf 5534689832924518449166) (lf 8389500973) (lf 8389500973))) (node (node (lf 8043618172539877081226) (lf 3506547) (lf 8560118003799113007142) (lf 8043618172539877081226)) (node (lf 34638441930775) (lf 8043735278220454035508) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972254741) (lf 1022420479572934678) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 846754800640425998) (lf 1859795) (lf 1859795)))) (node (node (node (lf 188423) (lf 211114689265776) (lf 81370035126292) (lf 188423)) (node (lf 88255274414891845003001860) (lf 17046741118) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1423205656064114740) (lf 125358150811726) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1144034166482518174) (lf 891816086956720188) (lf 1144034166482518174) (lf 1144034166482518174))) (node (node (lf 81605370651179753903570950) (lf 3211569) (lf 8560172038198548529174) (lf 81605370651179753903570950)) (node (lf 24741897609229) (lf 117658348077086) (lf 24741897609229) (lf 24741897609229)) (node (lf 127007486173379) (lf 9298194953222417596492) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404901) (lf 675616916093714444) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 84023517438318590189256710) (lf 3408215) (lf 828750297735561248) (lf 84023517438318590189256710)) (node (lf 132503030833297) (lf 7822338316140471222316) (lf 132503030833297) (lf 132503030833297)) (node (lf 12322920481182758551622) (lf 1022420478901846028) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735143) (lf 6493929531958414721038) (lf 8523735143) (lf 8523735143))) (node (node (lf 1302559) (lf 3359103) (lf 972874282441506864) (lf 1302559)) (node (lf 101717107859607) (lf 112162400469046) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 846761398985261082) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549845) (lf 5903633724897170210836) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 79791760605869320014184452) (lf 3195149) (lf 6789122477532624715798) (lf 79791760605869320014184452)) (node (lf 10846928731713944436742) (lf 1026938371710943318) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1432179320012849182) (lf 131955757547606) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 107598678076771388835266596) (lf 124807723745348) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3288473613) (lf 3277113) (lf 6494001596149522546714) (lf 3288473613)) (node (lf 95119232770189) (lf 8043708244528061857822) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973352521) (lf 9371972923417646891086) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 738667310877016076) (lf 909411) (lf 909411))) (node (node (lf 2214797333) (lf 3539291) (lf 882793494069411872) (lf 2214797333)) (node (lf 1482805) (lf 9371981911925203976236) (lf 1482805) (lf 1482805)) (node (lf 12396576851988690042896) (lf 1022418280012775438) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7584161841) (lf 7305604285601620901902) (lf 7584161841) (lf 7584161841))) (node (node (lf 10805829787) (lf 11543085063) (lf 7969876246530466807864) (lf 10805829787)) (node (lf 31339772813353) (lf 963870383869182006) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 855771896774901792) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 8559982885914686996500) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 286739) (lf 1007675) (lf 747678908178284564) (lf 286739)) (node (lf 158331889238040) (lf 918836587625283642) (lf 8560262131081817030716) (lf 158331889238040)) (node (lf 33539064487979) (lf 139650460008506) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278171) (lf 1022413883576811558) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 1812062219) (lf 3293463) (lf 7231916392896497319958) (lf 1812062219)) (node (lf 7046832169) (lf 7895981169550786134046) (lf 7046832169) (lf 7046832169)) (node (lf 55531042021443) (lf 138554572243056) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777095) (lf 6493893502061884063756) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10134659219) (lf 3293509) (lf 7969876230037792391194) (lf 10134659219)) (node (lf 12819243175) (lf 9372080983420424912926) (lf 12819243175) (lf 12819243175)) (node (lf 14698537163) (lf 1144031961552978006) (lf 14698537163) (lf 14698537163)) (node (lf 2056363) (lf 8560145011103226118156) (lf 2056363) (lf 2056363))) (node (node (lf 50031738707979) (lf 3342697) (lf 882795692287361060) (lf 50031738707979)) (node (lf 134702591025317) (lf 126455917625396) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 1022425976996937748) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 8560036925811680657422) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1597603) (lf 2089087) (lf 7010609506107596963860) (lf 1597603)) (node (lf 12013838499) (lf 16107217008) (lf 972886377069412422) (lf 12013838499)) (node (lf 105015911276699) (lf 113263388508236) (lf 105015911276699) (lf 105015911276699)) (node (lf 2089179) (lf 1022420481854636088) (lf 2089179) (lf 2089179))) (node (node (lf 9887797121270329483268) (lf 3260709) (lf 7969840199041750106134) (lf 9887797121270329483268)) (node (lf 3959775267) (lf 9297978755151535980574) (lf 3959775267) (lf 3959775267)) (node (lf 8412634141899923931268) (lf 8855401037858544992332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243913) (lf 8559955859918876213260) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10182981059645083369476) (lf 3178833) (lf 747685504442744864) (lf 10182981059645083369476)) (node (lf 1450033) (lf 9371783753541599313964) (lf 1450033) (lf 1450033)) (node (lf 100344827939107644646129676) (lf 1144040757646000230) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177933) (lf 6493920524759159963662) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094669) (lf 3408249) (lf 855775194840023078) (lf 10403094669)) (node (lf 34638307581975) (lf 9371900851529957670964) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726246480931749908) (lf 1022425977131155478) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 8560145012202737745934) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1237127) (lf 3260675) (lf 5903651740395191353366) (lf 1237127)) (node (lf 125906229436579) (lf 963882479503720524) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021045) (lf 139651802185806) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 972880880249536572) (lf 843875) (lf 843875))) (node (node (lf 9731956875) (lf 3375413) (lf 1044917583902015510) (lf 9731956875)) (node (lf 33538393350157) (lf 131951999451166) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486430125394151096454) (lf 9372026965513663807564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 7231817308207136849932) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 118209782145171) (lf 3539287) (lf 7010609512704666730528) (lf 118209782145171)) (node (lf 3959857203) (lf 8486430109994477797420) (lf 3959857203) (lf 3959857203)) (node (lf 13893197967) (lf 1022425976460066828) (lf 13893197967) (lf 13893197967)) (node (lf 17114734831) (lf 7231799294908138962958) (lf 17114734831) (lf 17114734831))) (node (node (lf 18144022421519) (lf 3473791) (lf 7010609525898806263864) (lf 18144022421519)) (node (lf 105015642841239) (lf 119858981978166) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 124804905173018) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443416757) (lf 7010438369321756573716) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1646727) (lf 3326221) (lf 720658409120333846) (lf 1646727)) (node (lf 10847144912192639614982) (lf 1080981567373705302) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140200551866551) (lf 125358956118106) (lf 140200551866551) (lf 140200551866551)) (node (lf 134705812644005) (lf 1044959921273897028) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5436219409) (lf 3391803) (lf 792718202181648410) (lf 5436219409)) (node (lf 103915728511117) (lf 7896161313535881281566) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270279) (lf 9372081009808703979598) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 792710505600253964) (lf 811083) (lf 811083))) (node (node (lf 5972959257) (lf 3514795) (lf 87967104892960) (lf 5972959257)) (node (lf 33538930286629) (lf 9372080991117006307372) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396716465226405969936) (lf 1022425976594284558) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057856689) (lf 8559982882616152113166) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 105014166282383) (lf 12080685108) (lf 891813887463702584) (lf 105014166282383)) (node (lf 11511025036863824265240) (lf 1035927977907241014) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14430036119) (lf 124805307826208) (lf 14430036119) (lf 14430036119)) (node (lf 16577781943) (lf 6789122476433113088020) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204357) (lf 2056379) (lf 7231916391796985692180) (lf 1204357)) (node (lf 10805829785) (lf 13690830853) (lf 104459779309630) (lf 10805829785)) (node (lf 34638576050203) (lf 8043708259921224646714) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584816600607743361050) (lf 124805710479398) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 13624254603) (lf 3522847) (lf 8560081966206000955414) (lf 13624254603)) (node (lf 12416524455) (lf 98966650126366) (lf 12416524455) (lf 12416524455)) (node (lf 97926090784102505085681668) (lf 139654889193596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 639588119074684940) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403111059) (lf 3227975) (lf 8560181047596826542106) (lf 10403111059)) (node (lf 16040583345) (lf 7600869300864496861228) (lf 16040583345) (lf 16040583345)) (node (lf 8043708269824413548682) (lf 9372081016405773746266) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194661) (lf 882782498953134092) (lf 7584194661) (lf 7584194661))) (node (node (lf 12550660251) (lf 3457387) (lf 1044925280483409956) (lf 12550660251)) (node (lf 9002857885867424759972) (lf 139650057355316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 1044959918052671508) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 8560081961807954444302) (lf 2007219) (lf 2007219)))) (node (node (node (lf 303109) (lf 17114783983) (lf 846758099980615700) (lf 303109)) (node (lf 1351717) (lf 1089656) (lf 8560262136579375169606) (lf 1351717)) (node (lf 9224227824150619963546) (lf 125358016593996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1761439) (lf 1022435875017654328) (lf 1761439) (lf 1761439))) (node (node (lf 112711552835723) (lf 3211559) (lf 855766397941694486) (lf 112711552835723)) (node (lf 12550774955) (lf 7822257243650597011486) (lf 12550774955) (lf 12550774955)) (node (lf 1630279) (lf 9298140910026889052236) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 6493929530858903093260) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12147957909) (lf 3293521) (lf 7010555469509138186272) (lf 12147957909)) (node (lf 1369155862660481040) (lf 117659287601196) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 112713499443340) (lf 1144052852273938552) (lf 112713499443340) (lf 112713499443340)) (node (lf 15906676909) (lf 7231790287708884205582) (lf 15906676909) (lf 15906676909))) (node (node (lf 12684894357) (lf 3187075) (lf 8560118009296671146032) (lf 12684894357)) (node (lf 93696104703966975552176150) (lf 9371972909123995729972) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 117112149942421) (lf 1044917583902171158) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131061) (lf 882783598464761870) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 335879) (lf 3383707) (lf 7010456384819777716246) (lf 335879)) (node (lf 125906229502117) (lf 1144026464464650316) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091061) (lf 126458065109076) (lf 16980091061) (lf 16980091061)) (node (lf 1892579) (lf 1044938474623098940) (lf 1892579) (lf 1892579))) (node (node (lf 13892837519) (lf 3522869) (lf 6789122479731647971354) (lf 13892837519)) (node (lf 90673421184014633310388236) (lf 7600977379558972555294) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 8486457150283939741774) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 6493974566855176880140) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7896026202252887867526) (lf 3277145) (lf 846764697050382368) (lf 7896026202252887867526)) (node (lf 12148170915) (lf 8855401020266358947884) (lf 12148170915) (lf 12148170915)) (node (lf 1071970524325265550) (lf 1044959917515800588) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911055) (lf 675618015605342222) (lf 16040911055) (lf 16040911055))) (node (node (lf 34636696870935) (lf 837756401035460638) (lf 7969840217733447778360) (lf 34636696870935)) (node (lf 135801968320663) (lf 12214796342) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104419007622332438) (lf 1044959918455324698) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147479) (lf 675621314140225556) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1646725) (lf 3260687) (lf 6936714444521079078934) (lf 1646725)) (node (lf 127005875298467) (lf 1080989263955099748) (lf 127005875298467) (lf 127005875298467)) (node (lf 17114325175) (lf 138553095848026) (lf 17114325175) (lf 17114325175)) (node (lf 9003074085041039229124) (lf 1044959921408114758) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10805715085) (lf 3522875) (lf 6936804518712649908250) (lf 10805715085)) (node (lf 130304812884133) (lf 9298113863140357341214) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638143177) (lf 8486529211176512684116) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 6936804511016068513804) (lf 1958125) (lf 1958125))) (node (node (lf 12416393367) (lf 3457381) (lf 8560036937906308562980) (lf 12416393367)) (node (lf 93091568025198314593337380) (lf 7527109350565335220276) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933395) (lf 1044959917650018318) (lf 5704933395) (lf 5704933395)) (node (lf 132507124990128) (lf 7010483402019495477262) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10671579287) (lf 954862086109429812) (lf 972878680756518968) (lf 10671579287)) (node (lf 101717107974313) (lf 1144014369366933558) (lf 101717107974313) (lf 101717107974313)) (node (lf 66526426882133) (lf 1044923081460310048) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147481) (lf 720657309608706068) (lf 8121147481) (lf 8121147481))))) (node (node (node (node (lf 1204359) (lf 8389500989) (lf 792714904452071444) (lf 1204359)) (node (lf 1319057) (lf 14228185172) (lf 7969885260326791331908) (lf 1319057)) (node (lf 94905178124558541550600218) (lf 7896161328929044070458) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020317460381850) (lf 846773493613166640) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 11476885643) (lf 3277089) (lf 828744800177422358) (lf 11476885643)) (node (lf 15637749925) (lf 8855247890182446678046) (lf 15637749925) (lf 15637749925)) (node (lf 125907571876035) (lf 9371873843126332932172) (lf 125907571876035) (lf 125907571876035)) (node (lf 8781695141208057757862) (lf 5903624713299868942348) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161240211) (lf 3375437) (lf 6125057710773940551712) (lf 14161240211)) (node (lf 12819161231) (lf 100067101294636) (lf 12819161231) (lf 12819161231)) (node (lf 44535388872717) (lf 9371981942711529554020) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 972854491232206860) (lf 8389501029) (lf 8389501029))) (node (node (lf 14698111115) (lf 3359091) (lf 8560081975002093977638) (lf 14698111115)) (node (lf 9002857885867424645268) (lf 8486430114392524308532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51133264076869) (lf 1022407285433204758) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023603) (lf 7969822180245194080270) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1351813) (lf 8523849849) (lf 882786896194338836) (lf 1351813)) (node (lf 55528894308389) (lf 16912523388) (lf 127550328897616) (lf 55528894308389)) (node (lf 33539064504365) (lf 139651667968076) (lf 33539064504365) (lf 33539064504365)) (node (lf 14698602703) (lf 1130531062167699512) (lf 14698602703) (lf 14698602703))) (node (node (lf 7527046280383705464964) (lf 3375405) (lf 7305793441184017317910) (lf 7527046280383705464964)) (node (lf 1400971) (lf 9297996769550045495326) (lf 1400971) (lf 1400971)) (node (lf 98531217785703672605851654) (lf 1026932873280389196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 7231799293808627335180) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1237015) (lf 3424597) (lf 8560081971703559094304) (lf 1237015)) (node (lf 16174686381) (lf 131952938975276) (lf 16174686381) (lf 16174686381)) (node (lf 129756131000460) (lf 1022401787203895308) (lf 129756131000460) (lf 129756131000460)) (node (lf 9298240007367613317292) (lf 5682272792713718054926) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 103364831690900) (lf 3416479) (lf 882802290162434096) (lf 103364831690900)) (node (lf 101717107957911) (lf 9372080995515052818484) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 1022407285701640218) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564565) (lf 972855591012335630) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 598033) (lf 3260681) (lf 8559982887014198624278) (lf 598033)) (node (lf 8412526040113556504708) (lf 1135020364855738446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576148511) (lf 139652204838996) (lf 34638576148511) (lf 34638576148511)) (node (lf 59930430971941) (lf 138001460723774) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 2214731791) (lf 3522871) (lf 720660608143589402) (lf 2214731791)) (node (lf 97318390292645) (lf 918821193455861790) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028807) (lf 8486484171881704013902) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 720652912367501324) (lf 909421) (lf 909421))) (node (node (lf 1677910037) (lf 3391835) (lf 855771896305139744) (lf 1677910037)) (node (lf 12282388627) (lf 8855464070661142249516) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434513) (lf 1022405085873045518) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 6789095451536813932558) (lf 1974385) (lf 1974385))) (node (node (lf 10551816850933027127310) (lf 981871589245796382) (lf 7969849224932702535736) (lf 10551816850933027127310)) (node (lf 9076626847213796245654) (lf 9371864823832450269238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384967) (lf 828750299010629664) (lf 14564384967) (lf 14564384967)) (node (lf 8523800631) (lf 6789095454835348815892) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1384601) (lf 3227925) (lf 6936723451720333836310) (lf 1384601)) (node (lf 2751782949) (lf 1080990363466727526) (lf 2751782949) (lf 2751782949)) (node (lf 13356277955) (lf 15301804132) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 124809066020952) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1204243) (lf 3309885) (lf 7969822186842263846938) (lf 1204243)) (node (lf 8707709976289488486564) (lf 8486529181489698734110) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107537483) (lf 1035944470581657684) (lf 6107537483) (lf 6107537483)) (node (lf 1941675) (lf 828739303424589836) (lf 1941675) (lf 1941675))) (node (node (lf 14563877013) (lf 3424615) (lf 8560081973902582349860) (lf 14563877013)) (node (lf 101716973740197) (lf 8412553066105004310580) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107586627) (lf 1022407285298987028) (lf 6107586627) (lf 6107586627)) (node (lf 958515) (lf 8560009904213916385294) (lf 958515) (lf 958515))) (node (node (lf 105014031999119) (lf 1144013270325116980) (lf 882808886426894396) (lf 105014031999119)) (node (lf 101717040857240) (lf 116560715481146) (lf 101717040857240) (lf 101717040857240)) (node (lf 12691900403601361141784) (lf 846766896543399972) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 8121032793) (lf 6789140490831622602772) (lf 8121032793) (lf 8121032793)))))))
set_option maxRecDepth 524288 in
private def p38289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e9e0b492b6a74b1ee438f864d101225c446789bb0cce0dec2d48822a7472354461c99d11854e8601d80410a7d4e7e280924ca73b0b84389539b8ea21dda9ccc46f270924ae4ce892aa72f069c0de539586ee25de4bb899d11a94e4e01d803f067e0acc180539192ea26cc460538f8e0e1dda935d26b0f194e361208e00a71709fc70d536da6da019a9c4c30d062a10ea9c3c06726da02ba9c2c74f10794e0e3a6869ca7031d443b8497f92fe26cc494537f933a25da438c045136e21c4063537d88ca2f02064c04501914dee49a899b113d21764d5885d00cd4de649c820d1206228a9bbc56d26934d24033534f80ce4d3c121537592ea26cc4e04887936e221a9a8c18126a126864df89a10f194d7e9af8b2908822c529afc443088a2dd2445c20d26be222a9b9c0eb04294dbe01c85a726de04ac9b8c95310fb26e443e495592aa26ac9b5536f89c617fa9b6d35510b54dae44e8214a6d304040a352a982f2054a433d2a910cd236e4d988daa6cf1f044d1c9b313461e32468c9bf11a14d9644c9363936e21c29b0c95526bf26ac44e535d981a11845ec535b913a08329acc7e10ba24b24344535792624d564dc8866a6a7060c9a8c0fb01094d3e455885aa69b23bc46c485f80ce217c4ab5349a69221729a5c955269326ac4995347868e02129a2c04d065922b64d588aca68706140425341867e4cfe3a98328905b2044416533d883e4ccc30c533b8b16121c266533987c60f6c08b817702a9172e14382428b87170c3ca85caa66f121c23f85c0a66b0d8c1b092de92cb204c3ad8964a66723dc4828966a663204c3f3875510794c863f29320a587205496142af85560abc121532f90224b0a974d2e9107925264d98948925b25bc496532d920a23da4c0c99d13014b16407846125894cae407835108be106a994d269137524964e48924a597193c965532784f20c9a992c0f501b14c8e38487a70c3d4c860a183baa63f12ec344531d894200c298dc453102e20aa98cc6d5262f0a8420253158a0a14d2989c4f501094c463518770a61f14242c2861ea5c3205c923843924920d841b192e0a5af205c96b530d913e4c2e42f8066a48f205c38882c10586491a984c89d11cb26ac4725307853e1b6a474c96d11d14c162bc85d2a6071a5c36c53018e5e1dc2974c79f0865265e4cb86f48a1f1cc428792e8937b1d4c192485390a626f297fc2bd0e254bf696f8712a5f712ac29a4435832e10d297cc7970f56171297ac73d25e94bde15b845125eb02f4181495d93922572979c4cb24894bc63e38828a5df114c40b925aa5db045c0ad4435902e0d6c2368434a5d7161c2c48030a5d31d44389450d8a221434018499185461b62346c64f0d192596239883c90af215c4c886f490ab21544b252e78c120212972c0bd06094b8e4df895ea5c314542898030a5bf142c2838030a4cf499c4af52dd8142122408f8030a5b74b344e652d98cb2196c0184921933a248296bd2d708661e5c41452d7902e1bfc41552d58e7a4a52969c5750c421842968c2bd06514b3e32a873725294b364d9897e87ff0ffc37a52cb89761a32964c981133a252a963c6f512c626744cb52c586a2106a961c7c7104914b6308852d258325744e4891ea57f25744e489baa57b1d6413d52bb821e04f295cc75924e94ade1f9806711ce217e4cd885ea56b0d7c3d6811b07b94ace23f84cea563010404b8531017d4abe01f8293045609721cfc3c307f50e561ca8797073d4ab60b381030252083c955c87d255326e444d4113822a044c3d652a786aa10ca952c1530fe20552922c7ef248917862ec85e10f594a8e3b5856ca543047c2d9861b0b294a7e01e817d01094a0e34b84f125051a6632b86990e254a76115825aa537014c242850509994a5e94b916909c245c294cc7350e5e1b5a8b1d16322da13648b4516389be13948b1454d8a9a1214266529789d213948b25243a4864a5c268847f0a694a5e2768534a48715349215295902e0adc3895293830a13dc94652918eae4a3e2828712a5030acc9404001801a00042d38496a23f447c899827f2251447e142828b223d4a0e0289282a51b014414b8084a5171d6c23d5289851a0fba943c1af03663fc2942c5090e254a0e13d802f09a14a063ac8326a4ff014c2788084a4fb1d9c3b59170a4f7195c40987e70f5949e60d481ad073949de0da81b9073922ae4dc88aa8033014400c527585260144115827aa4e7244c87b81ab1ded244e0dc81ad1d99006613d8019010923b64db89128eff20243be8615083a25743bf88571376208a3bec80911da23d442b88551376259430986150efa1b8c411527190221ccc3e28826a4df202c3ef8465106949b693688231376215c476899f08361bc43c6526d8dc21b943c6841b24d7268c4d988f0a4d32724476526790a6272a929c64d0f821c8c929526586aa0e7233bc6550ced498e3f887aca4c308dc92fc32f05a9497609d81bea4b71ce441552598316108a0eec14303b9495e32a84ab0cfd49564e588ef937e23ba929c2410ccd494627a86da93271bd44e583ff937e264a1fec3ff00fe0ff2927c3510841493640685750c461842925c80d0316107a4e3c9c9138d20b63e3882ca493187c3d58438a48f187c2c885930061491632b875904f21a82921c48509a91b5603c807f06911b4e36980830da9) (ReplayFast.packedGroup 6 0x1c7c4b1885526fe27143328823046e10f41ca5425929a2652a11c7b30af217dc97454218eaa1f9c27784f70d35507e3aa87e70d421a6ca0ec2990db9506e10f864aa833125c4888066a82f17dc2e8541590a6251a974c49525d1504e2fa8806a823045c0bb8152a81f0a9436b540d856e10e2a05c2a50db550262268438a80f0a841fd49838a0215e44be898325c624b44a686190a9607542eb540590b6500e45d8266a8031e3c3ce85c4a7ff0ca419582bb04f54ff62bc85f7249a4fee2e893f9929225829fbc2bd08654fd69f6861491ef118c47b93d0a7e7216c4668338a7e31a9c951c72125454ba631092e9132d4fbe4e592e3132d4fb695f8822a7d71c9c41153e9895617029f3c84b10e54f963e58676a7c712ac2c186010f96170297dc73525f54f8604c9324a7bf026406c53dd8556493a9edc6630b564f664a18978a79b1c7c33153b98e6a1f2c2558676a7331ccc99753899256258a9c3c73910494da62bc862526b313fc30853518536098299ec7330f8a209299cc575263f140430852e98b564b9649f8960a5a7045c0a9433b90b6233419d52a3892a198a950c71f10454a1e15186da925324a44a485d0a4db11fc268499789fe265a92cc033270d493e407933c8a5b20342965249901249b2921c2ab279927263279358937f41b499c49b98fc24c7a4dbc81325d126ce02992429363139c95149ab902e49224d4c80f24b1269e32793b8934b204c9cc499f902e4e224cec04726d1266e1509350855f00dc15745cb806e172a1cfc177073d266639e92e4932f2034969400189c600024c5c1ab250d17662ec92a0883f203c20f46638c9a198a094c03502511a263278688848b00dc1224247806e091a121c0370485126601c8498892f00e424b449b8072126a055c033015502b601980ac814f00cc05340a9806602a2057c033015d05260238148828f011c0a3414b808e052a0a2c047028904b601a812c818b011406240c7808a031a066c0450199032e02280ca84d30124134426b809209aa133c04904cd09be024826e826300d4098449d80721272136c04904d904be01a812e825700d40954989901e493a25fc04b097d130602584c0897b012c25e468b8c9e1a2a49ec9bf127925ce4df8972914b27244524861939221824a2c9c91289004e4cd8012921b266c48648af933622ba435c99b10d525be4cd898a9197266c4654877933621da49ac99b126924664cd8918909b26ac426491793562622485c9ab121522e64d588b890ff26ac43f49059356245a46fc90511bd235e48288d6918b24144624897920a225a4a6c96f1299250e4b78942924725bc491498f933a265a114c9b3045125d64d989b091a726cc469493f936624fa4b5c9b312e9240e481896a9223240c488498d9206263a4adc90312b524e64818938923b240c48e496d92da263247fc96d11fd23364b688cc917725b445d48b192da22c2425c9b9109524264dc890891f326e447c48939372224a424c9b7109124064db8900916b26dc45a478d93521e324cac9a70f19229e4d2878c914b267c3c646f593321bd2431c9950de908a6453822890c32294114406790c6019a42dc86100cd216642d8066909f21640334013909e004a428c8510025213642680129097212c00953d7892a1c843df852f014a0c149eac2370ccd23de47b890527a7274c41a53d188c6062c20e878b1016107c37987850dda20d44afc9cb137e257c30c441b901e106a211c80f08451076407841c8843203c21048239012208a41ac80b1069185640686148c33203430c4611901a1842309c80d0c25185e40686168ccb193433246678c9a199a9dbc053276d4ed602693b4a75b19649d652a9809e4aa29c2c81327094c960269324a707195c9c153cf8e5e4e6a97bc73d25ed4e8639793a0a677014c99d534185664d02952c04f25494af602892bca5e3204497852bb807a4aea959c05325654bb602792eca4b7204492d52a7902e4a9a2a6c0530a994a76149929ca5070a64941427b80a209ea268c05309a1135602984d4899f014c26744cd80a61332269c05309a520f6409883c84b700fc12d443b902e10ea30fc8150c3d20a64088828846b196c11a448b8cb2122a350c6570d410556027815482af013c0ab415b809e056a0acc04f02b1036602680d8817f00ec05f413d807a04f20a9c04f02a519e632a86788cfb195433e469f8cae1a7a34ec6570d391a6e32b869a84b300fc12c4261807e098212ec03f04b9097e01f825e895f010425744ad808212b2259c041096512c602084b0896b010425a4433902e10ca21bc817086d10e640b84388cf7195433d467f8caa19fa415c8111055209e4088826904b204441253b190124ec268bc8091a2d4c3e40a930ea7271cc49c95323902a4c8a9e6c44303161df492548499092004a9e5c09d0e2546c63b391b0a7931d9484851b18ed646c29e3c4d10cb2121c3d653c58b1a163c01853c38e164f0a9b7c16b26dd4f0e38480a325b14f0601680250a2d4efe2448517277b00942ca53bb838a06fc04980bea7731d1c34553b7890a133a9dac09d01b14ece185830907b54ec6406880f18514ebe391824105a9345e406880b1a2d4eb627784f309154eae0c283faa1bb322425d8c6a83cf079c325506d809e01441f14f799ef241b40ea90dca753438483881d51ef9)) (q (ReplayFast.packedGroup 6 0x10eaaf3c7650a8d57961a687e51149578e0bb8158a5c3186c970536b90ba4daa948c657252157862468662aa6b0ad415c9534a4af1f2c92b48c781ce0cd40539355118d577e1ac8113073957763f6869aabb70d6c21955d98d8e1d343b855d78ffe16aaaeac98f114d574e9bf8962ab9f573c29755d18cc614acae7c92312f1573614f8260ab9713d425a55c9869a2292ae3c4f5095d571625d89c8ab87204c3f595c186a61eb2adfc2ab0835077623281dcab7b1e7c1cb439389561cd433f83930b9156ee12b873705fd56e63598662ab6f0d640998398ab6b0d5c1cb55b38b0a51a2ad8c13b0b854f5624693d4ab5f12ac2e454838e6e520aa7ac1d52a594a6e26884cd253653d2ad6c1572b57046c08c87aca97314143ae94b8ab5300ac0f4817504e6054aad3c1790bce055229fc53f0dfa14da9bcc0ed26f2159aad2c361058210e2ad1c1292b430fbc4748882ab3f136423e812b2aee125aacec68704d1566e39b8678ab3303b444e8933041a159c0e385412a55565e00280a8a51f12c42568735251d565645a8266ab2700cc074884e8aa71a3c2a984ce8d271a4c2f284d0ab230394019804702025526aa48858ab1f0a940c29564ab1b1bfc388853aab1706040799312800300040545589871a04f2ab3c4f50e5e559aac3c72b0db1561639a872f2ae1560e3e6867ea53313c434b9299251e133aac0c47d092d55feab188a8aafb020c0408402aaf713c426955798dee1c1429d54b98e7a52e2abbc911110921c60478870aaeb137c42e55738fde1d6413c869c87c31bf438882fe87b30f843cf83d8aae30a94a65556f82d604042e78148aadb088c02d805d117623a4458826b07e21a9c123556b8b6616e43d655699302229aab3c669095d55961ab835d0801558e45a8268aa3703c4a8d55618ce212c2aafc11d0f595576080812aaab719bc12e55598ce21b72122c05f00ca135c12255578252555600580a6aaa71a4c36c4245896212b432e8519048a22b443480aeaaa30f2c1df87acaa9f53a4095554d820604aaaa5c8892a9321f40955547801602a2aa2c06300ca091ca9f8130aa87091caa0c26b116a22a2a9fc8b1110554f61d5822304d554b6044952caa774d5443955398e6e1c4c1738678aa6f2e0c5c58625172954d61ac8030aa670224064553180be01941678334aa5b031ca968872aa5f19b42dc84b0aa5b4d54054552b812203c406c55298f521e6c1ef552785360972a92c7cf0276548e1cc839d2a430a7412d531380824c4aa8fc817102254769af8b95168610fc606551b812202fa5d5c7bf0f821ecc5d555199682110c6054cf58af215cc67a55178fb21f5c5f4551581c2037c89d551382fa0e242025511811e031aa87c0ed01c63dc2a86c035007200dc800456b850209b22b2c56500be15aaa85c17d073938667398e190d0e3a0aa84c5a30255541e1e18158aa0b0f0c0bb8402aa070484018526d89da49b2a80c223048553fe175825aa9fb12dc2eb54fb902e0d6c93141e18a8a0782a73c35b29cd53e60ba8158a9ef04a443e8888a9eb1d5c3894f7783aa3ddaa79c43b06c6056aa78c2bd294553be145930aa9271eeca4954ed88e60af44b2879f087553ae2b99490a7d71eec9f554d186b611bca6894d2a9571c84a5554e990d62202a73c46b29cb0af421d54e389fe14baa35c47328d5538613c83e2a9bf1f9c4b254dd81d215bc9ab80aaa9b7045c0aa54d9869a0ed2a6bc2b708a210caa6ac1430769534e3f5846f10795346383843aa99f118c60454cd8f9e1eb2265c7570fda132c34d54cb89ee1b72a64c2410f821992a63c34d134553163798422a98719344d147858f0a20d2a60c7c9104d52fe3ea89a2a97b0acc18154bb85660ca2a5cc2b30e2552de5ea94b58fd611dca59c75b107952c60c58420a95f09041bb54ad8aea184aa55c4950ccd52a612b839ca94f1134a52c3552691528e22692a6a8bf04eca2f54a18eaa1a82a42c35108be5212a4fc50d0e2552763778610a8ff1ef4393947ea937024401854998e8e1f8c4e6926ea92f03b410a54958e9649baa49c725104552460a1948f8bee174aa46c5f70b55522e39293eca913050c25d85d6a90f05cc0a9548592ce215499689d113521bb4937548384ae19e2a40c7df12c221544d189d10dce49baa3fc44510451f8e32787e3134551f63e7813b0b8d0b0e1618436a6570aac221932aa61b4c34105547b90ba21d2a3cc351264151de13186a0a8eb050c98254738e220c0aa38c1430fca4c12a37c35108391df63be841ca8db05e40ac41df83be225c4b3546b8eb60af44db4233846600c2a34c7cf02761712a33c7cb09da12baa32c5c50b86518e3e584aea8c3160c2e2545f8f9e0e62a2ec1810805516e1aa8398a81b1144a0642f785ee1c4aa2cc17502a5505e2b99416a8af21f442c545584ae514e39b867ea8a31424a1e544f85560d3c210544d8e761164413544b8eba1c4aa24c5730b55511e214847aa88b142430f5349857a10e22b4d3490ad1510e15b92a6a883120c256543f830e10eaa1ec73d017a14eaa1dc7c3134550e64828932a86f4dfc331543589fe4f760c593dca86712dc2e85431892a1c843df85730b56250449d937f128a198c2e886a3096e1a6aa17c1a125c150b63ac869aa85708bc12c542988fe133298ec13b06ae4c742e454278f72) (q (ReplayFast.packedGroup 6 0x96c96f873d0e255cee9b180c8816f42b423f973b00a6010426b8da91b4e139c27490af21665a6c338829f0d26554cab5822f04b602dc018573baac242cc27490acae7300bc12d57378ea214143978712a8cf50042e285c328ce17ca9a6c72509fe189429543bb86a20eec9a6841aabf713842cf851b2bf6125ab9ac7e927095cce37986ed125626042a387650d115cc63ad847910794a56a0692952e5f06740cc92d8a893189ca24572d89fa14aab94d72909590cae396932e86470cac3838322ae5720a43e48b92ae53563494741dd83ba225c4e9926e8a6f14dc29d87352bf95c9e1ad93f6ae4b196432a84b0ae4703cc9ef572182ea5a062f596810c3d5c7e39782a3262614d2b8ec74d0d355c6e25d86a71391332e0808ccaaabb057caae571982ee0f0c0a95717a616255c2fe5715a85211fc9475713a6aa5b52b88c4cd2d4e1342aafc11f2abd5c3e291970981125c22b86c6d324af1cd492b570b83e20362b84c0dd01515c1e1738712ae0b088c1335703807213849855635ac6a02a2b80c4ef01095bfe0479696adfb1ffc2ff56fb923a019ab7cc1c904195bde10080d8adeb226410656f385660bfa183c4f72ddd0bf617e86ff060d554e2788025003e005c015802d2ac219c4975825d06b21f3caa987acade3173430556ef83065a2a348c6910ea61b6ab76c6710db157eeafd85faadd71304b44849aac6f58dc44256e98d2e09eab73c4f509615b9612c960504b95b8e0c296e189ee182ab6fd2ab04155b7623f84ed09595b6e074851f01515b6629180a8adaf148cb6ac08b015112f626d84bc911705840e4888b028d5b4e2c2861eaa9723a44474ccb82be552c66556d183c6536ab67c08901ba031ab66d5ab02a95b2e0c28402879f0f3c1ea87acad9313bc26656c791360852b62c1012cc95b0e0f9968cad830f141de87acad7f11c4a9556bba6aa2424b5d56bd854a1012b5dc525092e00340545575809655d2b5cc017003e0212b5bc015003a02121c7c38f06fe1eb2b50c1f72d41555e9aa9556ad6b149405456b3890212bab58c9a112fa1a32b57c04b08fa5062b56c2a50db15aae09e838107221eb2b54c47f24da1334b53c7570d395a960b3954cad47025404b8712ad43178cb46569f806a085444d889d10fa5a7642e800702555a6e33884aeaac313d4ab05699904218a2afcc2932bf15a5e2a280c6ad2b0754062569383aa5442aa4c0352a915a4601a816b09ce5522b47c47d0d0e12fa055c0890a3e02aab10c7312c415a360bc94daad1700ec07b8084ad13242448a5687890612cab42c72b27015a0e18683190e25567e08185a92b3d5a060fb94daacff173c0a342dd82060dcc09442d385a61b9416e567d89e21a5c9db555989ea55629b0c20d26c217eab3dc66f255d59e60bc85e302a9500e1119402acef058408481c911160512b3ac1032ce705ac2d1937182564dc42fd45eb8bd6046c0aa56718a9e4ed2b37c117255159b62a884ccacd709fc1118246acd30a9414e8678accf15449ef5665841a4aac095566389da1544a1456618072138c985565f811e0312b2ec5cf1b7125ce4b9897cacb7026496c56558e165952b2cc04f00a254a26fec463152d362e6c58dfd1c5e0dd46c3565781be35c2b2ac3052a4e0c0a67bc6ad19ed59263438b9ea717057c665c101028907be3cd87a903de07a41f14c7b8d5a31ea654c657271632a424a8ccb198b1a94662538b8d661a9c661849519f93836b248e6f09c239f26fdcdfb27163832a80c3752a01594e440812aaca300fc01d8304ac9f022c05355278caa196ca93564d81de03846b84d8bac9a362c1b78d7eac9b0dc41b98e00aa170ff4a8584029bf70a2c1428dfaac9700e401b8e02ac9313a42728e66a69f088c9a75645ac8a2162b23c0e501da3542aabc87d2aad591643e8130ac8700d401c8d8cac830e34b094d63809201146b1433b8ed20ceab1fce0f1c560a0470d4e0f851e0a14707561d89de5872b1ec10326dd58ee4c788f3084158e603d8079080933fe0408083080932a632a86571a02329667d86a519fd328e6548ca50d4e328a5ddc6a5190d2ee65dc8bb50d4a2eeab1bc95b0bfd58d6433820cac67136c42c56318caa195c15286d901021012b09c6550cb6584ab17d269119d37166e28dbf06e635eab16c161028d58ae0c28404ac53012c0238dae9c6f58a43ff88011c6d58a671e88031d05589e27b86d8ac4b1bcc30b56238caa196c14f825ca7b71c8424a93daac430d1c3bb561f92da216ab0ec6570cb2177c268560f807a583ab0dc06712221272b0cc27b0649585e73e876b1c5558569578324ac270a7412e5611867e1dcab07c11101264b62b06c7931049582e4b3932d0839066e0cf819b0061520e3e69482a60713c4981485f90be17eab04c85b11d24a22b03c6f70dfe0ca2b02c7370ced580e0bc85e702ad58060bc85e72bff13bc305530385324c0aafec47f096157ee4868956a57717b42f887ac94530a5c13d49f182e64aea4f3c9f113ce090451455f984560962afbc7c7270d57d61b082c1086557ce33f829f0ced57c639a84a30cfd56e63d995b8abdf15e430c55d1892a5742a66c6570fda522a227c72d089e5302a45c58329991dee9b4862529151de63bd86f70ef151dea3b83b89373193c4dc55ed83b63dd2af5c17502a957a63d5861b248e) (ReplayFast.packedGroup 6 0x198cae98616af3f071407c93baaf3b3ea48ab81cf21615e6e1278030ae4f11acb935799890212b2bcbc4712eed5e5649c8566af2705fc09e44c980a6132401857918d4a34c2bc7c17902a953863f794e0a3ef47dc81585a723d15e362ba8616891312242ca578ba202168c7ef57898f5610ac30f5787864a4c9419655f3abe61b6c33b468d8e9212ec4c1868caf0b00a42ca5783901a15d44d057818cf2494433f56b18e6e0ba433c867f09ea4a1a4a6c7e50c9e12ecb588995075e25342eb577f86b611b421d577d857a11c421d577b854a13c436e57798e621ddaadec78f2b795dde15e92a6aeeb043c0aa577386a2062c2bc926b28dd5dc63a9833f0e621dcc17f86a32edf08dcbb5576d857609cc11a533baae64914278933b0a9a187abb5c71f0f721992bb4c27704695d9ea858396aecb092c11a576386aa50329eac0bd2b1a14fc9ea8998aec3144c28a819b006204cc0df575f8e620adc17f563b901e58eabaec2a50db95d06a6987072e815d6e3a982b3067e1cc419292af05fd5d6615987310e255d5e92295732eab13c426657538a0a50f2ba8c35b08714fd627f862527e95d3e41588290dee1e3c41e574d8e421c8c5a355bf869e10fcadf57438f8223cc478937f11a61994400837699ef1acc67b56b18c9e5ac2b4fc1672d3d4a6614c9298ad8b1c34ba150ab82ce42aab57c1612d895aae26c96ae82fb05f4b55566582ce5992ad1c1692b4554e632a9538a7fb1f5c9fe54918fca5242a40c80b290152664059498a78f014c9e3452d89fe14b215cc455057142a627590a8a8931eeca24488b8212222ab5dc0e52d755a560479694adf30584b7c54f581ba53d2ac8c1612b210e4e3e68392a9d71f94a7552e98f7e4ba2956c03525595d161a89744ae971cb4af8529b82d24a6a16ec16905b95bfe07196fead2f038cb4b568f89ca5a3a348c2990d215aa627696a8acff0594b3f40ab81c602aaa80c27f2a015d260b3812aaa5b0374a96558b854a562aacec2852b3908a6329822890c3194c43049b181de26c2b6bc0f92dad577e0bc95de8b7f0a7c2df5403853e500aa60c4572981556e14f955aaab30a7caac5747854a4eaab4dc4f52d355ba614c96e8ab731c5cadc56558df25952b33c1fb2ccd56260be958893731d244dc55d98e565762a97c4f52a5d54ce06e9532a9ff0a6ca7f551581c65452a87c0ef2a1d541e0bb9506934f1f6c4d3499d82be26722ecc4830bb126963f589a4abfb13b4afe54558f9a5152a14c4ed28514ace27692b2a53b00fc94e475d8eba035c19657458556118420d5743aabe02840d3574188de576a845c35921155cfe96f9335033210e29b8c16b26e152f619f94bcabe3116441542178432085c04242b98f9a095c4cc95f105720ad4018835902660e72b9ed33308415ca63f786a0a6870a849a157158eb21a7ab76c4af005202fab6bc29b05d60d22b3ec29b04b1577e2f48156ab6b139c077884e8b7f13d4b7645b78b6e16fc3d6558f8eba54aaac2c08300fa0baca7f957f804e02faaa2c08300fa1d4c1a4550983f64f7aa33c75d0aad500e338825ca76f040c0b59508a1530a440b8885c892f1cc43ba40098072242c42e8009092d02de05b90a909c242b294dc373026142ae2d496649b53507c36948a18396597a05bc0b72156136c85646c98dee1c1c17f4693916222822edc023095d154e050809f0e250c1e15d80308467160ca3340b79b5242b427390af08fe135c27490b30d26369c11996dd2ad60c1c08e85bb1f9a12bc334865d0b2e02dc83b80530082154c01880a1013e176c3894307a15a139c85782332dba42c42dd8fcd0b2e018c02f9055020604ac440886b060e5b5c75d4307816e41dc85684e7215e13a485982332dba165c6d4847f09ae1a4c6d3956b095e19742dd8fcd0aa619a4a97805300820c1c01896a30bb71a3c2ef926c8aa70884ac7954506e64262183c0631f9a4154081812b110222bc26b869320ee36a46d3802b004a577c1af830700f60a8c2a983e1017d0c1e9d596e9213241fc122c3732cd508ce23f84d7215a139c85784e9216654bc34980b720ee014c0208da91b4e091429885330bb6165c2dd956b046603fcaaf8553060e06fa2a9d0551f9a018c03284d71b52369c14c82a520fe42641118373025a21ec4419363116a500c1d290a70d923d2c2a9831d0e251b2602f806509ae023c13480c90d021504267423380a64a6c04a82328bb70914299847f09ae42b427390af09d242cca978693016e014c0208da91b4e57f42ed8fcd02fe044c09e80bb016a4c4c01896692b69176e85684e7215e177c26b95fd0cba13a485984e7215e02dc83b80652dc649b484c86810d2e0dcc83f8537844655fcb35424588fe135c85684e7215e13a4859952f0d2602dc83b8053008236a46d395792b1a561429b95fd2e525c5428593b72cfa176c364907f0f5a088c122817f022604f4845c3570061091627390af09ae3aec05b907708fe014c0208245059a422c9a981c4ab0b02dcac68ebb215a139c857907708fe135c6d48da70b7612ac7e695852537177c94d55858b2e146427490b309ce42bc031805f09ae1cbcac2909906e604c4440886b015e0b34845955385461b7205bc47f00a6010426b8da91b4e02dc85684e709d242bc859969b0ce20a7c34995612ad608bcaa995792b1a)))) (q (q (ReplayFast.packedGroup 6 0x63561c681c4b1a70444bc958d18e9a1a7abfcc64d092a5fe2c67c0b50a1614eac66c17302ad53661f594d8afe31ed432697f0ab071f34ac158cb8eb25772bf2c74d0fda1b1c34d478d8f6a1e32a3ac7d90bee51d2b12c351101a062cc5797e52c494ca6221932b2652208aa24c74d28916326c579800b18f234c1bb57df8f6a5f7abf8d7af2fe163163c79384b1871184c5158b588c20d44c5a58c185320c8a108c013042152764e089bb13462574a4e4211913e083e107805b042125363a4894cb17f56ac0ad58bd86460a649ff54498e565122addc2b32b7562ee3738834ac4b589421158b9857a114c0cb8436b16f203c15597c189fa5f02c5ac5750e9620d44e5984d087a20aa9f8c7b527e162ce22f8351101e15d40c598af0c3262c637986ef24d626a2c57c45f06a2062cbed58ad8d5a1a22c55c7230de962a69c893ae8eaf1fbc3ab58a7848253244bb837aac5f0d3c1558241084258bc1bd58a588c661344e58834b0db114cc3643ed887e0fb2c51c72311ad575e4d189610c214b962d692e50c21235e1a7843f2b7e0904ba1478d892a575c95143ed869e0aac3e9880b0c9a1c8c12088a70f1a4dfc46188d729924ebc16d83770d761ae407383ed27e562863e48828b13f1cb4415589d81820cb2c4dc421313349a44b858978f92115c41454498d8e1dca9ecc49525464f64a2458478ea620543979846b12b1c1c18158938e5619dac48c2732f0d623e35389a6b11b1cc418157f58c9e5fd2c45c6a7299158261469608b11312cc27c5887a4d252c2c42c1bf038a024c0d3588381e60362c40c0e12cbd61fe11787acafe70d74bf9577185665dc2c3ec7110a261454b288030b0f71cb44125879808200f4814587786a261d6a75857330e761344a35583af36560ac38c3830f5961be47786f107fd61b641487950f2e068421c986b8e22187ac34c03f007a0e72bbac1732ee9619e3a7872d132e258c9bf931125456196ae58770b0c74b8ca4e5861935e613640788ef30990c1e99183070c3d617e3f79382a4cf499c98f585d8ea64bfabacc7532eb1616e32785012fe96166409875b25fd615e2269740b0ab1ce4a6058538f26209ac28c1a1248d613e0c59106b09b1bc44d0584b832e539ac24c45525e9611e284944526460c1e2c88593060e1c4abe7c72f2f9d61161aa844d307d610e7d690bb039e457a97ac33f25e961060c597b0a9ef04040af94f696c3009403c80be96bf2d7c3538b60b07f11cc9fb55c98fb25722c1ec353026e0fe41cc583b8eaa1a6ac1cc4f3096960de399867eaf37010401f867eab075e6cac152e98aea4ba2befc5732fbd523e2b9948eb06b1cbcc19c5090a7560c60d094a6b05f068422681c0b05b193c3a48501131d60ae3639572a97f193ca5f5261a4c219e2c14c013110141b63cd835b08da5dfc0d2906d03464b62c13c87f126560960bb93169973189c3118cb8b0270d443dd98128eaf1d5c34d5823826e5dd23c4c7bb101215ccbf146f18de21e2420d58138ae6604abc4c2bd087610dc1b083632f121c1428a85132f0e014401858218c4652b2bc6c6232f1950261aa9408b03f13a442e581d8f2a187ab96c4952e59606e2748566b03311c421b581789fa263ac0ac8ad10d2593ac09c7e52491604602880530d41603e38883008d271a4c123580da6ae159ac05c451285d602615d8234b00f1134a17467b8e6e19eac02c1cf0419600e0639365a6ca0832b1ac08b01ca58d2a7bd4f7028960060c597b8afc7193cbf1576d86ba5db2183c2bf060d5ffe2ac972c8ec312543df864d09fe188438d937f1242263c95187610a555ff6391937f11865fec16c848d014a14fa068c0d101f95fee3918662a5eb02f4ac692f4aff316ac4a18994afef193c3a4898e8b17162c3d657f58e92215aa71c62129c55fce1af8030a91b15cca4657f1892a56e2bf7c27907b55fb63f7827907bd5deeab9977b24895fae1e08328afd348ec28f8f249df73bf428d8efaaf431c5c2ba87b509fe1254bd095b9030e25e449189430a5e16bc052812303855cf6b9e97b0afcf546c0de57e591e2185c37789a28dab1b54bd257e38fc2268abb2c3572ec95f863aa87e70d395f7e2fb85acafbb044409e57db901e25844b389a3265a1bc421157d989e612b2bd8c6212f615f4e0c5924eab332174acc51f78976260c4dc51e788aa087409b97baa053479c81491f6af8b188427f97c4aecb0ad4bb257ad8caa1cdca2a97ad2fa55f5e15d827504695e16bc281a6afa3069c08881c4ab07560cbe88678afab120cbe8548f8fae523abe9d45529065f4627a84acaf9f141429d57cd805a069abe5d55f034d52a63e694a89dff47cc28f8efea50b1cbc94254c78fb2531abe4c1772d795f1e07c80beaf8b4b1cbd857c38bee3442be0c729131d5efe1258304ae33045cb8c57bd8902145a8f3d1f70b4616a48f3578baf1643fa814d0250b3e40a2bddc0bd0389439687281cb1f01510e2259442af7315d42808618af6f01ec03c84029a670af421b4d299a6634843538d28af6b1acc69645338a6214cc38957b388e65392bd8c5752f614f5e9bf892127ad5ec627f8616af431884bd057af914a25c2bd6c4810e255eae37b97a98e0a14d2bd3c48109655e961508402a3a3165c81185a90b4647448eb97a389e612c2bd0c7bf0e2e1acc2ba849509fe) (ReplayFast.packedGroup 6 0x57528f3c4f30c150ae68f382b90c5e2e2cb8f82b90f6a1f64c598a96ae3f18f48f3c2b931f5207e39787712e3e1dda15cc2b9103e479aa48c45f0f6a1f64c3b51e78f6a1f641a894910c462084c3986350c5e5784564857323cd61cea4888210f6a042c3ec835115aa63cc22f862b30ea5782a48d85531e218bc63b93d58f6a1f64c7a481f8c7a18c415c810b31e50ae640f82b931f215cc3da87d90c7a2a5c31798bb1715479e22f98732921207ec7d82b9b1f2479cc7e88450ae61ed43ec863d0c7218bcc8093a132062b24512845f26525244c098b39129610f440f82b926fe4f5463759038ae60d4440798bb15864e7c4b0878913462b3432695d91595640656798bb18e563f68f398f931fa6154c7fc62f18ed63f62b987b50fb262ecc2a863d15a5479ec7c85730b9a63c43da810b23ce31e4318945115aa4ca45a251e78216211464887b50b2e1f641a8880f31762b5410d864b2f52527430591e7168a110c9f558f18a32042cc7858fb82162e5ac7cd8f92bc31ed408587d918da18e4317863d18863184af08ac6a6531c9c99458f98c6a18ac3da810b0fb231e42ba98bb31ef18dc56a58f5b1662b4ac79cc790c461884c78cc9730aa30fac77c74f260150ce3f3943330755e6e399979ab1d31bf441358c991e21082c61c2ab03aa108ac5dc45f2c49608e64197f9187d605e64186b31921584619f8776abc315d4c6455bb867e56eaa62c33f2891527e23f84ae91af23bc97188d6a90b1f2cb02530f8e621d4cb0852e78ea2155a6f3c74b2f8136ae3ba85350d465782520c751293d28f63e585c90b8a12a497349a98b8a172430384ae91af531430c47e38456500a1f6c725302d0abe3d9835107d60904adf843f318e23c2108c80f05561c744c741dd8d760aba085c10b08c220bc3ec8351080e0e84421883f11ae323c6d58c770422082410d847b15a652140c587e318ba28f43198c6b0af262ec0ee421191ae20fc6d58c771086323c0858461105e1f641a8880f080e0e84108847b15a652140c587e318ba28f4325860118d615e41f686190de626a251ecc77031631342c08501139618644778579135231ac15482ab13a62d0c19f975b28de1cc4c7482fe8fc71f643da98b2842318ec46b883f0fc631740e38dab18ee290451e810b08c21f6440783a1189a160428089cd13964b8c31b8c6b0af218640c3818f031a06fc09d8b9507fa0fac3db94c71bbe194432982108fc7235c41f8dab1086323c3ec87b50c7631dc2ba846106a2203c2c089cd13461f8c32698c3191136ae41f88d708c220bc20383a11b56086c23d8de718ba161410d8ad3074218ac3248c6b29f251a40a18b9507fa0fac84d4de78fb2118441f88d71b5618b462698df139a252410d8ad329d662926d5c843107e235c647810b08c220bc3ec8351080e0e84318862d08f631343a598df139e272c4778de716860aacadf8dab08462e5461e81870c564c3c0df864b026e5ea43054de78fb2118441f88d71086323c3168c4d31be273446d863115a60e84417840708f60d443158c6b2642098ca374dab95a60aacc5b95bf0846379c5ca81870c5607240df98231b5563b627985c8af531cbc27b84f32f524c029f7d3ef1069499e93398deb1d3512493a58298c0e192aba2c48d0b91235e421810b08c249c441588290f921c54396873b172231f446b8b3ea98760a45ca546f85661d4c19f8324821720fc42194c3191e042c41f94c3087a5d14c74810b28de18b441f94c308c21f641a8880f18ee0fb463589d38b061804a3443eda65a274c41f83ed106a1ecc3a38c8119121b1cb4258eba65a274c47a88550af220d4c5dc6eb0c3151be41f94c3087a51bcba2d745305311545a1546f907e530c23087d9265a274c2c0d8df1899042e41f88432986042c64743eda65a274c47885793176268a085c83f29860fb421e87d9080e116c5ca873107d61edc0858c4d05630cfc9cd410b948228f423083510216160463b410b948228f4230835131be27344e588d311b623bcc26837906ee0ed41d992c50216557411182b110f618ac424857b18d51606c6f89cd1396234c46d88ef309a0de41bb83b5076651bc2c0857f2aba088c0c79828b1d3530c1f6883f18b962d699e88250e5a31f2a61c84307da62d422c836707da1184a61832b267a2cd4c518c54b16b62d4c73c457172162d61958457170d0fb61f6843d0f6a20fc3ec98b518ee62cc569846106a215d4c2689cb31be18ec62658c3abb23202c5ac3ed0f6a20fc3ec98b4a86f229c3ff9436b16b10f423098b51396637c3168c4cb16b0d44c268573314b18ac63543ed88ae0fb422c94c390862e4421e8351167e5d14c72933d18f90fb622b84590e5a1d7c21e933d314a18b49c086a30c6611843ec83ed11e2273496289e78dda20d21f6c7b50fb20d4440788d312ea530c1f5837906ee201c2fb803513ce167463183ed166d530e5c58b8d0aea530ac52d33d0f6a1f641a898a531d25d14c7387b50fb262d45c598c318dd63a659c98b51665629631598a4b1cf311cc728b84b14b4cf43da84610fb20d44c739745258a2cdc3768573314a18c454358e78fb24cb44e998df188e2e1459998e584821c8cba158e38ea24c02c70c64f04d1637e3a58834b1bb03bc42c58db82fe06f2c6cc073026e5e7ac6bc2b3064d0bb616f82ed0e25)) (q (ReplayFast.packedGroup 6 0x476422f837713122b5446786312b7657221d9c10b0572317ca548c972c222d1422182ab0e4e274c636884519221ec409d87cf1496291c1a8880f0fb20ecc40088030ba6320c3958d8526562b5431d9873189e25343278c8b28921b1c1a183410cee3a042d98a3c929b268c4d088c112fa25344dc8c8a9b0b23cc47888c31302253464589b9297e313c2bc862d18f1253639594490d8e49822e9c44305560d44407864d129a4cac20d8ad5074e61cc4d089470ba5253632688f311e24dfc4d197fb0ae25d121d9c10b0572317ca548c97108a32443a99611168a110c39389d318da1ec43e7836706a2203c3ec926b1b56320c39583b308be2b5431d9873189e36141c386790d8e25346454d8582160ae462f8ad5043604ec1b3925f1b0a377c0b3820f2cd34aac098525f82160ae462f94a9192e274c6369873043658445a284430556211464887b102760d4440787d9114a268cb3488f1014a26240c381bc8767320c15583510836618447988f10c9e230c46d8c8b0766512429b925e9b57042c15c8c5f2952325cb088b4508860aac39389d318da211464887b102760d4440787d907421934c30845f15aa086cc3988a5134625c445f89bb11e2208c4c48187037a0294b3482d92f6e0cbc6d5858518f2189461f98778e5e1dda6d5c65d02761f3ca3485c90c0e5bb4958872f1b5561ce2bc98f8acd352a464b87270f6204ec3e788bf135a26ec16d8823046e0e6c3d594690c6217d463c88070c4a1a8c9808c3ea4d7042c15c8c5f2952325cb088b450886211464887cf074249ac326864f1c5a320c645872b28921b1cb3497a527725174c6c526b82160ae462f94a9192e58445a284430556274c63687b106a2203c3ec986108be2b5410d863124ba31e40c3857924d62622c30c351101e106c47888db13460ed42bc814318f218c456a56118572042c62f94a9192e211464895358e625152a54c45725e151563a9961084af115409d945504ae52a42529534b0bb0404aa4585b89fe263ac11c441172d14de13f8536aff31c8cc4557f1901a616abc1c81730b94a1640a9284ad2b0384b4a57698fba637aa55c7bf295541b6385906ca5471efc951435d86ba5da2a64c7232991562e026958aae9713dca0549ab88a6068421c879731d226aa98ec79726395c7e15c810b2e3e1cb49978c5eae3f0ae4085835118be20b4978933d087a115c6418a99172e63ec35993951689095e39b84550276515412b830529521294059908aa72b1c8ca648241272957c63978772905b116439d882cab77183c63c5491ace20c9a9f4c1672a914f562c1860127d12a263139812932b188c3138cb285732a2431793d515122654af887d90f6a18d4b8f85730e9e204c15c859706a2203c31c95bb186a2b2431389af265252446378b3908820accbd68b8aab7715cc3da87d906a2203cc3b95bb158611744a69331159956ee2b982b90f6a1f641a8880f0c4661dcc098ac1087a110422189af152e2a1cadd8acaae3f3184c3b8ac6abe318f454453d59512265442282b90f6a1f6461c86270c6a319c2b9862f0c7a6402544c995108a0ae43da810b0fb20d444078c3f1922189c39293d518da15cc2fb98232be2042c54455f1904627043c495e1abb2322a9eac10b27aa50de3158c78a7ab265408587b50fb261dcc7b4a89887a11042218b972b762d124caca89132a31dc317810b192e2a264ca8717312e2a2499e863d0c5e2b2422f986117152a661f58b969513042cc4b8b97267a1c5c63c8631320d26be3da9436932b265454493d50e5a530415c87b50fb24cf4c3d974b0f1e4e1431e845d316626bcc338aca935f26bc54c4a8982162a2464b4add88aa56ea544c57505721ed43ec8351101e4cf4544862115ba50de32697f9092a1c84a1b4add8216320a544c10b187d26563da87d9316626524d7ca89055e2b724cac995135e4f5631e93d4935f15d415c87d906a2203c99e863d159e2b04bf88aca932b042c64b95e1312e2e5c99e9783135e63c44ca55e18c6e640a4cac7d902160fac3da971e8e2f1cecaf842b98e2e0ae422089950c6a61cca4895e0b0e7203c1a887d90f6a1c5c15c8441132a1b84317987315911b862ba8623293a208c37086e31346258492658778aea188cc5d586198de0abc59c47178e2e2654c7f925b087a61cc4ca862f0c6a2b24a488c608e2f265438b857530e60ae41f587b50b2e1f641a898b315a61cbc99e925b270e63f421e878f03724e14c3b845d30c11c5ec3993d50aea61cc4ca87b50fb20d44407933d24b6116431c98b3159e2b2c5438717158560ee3f3983ab0e718f44cad8730572110440c83eb06ce042c20383a107fa265423d8ad508be473c22d945123c2188c63c4995821661cc15c836707420ff41f587b50fb20d44407863118f215d4311863b1c72313c4ca8855273d61ce0858c9730e60ae492d933d08b2641ec81845f320b042c64182af1689640e0858ad4b1fb14ec29f95790a0e5b9c98058fb82163242c39d873021663e63188c78b1eb1d9c70f58738216086c31d8c9705720fac3da87d9267a5e0c4d7987730e563c62fb8c6cb0ef192c2fa88070d4661d2bc1c7b502161f641a897830c9a320ac3ac753260161ce2ba87b502161f641a8880f24b64cf422c8c91189e320c38b8b44ae3f605c40347178c9a1c5c3a285010556) (q (ReplayFast.packedGroup 6 0x325432687af25024caca2a85750c464e7c280818b12c621544e28823191a1d144c7840b081e5f6c5eb86350fca31a2a2ad1f719294a06a5a8c94a3ef18bc63a4d038fc247da5fac7c9250234543e48dab161632543e487cf1a061ebc3c78965296a30ac5fa98b30fca18d4686534f8d4a48a2995c7cf18b54a4631c8c94a50318bc64a52618c4e4a8c9ba88229b5732543c7973094831f3463f8a410f9a1f3c62a4d2188d65c9c1c58cfc9a0313c414f86dc99fb1e5c3c797ee99f35384b00924499ef1dbc3894add817a1cf4c7e4a4194821f343c78c83296a259456e4ca58e5e5e0a56ecc0505722f42520c83f14812a664218d2094831f343e48c80947b11945e149ab98ea1acc637494d99f234043538cfc91bb33dc65248d18d5a1a94691489784822142163c2c70a5d2256b0f86c490a3265cae994aa8d1713bc26846838aa65f2a2bfc0fb069114b6a74955c899300940aa43b78132069a1dac78f10490de613f934e85930224062423b89e6010402680f5268508e622883ac83c312342e1419186c610ea0c4c0f9069104360868c970766303c22992711906291c525818918f24bbc978882b187e317c39686212f4232420c4d851135504360c4810d31f106261d98c0f021a31e40d094a715322b541d98c0f021a31e40d08a3d0a82291c3ec9831172e0d340c889c111b606220c8c191021a31e41d98c0f30622e5c1a68ad5034228f44a68c3f0a821ec45258a470fb2602ca17862b168a5e2421e8c6d28fe11740a188450c4e0ed46488c5f11b21614468861f06ee1bf41209455190506460868c790766303cc188b97069a2b540d08a3d0a82291c3ec88dd031318acbc48c6d08ba5352086c1e1172e0d3454c894d187e18943928a3d0f62292452283b3181e1f64164843d08a2208c5a289c124c2234c641837906ee08ec11c818915aa065cbbe836106c61dec63687250c4a208c4dd89c309fa20245238a49148a4fd4a4e810d0f0e15fc0c88087055a5f04bfa87451916324426497e48323004c44a819083131ec43928625104626ec4ae89c112ea236c4e1892b09fa20243ec899727ea527408681890afe004c4288881117604acaae816b076a0edc40381d904d21a0cace854a875b0af40cb981885930ecc60782bd03c22e5c54c83a107fa253461f8625147a15048ec8445168a36ac398833f06065d7c164875324ea0c94b5f832685930cfcbaf8731057a0c0ca62975b2d7e4abc94041e1929a30fc312860d147a13f439285410f6220245258a470766303c3ec844d14824dfc4c082bd2f2e5ddca048ad508ba061c0cc819d25b24fd430a896112ce24fc44b884519224a44a1b8c5f0f1a320c56e87cd0e564cacac18b452f06322c240864f0e9252fc33b97c50d460b24344868b0a5a0eb40f0543793a6191a995c7cd0e561b1cbc197bd0ced290651e83b3181e258c52092918af215d463689d318bd253651e87b11012292c52383b3181e1f649488b45108a3244397932b18f22534a1b834d172e516c64194552a15516e3ec83b3181e20243d88a3d25222d144228c91148e292c9958c79129a50dc1a68b9706961cbcc67945b2a17258c520c501057a2902a2dc44d0e5e292c523937f057a1d4cbbb94090ee21ddc18781990d464b64bb59783046e08d4b9f5437a86e1404397945b190622944d1897112c20af43a987710d4653245cb8a41a4be18624a6c3b3181e291c525884519224cac63c9291168a28f43d887d90af215d46368c5f0c0229044e9864b172e086c222894ca8b750dc3979455114e15e42ba8c6d27c6317aa2ad5d91916292c52389810ea61dc43bb86a305461b3c1a189b9010a31b4a25c21d0c0a192aa1bc64d0c9e578464153d58e5e5df43d493352f0525361a68c790e5e150440486e118be1d4c3b886a3272a2534323532b8342611a948c3b3181e36ac22892f494830f946ef8a98947b36ac6278a3d0766303c3a888170c5a31e43128623187e317c28293cf26021cbc29a82a30956129c36c82bd252128f662787b11012292c52387d9108a32445208a99172e0d341588b4528fe111493089c11906234c4ba872b2d0a57641bc939b0d461b446458123100e52fc2b8859d18be0d0c51e5261a8fe111412098c713810ac639882b09483211464887b10766303c1d0844d06aa2904930813b0f9e377c1ce829d28ba100c304864aa4c3320c5238a4b089a50bc63c875118be15d499592610d464c049748c3ea65717dc935c63318d929065238a4b0766303c4228c91074249acb4286d10e561f3432a8355089a205ca85824f057a4d240cc8a40a4d71f34395865506aa11345258a47072e56dc127850d2f05498662f875119064f6c61f850526021cbc98a96e70cb25e0a92fc18728113a0607496909bbf113409d87cf28b536ae4228c909b0b0af4a2549898af24c7a4a6d3e31905174e24681230b910ece08583510572203c20387d90742317c1d983fd15322e5c3db971f192e2114c118c910ba6320c3e58989168a116c39382ab1c5a47646c28c6d30c2117c56a863b0c6261cc6278c79129a189435193b9187d36163e593d5187e1894a1b498982160ecc5cb87b72e3e325c4228c910ba6320c39594548ba7042c1d98b970f6e5c7c64b88451922608c54c83a107fa0d4440784070c9a1974a9a8b4508b66414155824131ca) (ReplayFast.packedGroup 6 0x5c8a0f3c7af14820b1c0f387830fee4f6a0f3ca41092a1f3428c87cf0f2a1c84951897912465cb437695cb1cda13f429780e926fe26d44a189710a820b1c32683670f5e1e4c3c8878f07224f6c2d785f50bf2200c8f4838b071e480c8c882d1114a0414094888110d622bc113964f014e172c8888087011246fc0f393251f6d0e4616383670f5e15dc1c885b1100e48ac0b4812910fa226c10a864922cd0e4616388030b3a47a41c890428ddb150491695fd2f4e12cc25a9239005201f49d685450c965c2c7e145818b022f8c376933117f60b1c15c8477178d2f8e3e78c308ddb537c2c0c1dd187d103e41f8ad2881711d467c41dd858e20fc0ee440985b6039c16a43ed983a042c5f141dd87da07741638a410f921f3c3cb8c5d081231ac2fb85731086323c397863b189a1d2cb8d8c890e9a1dc4365821b0c96182cb7181792fda2f6408594551819102631b81dc87db07741638a410f921f3c2048c3d18ba0fb463b94230c6e31aa1f6c63103bb0b1c3e484091086323c20481dd0f9230341f684090816103c1638a410f921e5461e85810dbf265c97489630ffe4dfc95143ed858e10243e987c9189a1d2c36f89cf07d91b7e20482c70f92102c520879526fe1b7c61e92a30ffe4ba42c0c58118ed1b7e3a982bd08120b1c3e48c4d0e96102c3e98793250a31dc36f885513a20fb61f688348dbf497cbdc440f8f261e442074581834261aca0441dd858e20fc163810b0f922f643e482c70816077437689490fa6160492284b7282e1b7c5698c6b18ee4bcc47b874b18991b7e16387d308161f240ee86ed1292160492284b7282e62922c0c5810f920b1c20581dd0dda25ac3e98a410f26210c6478ad319121d4c3a393f111ee30f463b987706164a122c0c7c9058e102c0ee86ed259a25ac36f858117ea0b1c52087c90f2e1e543c78c8927e2623c61e82630c5626fca224bf5858e1f4c3e48ad311ee31da2c0c2c70f92160420581dd0dda25ac52087cd0f9233f461182792ef61c8ca378b428dbf1f24163840b03ba1bb44b585810dbe1d1c3e48c2319111bb62c087d311e2273441a86ed0e962b4c9258c4d0c5a31da5f0c5f50c95264e0b6821526120fba0eec2c7107e1f240ee858188c62b4a0eec7af0f922904163840b03ba2f8408587d3101619345698b4317b21c8c1558bf519b625c495197fb187a12343978535262a13ec62685810e96264a66dc95d138e20d4375874b189a18b463b818b0aea18625fac6a30d4e55cc64441dd858e1f2420481dd17c3210c64741dd88120b1421e82c708161f4c4058a410c9a1f343e487cf06ce2b4c231844911f622b45f08add187a1c843108c770c5a31343a584fd106a273c9bf898f295607749514be18f922f8497a8c3c97c3290424a87210e621e4c3c89759067e0acc27d83e1060608dc05295cf2955102e3e787c918ba102641f82c687db1174a7842c797c232541f682c719e210245fa840b0f9e1e4c3c88c5b1682312cb9b863b15a2336c3168c7499b7188c66d846308ba53c46054cdba4860af4605440994822fd438f87cf0f5e1024bb48c5b168231a43158c7531be2f943ef87db08862f5c6438d21181510265fa87cf298a31d466d8408a98b102c39787930a1218c456884632f06302a204c45d106214043a58a4117ea1c7c404864d0f9e1ebc3cb8c5b0aea4ce45f28963081210f44c78c0b055210ca678ccf1058d4cae3a9833f30ed33c620588958f9a1f3c56e42c78f9e316c163896313862fd4520871f0f5e28ec51b8c3b0c4e208c44a84431816601c63a84ff24992256205953516810b1e6788c3b26fe290495186a3295612545fa871f1012102c3268779112a312c1638de7867e2d0244aca3926fe290495186a3295600dc24a892117ea1c7c205875f0f5e4e043988b4123f618b444a8c74858f248427e82c71bcd47ee37982c6a05f118cbb44cf1a3f62fd21f6c9cb25c62fd420587cd0f9e1e4c3c88cf110420fb456e93a1265628ec5a084431816601c63a93391896103e15e973687db1f3c62d89cf139633c461d8a3714764b8c5fa8809148219343d7899718ea18b43159807189631a4605874b07da1f742b9840f134133c642988ef14822fd438f87af104633c4817932b23f7189c61d502f88164e843e787cd15ba1e5451d8b4118ea18c4c03944515a2302c0c382ab08c6107a678cbf50f9e336e3118c5a984729043e787af0f2e55cc351866319fa33e41c5839123f6169c8174c1b8d421b625f0c63d17c22b425f2d39f0c464fb25f0c78f12ca18bc63a94b508161e3c9c2845d0c7218d45208bf50e3e1f3c3d78be10a022f946788c25273e188c0c5896324861dfc9bf8b59087a5dc25f2c7af0f9e102c31a878f0c722f84280938508ba15e460d8c2317ca062c1a887e519b35f6c30c4c1b98161ebca5f8bd697c3336466d8c1b17c252fe3f298b2a93b1b643bc545b8aea125431085ae8f0b202c3a584fd131e23cc4e78785083551562269796912b13fc31085750e421254405864d10a2265c974896312c24dfc490898f127e4a8c297852b0e8e16bc14584e901d205ac44a5291915e239a940c6a516091026405896110aa268c4e289d11046102441a440b97ea102c6d5c84119192fd63e48c928817102c9488c4a881736ac568840b192a1e3c4b28c0a881729045fa871f1012))))) (q (q (q (ReplayFast.packedGroup 6 0x5c7ca62971b067e358c717960d835a539a717c7a90f26116c0db839a9ac75314b8d8d63052a0cfcb0f830f02ea03ecb8f96591a4a1c2c3d48793072e576c5238085192e4d7c72c8e2f09ee39444018c949ac71e4cb8f87a9298a5c6c3cd83db1a4a5964b0f8175068258341cb80fb07420cfca3c9727148e02146b18e13a6be325a6b1c4d71ac639647008e2f1c2635ac72684f7006e0a24111826701c6394445a8171109d58363d48793037206dc1cd846b2c1a116ab91d72f087138a67148e0b059a3552b8fd4c50caa196cb8d829b067e096ab8dd4c52e171c0437c8776a7131c2c37c82ff172e4e245a253478caa196c01f829b268e096ab80c6570cb2179c26856bf8b7652f2b2dd72f29cd4e3638086f90ee54e26222938c9a4b195cb2d86550cae4e24692565b99161a9c64a561f8f361ea41ee830f2a5158460da81a92785583638586f9067e0c02af3d7911a4d578637c9852ab9f00dc144936a99331c2437c8c98a647196c32c9322ab770804b3c559d81d6264aac1cd3d1b62147c6d6550b8df25832a78c0f1010953a61a7844106ed535637c87930372209a9eccc83192e317c6368c3f0f724f622d8c6570cb216c2a62c6f90f26209497a532383364c8aa5ec4f32e49521e0d8813503764f0aa3cc79b0f520c5418883daa8df195432d82e928770a6c12d5431b02e3252a0bc7090f4e195437c86590f2613cc29d85c509654ff60059748a7cf045cb2d53db89ee1b5a9d3c37106e6462a942c65525094e2664586a719054c2637f87070ee54bd664b8c91108a3252965c0e5258b059c1054dab907e36aa617c4ff0a0230ba942c5830f9653ea935c1972efd498ebf99262a4bf01ac037860aa4ab1d543f39810a487165c30547838ea21e0a7b3cc09181a21146054a1f9ece4acc7b2412d825a003c12340c7a7ce031a50eca1d143e021291cc089300548b60879486a403014cb80514f84c662727d2d203206e169c90642d5939623bc4e688d3139e230c9bf872305560d3c21f87c10482532496282d506ee10241bd866709ca0a3c9d34f338af25f8a736c7dd31d5348623898b89a03117ca3c49e7ad12130246bc50113124e242a544238af263ac46b84231396279a67ec7dd1069250e3f0894299f310f421f972a99e31f6c41a46bb84ee5ca22c9c5910b26161437e86ba99b756fc92a976899b315d4a1d4c99816a14f2613c6570caa1b62611c9c326fe53225fac7210f722fa6312882297c7193440782ab31552aee350869d090a5d52200c2a508012ae614f825a95530d84160843a954f3f340e78f329483141c65249b59f4a453c0e790a6935f07741ce8399053a51724bccf99039e42624a7c4a50b91250e3a492ca9283140430a493d812600c22c5c8150b15249e231883487ff1d2425d864f10c60ffc96689272bce26e246fc1dd007e00f41cd4895821a2f6a3e4cab905722a9a35dc5150a12560a1dcd29d0d42340434e43a397a60ae460342c7a06a16a490041e78e925c6a0eec6bb12860e8c0ee878f12ca079c16382b903ba18bc60143a383ce0b1c4a187c91012077431c8941112a15cc3eb85f7148219343d783b911be4e7c280896127fa25244ba89a309764c141d188070d4650cc56648df92822b0a1dcc7c903ce188c1638943108a290438f81dd0c7222543d7814328ea1b7c4a58947129e25149bf92e3127a214c46f89ad273e5f7c4118123087a25e41dc8c4892f30f94400976f07290ee63c781dd270a11743a78639058e22543eb81e70bee29043d783b9100e098c35186a726021a7464c494383ba1e3c4b281dd058e1f244228bd50c5e290438f863903ce1ebc5e48bcf17822f9436f843d08862f1c97a8b1e928318f40ee49238d661a9c64247f58fea2f5244ac6bb03ce0774163878f0c6a25943fbcc0105722f323fac2b918111f3e55d82b915511bb63768be88f93079c0ee82c70f921e3c4b287cd981a0ae45ec46ed8572309a1bcc04906f11aeea5a81dc8717124c35c866286131a9c4dc42278af2062c30c41e7844e1f3c1848c530a02079c5ff81dd058e1ebc3c7875b2e622b140c594b50c6a20f45e58c5108ba1f641a8857919b10c2631781dc844f07743e786391881079ec2281dd8f9e077462f87af058e290418484950716189c11392a312f2250ca4681e703ba49ac6274309858e0e2c42281dd0f9a1f3c6488c3f06122b745a2430983ba1aec22683088d770774163810d17b65c9c0ee86bb168a0c2660782ab0716110c16381dd108a324461f822714821ebc3a9830930ee31e419786232ffa270c9f546bb83ba0b1c1c58c3f108a225464845cb88862d122d8c4f1099d0c263e687cf0aee57f43c9878f0ea64a14980987709ea0d041848c1a8b031cc4a5e43918a1214d2113c5b10b960e2c0ee82c714821f3c1b387af07221bb42c08c5f092a15d4312871f10121aec3fa87ff135e16ac4a0893b127e4dfc490895d138252ac9a694e32f62208c11380e905a2605412146ed8d4e322a1c8ca41058e1a9c0ee8c8b0dda0e440ee8c7887231d341c847838dfa1dc21c8c38b0b9616043138a410f1e0774163862b072231b2376c1dd0f9e317a2fcc7110a69172e2d887530b621a8c98045b1858e07743e698168b3b1f5ca0b45778a121cbc29a452f985a0ae45fc43918bee1f5ca18438b83ba1f2464b41e583ca) (ReplayFast.packedGroup 6 0x195c3c98dad07c6057c080938b029217346558e230502584403e80db278e216473184b90ad55846b2196111ada073c6f55643ac2237ac07581c910b2372c73396672e5558463248e691cce139cc6e4cabac22048c38487a70caa1be432c8793039e07546f58dcb035a06aca8586491c8a14e473589a91cd2168c16c88211955537615086570cb609ec18783c706220e8472d8dad1ada076c9c5547b80920a1442c4bed8092011c70a83c71b592386091889b042a37ac0c093170f52195432b8793073a1b4c19f83008d5307b40ac4003ac8651eca6e964b000637ac07d817b17d9000ea3d964b29ba1aa414180490caa196c1f988e111ce22d4133800304464c2c70180e529fe3532b25c16d02e254a66f586491cd150160248e032c96088ca02547b8d52590c01e828300921c2438586550cb60e841d583a51b5a396c027810f245a4b64b8d81c703fe07d40518deb1ada372ca7f816d2e5e597cb25947a97db399c1f287a90caa196c3c9965906ce5c7c07680e91bd63534a7f81b9072d1aa61f282630caa195ca6e975b1b5a54a41d5965b1cde2fb43548beeacb7135c2a1564387ca5c8cb2d83ab1b5a590cbadc4d71932150c737572b89b6398ab21c3e52e46596c1d28e5b2e5637acb978d8d1c060dcc0b496430506012498588e729ba0fd2b97c0df2c21326626b8c9909be5cb6b808e62ae570f94b91965b1b1a380c1b9816905065c6c07f94dd0252220c47483f4ae471ea43c9946f0732549ab2dcd8d02d20a0c701822306e6099c45a88e107dd596614195271c06088c13388b511c25c8c6f5965b2cb236340b483eeacb3549c70197231bd6596c141822304ce22d447096592e5636b40b194dd07e15cae3d387932eea27c430085c0acb3549cb918deb07ca5cac08781e92cb15caea938e032e4637acb2d82830446099c45a88e11b5a058c1f757239cce03b40b68e030446592c141804904ce22d4470884f1c1a5c8c1f9565b86ce549c70183732cb55376a6e97238a8613dc4018e68acb3399c38486f9036a4f646a6853b1cd659642918a08ae3f399c141804907e2238447388b504ce000c111930b1c06383426d803f053649fc731571b87420eac1d28dad1cb605d40f58152acb70dbc6c681b71c89584618a8d6cabb71c2437c95038a6a546aa6ec8011cdd531618082c5014d528e1969295065151f6637824116714f6601e96109a47323432a9617278631fa54ccdab1532348a9e1c6a70d4a32329d0c1cf1ab9498693093898392072c6ad5345809a01441964e1b9c7a0e9470d52958cae196c14a827a8347068c02887010e1611c49a281a38f52068a584c845161149866ce81d51abd41b601e865b0cb202640888030918f022c4634f338cae196c14c827a9cb302244634e21a6ca597a297c52f1a09380631b922c9a8f396472a8e011c42351c7268523059a1da4a6e4e518caa1be432c8793265e4e1c2594e299c5239c26b1cd631bd938be2a092b29c5339f43438e169ac7376c3438df89a4b07f41964c9989ca13ac7344bf58cae196c51441a383465df20f7c52524b106960f78a628347068c0d292d894c7225464a48df8f7e237a52bc70b0f525c8a524c1fd08712916a6498992b7d27fe27b85438546309a180c6550cb650ea16ccd4d0a46399a11ecddd059637920f7d50b0e121e9c32a86f90cae1e4c692830117ea0a946418c970e3e1ee40f7843d0db227fca8984f70b8e317c9308535187d07bea6287010df21ddc5fa8301054a195c32a86d909ee27fcb188c95192e349438487a90df2196c3c981ef047a313c3198c6d14ae317c2fb93d90a7253fc531839c847b07bc32a865717ea0c0415286d909ee13c464b94c50f361e9c385823d18da17cc1e195db181e110c19f8b44847b195c64584bb104239d20f7d4c5067e195432b8bf506020a9436c84f12c621e6c38487a90cb61e4c55c839d03de313ca338311062a035c319977507c507be64b865719162924522865519061c7c5fa8301054a1b6426b84f71c9a39442788e49168a196c55c8e01047a5c9c60782ab1ac637944ff8e45065e20242a085450a8635acbfa831103de4c9445f8c9905b2147c61f4d6381da05bc9b54bf5a98a1c0437c87709503325c53ed823181d298e525803d0e161ea432d86592c1e10e46078443168a04cc059803094af1e9ca3e49ff8caa195c15284f50db1237e38f926086035c7c46f89ff2cb21ea43c98a4706020e6c22a813b03762d1462f932331e638a2180cb97148e1954641971f1ac6237c4ff965914ae0c0422d8b4520da5cbc1208ad51bb2367c0e48dbe86031e9c38587a90df2196c32c8301037602cc0d9950294af2e5c64b88090caa320c3dc8a470cae322cb8f88df13fe10f4b2c870b0df2196c32c8a57060202f422880b3187e303c9918031069e31e40a78bf518da3ccc4e04a57948e5c7c46f89ff2cb2596c22d49ff8f5219543c9839719064e2464b48dfae3e596438587a90caa1be43c9961f11be0e5c6418c97148e2e5c6c5810f25b227fc7008241168a02cc18249ff972e291c38087090f521be4c118445181e4a545a248dfa98a0cfcb8f96590f521e4c4ff845b11be0e6c0d88133037651e49e149ff887a596469294c50f4e1c2c32a879308d6539ca5181b12e5e4e840208a8113fe29f452b85c90f7a1c7c9308a629ac7)) (q (ReplayFast.packedGroup 6 0xb644108877996e30440c58ae08d0f1dc4268c7ff0eca3232267c79b0f4e013c02985f2873f0134a4d400f800636340e481cf1b96003c6b6433b821e4b620a4c7090df214d2065c10f2b75003e026906c8007000c0658e3302460a341448e232e46380a001ce67019638cc0b480031b5a04040a48d4d067604a4440800f115e03bc3438e231c2a587c94a433b819638cc32a865b06ce0dcc1b88e031c8a0bd412f4149800636b408080471cce032c7198169024600d432a865b01d2003c094836706e6380cb91962304be388c7378e0d0675003e08080471cce032c7198169006a195c32c887b1102221c98584d71c1a136c73184d10b9a05241d083ab1e663852001ce67019638cc0b48035009e0e7c26788810006003c6b6804510b24d5443b8e0306e60b740948dcb01fe2fb449ec65b0cb200ec49e48779cce000c01a839f019638cc0b4800f1ada011442c9355099e2204027865b0cb200fc43b8367025203fc08180311b96024c5f6cd4d17da5c2243bc0cb02465c8c71180451c6605a401a86550cb6588c12f8e6f06770b1419d400f9cce000c2678881073e013c0658e3302d200d432a865b10ee388c0078e03007e4f9c6e5810302520d9c1b892af2c46097c7228e151cde0b1417a947b1a9a4d54083400f899e220443b8e231cce000c1cf804f019638cc0b4803506e60b740948dcb000e003c9f38859007622ac6a682cd048521de02780cb1c6605a409197231c060dcc16e81291b9603fc9f381f300e651e40a94003819638cc07780e31c4635b40018876899f399c45784cf01de038c3438e231ada21de1888e14899f399c1cf80cb1c6605a401a87010df24c2c0258049008a398c70a8d6d099e13bc2788e691cde0c444028e230eea1da464644cf806a399c1cf80cb1c6605a4985804b1cc6001c32b865909a25c042e68e6926e2168c735439f89ae139c26d972d1cd10e2e1668106860320041fa41078116039c0534105913a239444d88ab10fa05a401a828906e64a6c09483f507de001c0078107020a1f643da885d0486091c452872312e20e2a133c181262d032e13388ab006a032c70a80490d0e0c047118281073e37ac0b38e670ed6133c9f944b98a4602ba1cfc3011c46099c45580cb1c2a1a1c73393550e021be41cf8d4d29aa06e47228e6b0eee1dac4108c8e873f02941cf8bed015d0e7e32a865b058a0b34a908e028603099c45580cb1c2a1a1c9aa84b91ada0e7c6a6808917ea37ac05382c5060221dc7014bf5897235b41cf8d4d0112099c45580cb1c2a1a1c02484cf26aa00d40b394c51c0609fc42e889d041a074c72d81c71956072c6d697191b950e7e25c8d6d04ce22ac0658e150d0e012426780350caa196ca7f8e0304fe0e7c0d98dcb011e06e46f581670396217443a80c4873f196c32a94ff1c0612e415080cb1c2a099c455887d02461c0438587a90f2639141ce83752a020b145fa80931b96040c094815f1b5a0e7c1964bf58e121be429a97c691c30dd4094488f8e121be417795028973032c70a826711561a1c44784cf097237ac0b388e097db0b6473548e19c0609fc18a8e5b280a0e841d78dad119305dcbd2488f809a0a8413393550caa196c01f961304b653fc1b382c51a9a555cb27815f1b964f9c6d644b984ce22ac0658e151c0612e46a6887790ee3914168950090ef353413388ab019638543439355035a372c73582d92da912e60dc95db09723912343ce670caa196c07780e301d203b47118d6d1a9a37ac0dc94ff2bb6391470184b9858a5402065c4cf1cce032c07780e31c460c446b640cb81962fd41e38dad02be2fb401a885d2616232444694dd1932388a065cbf50782396c1e38dad0caa196c25c888f111a233443b86871c460c446b681db0592032c6a685410a8a53fc7318e030b620a2c7374687852e195432b865b050e0a3c7018e6f04b61b4c162875f066d12e65fa83c11cb60f1c6d683a10e021c2ca6e938b1c460ca40e881d7050e0a3c6f58dcb1c0639bc0799667007e398c949956f1cd1099e09180350e021e9c38587931112099c5fa83c7078253741d08bed1b5a133c72d8e2327160ca40af810103a2075c0a48deb1b96173407996671cce398c2e480ef2ade2164734828f2dc639ba133ce15097236b40af88e1006a0124267885904ce399c07780ed1c4637ac150945c899f135c32a8657268d12e626784b91c45133e70a8049006a1c0438586570cb20cbc1408327281e1a1c03e80d301e6133c6f58e671cc6059cb19468782ee099c3438e5b0e161c04197832703fe054c01280d90c660562a07c0ef1ccd4d1eb568e0c993303bc3b583388d0f12e4380870b08ba0c9225cc2a102ee100c133ce1504ce12e22b5c0ed0419099e133816702d654a2133c3c31cb60e8445b80350caa196c470856b1cde3264a3d82670446380c01f9613053a096c1c394431c8a1a1c6b680e101ba503a343c04f0cae19649f38dcb081a301c3438e630aa217bc26a456ba68e05dc02783a1009222dc2b582a50caa196c01f808509ae399c42c80e901de503e6a694ff1c45238602e827f05020a147018e231cde51bc470534782ee013c32a865700fa584413f8281050a380c7118e6f268e503ab08c0db00fa012432a865710b23264b568e6e8ad75c1470144b98742385402488b7111200d43cd87a90f42) (q (ReplayFast.packedGroup 6 0x24404c81c289a337a46ec83111bb6088c07f8d7d0f4e1ea46ce8121075e06ccaca8de510f62382065c04d00821c2432a86f90cb213cc0c284af29e214ea064c0c9000613440658d5e8eeb0a9494f40cb819613d42a140cb9bde013402087010e121be432d86591bf2032c3b887652d7e13cca5e8d7d17da14ec2cb80f1012200c407f87751bba08ec6f0880119191dd628c8def1bf213a438486550cae03bc147856f126621fc48b812f025655740ae81691b3a02146f09701052e0a746b18dd91a321b14120943d16bd15a63b2961689a3192400184d109ea15a2268c0031ca21be4380877109a215a431c81a50eea33fc71b8c8d1082324a3bac56901061c243d387a90caa1be432d86590f2651a4259853b287a096c93b45698e121e9c32a86f90cb21e4c2b444d18e121e9c32a86f90cb21e4c2688569ae4a12bc2e281b50a75134627a856909a235da2b4c21f043654ac06c80870df21c0427a877109ae020c037821f1ca2010438486550cae196c32c853b282e12cc0db813b14ae595412e8cff069238dc6a38d2326be34b2268c6f90e021dc46b984d11ae1032600187010e121ea432a86f90cae196c32c8793018203242a092b30ad224bcb9284b32dce52f404186ab0a764c043ba943d0372096c1ce8cff1c6e362c5dc492f800603043ba87a70f2619242e246ab9cfa151473b45698cae15049598ded0a8a37ba064c003019215a46f686550cb213b425785192bfa014c3d387931bde58746f884e70d561714b0788711b791aae38486f90a7515a606080030f4e195432c87930ad25b9c49780030ad2030438487010aae195432c84f5095e1c2c3d4865b0f261dd4a1e8b9b1b1e2ae40d581b929aa381493b8e4908722c5a2b4c0c10eea297406087010e121c2c3d486550cae2e742ab8e771b1e2e8c5f68519035602f40dc94d51c9210e4355856919d2301c2218b4e8d5733945a68443183115a601a84e901c6011435286ab0ad205ac3248e72973b1e9c32a87932bfa58742e24a5d81821e9c32a87931ce257f4497d61d0eea1712064c0c1000624bc6f780c90eeb06d45cd40c9819212dc38080c10e1636443ba8e5d14ba06045ce80fb065a0104946929509e60e841e38e791b62076c65b8cca973b0304380870b0651297638484b70e0203042ab870b065238d46c88e7d0f52195432b87932e46381c1cd8373173e2e743538ba08eeb364438487010182155c3d486570f261dd41878e2914ba38d4b918e0707360dcc5cf4a5d8cae29746c88041133613cc73c8c99196e335a64cc7a70f2617123bac7010df21dd464c8e26996f168c73d4c999cfa1d9c6244a5f82be6172064c4b70192037432a865909ea12bc0608a5e819312dc06080c901123262064c0c1096e195432c84f5095e1464064887326aa02a464cc6550cb213d42578a5f8e021c242ab8d510e121c2c3d486550cb61e4ca1e81ab29aa06e40da8ab908720e747268d91162e381a497c92f1be624bc52f8002983b39fc2e78db4982f110c4114a5f8e1212dc38080c10aae297c5cd4ba381822e6a52fc7090e161ea432a865b0f2606aca6a81b9036a10e472a8d9517da50f4a9186550cb6097c58b8e0a925f1c2425b87010182155c26d80e3008a000c38587a90caa1be432d892f14be2e6c0d594d5037206d421c8dc91af62fb4c67943d182e5c94a92825f1b7e2c5e1ba8b791746110c58b4c178082195432d865900de020c27a84f30062096c6eb8dd101fe36fc0b585a3051655225f6c7a70caa19643c984b3095e13cc2e24b9b8e12195437c86590a7612cc257806f282e04d49ec4a5f9b7a297c0718d410112148cc0680a894bf1c2438080c10aae038c02280410caa1be432c8793035e0b640d98d7d1b3a209c0af81011736297c32584f3297a12bc2cb86090176552413e8084973706cc573c8211bc924be3d38709030e187c04784b70e0203042ab84db01c6010432a86590f2624bc28c84b3095e01bc27a84f30b8a2e6cb4b8879127215b457386250caa1be432b8793290e04d441393d919ca2fb46744ae78caa195c5738cdd19be086c5f6c6a51bf12e6e3d386590caa14642598793095e13cc2e2806f00822e6ca43813527b237925cdc7a70e12061c30f870b0f521be43c9843d0872209c5cd8c1d0316338a5cdc625182e04ec2208b9a925f136c071808f0ace5cec497493d8eee1b4a438c0e30182195c959926d0a82159c2f7892f24c221c22a1c7010caa1be432b86d30a861dda343c1752da10b6602781171279032e6fc8df11bde1c0437c8686801f54ec05340038006363416c8dcb001e35b45f686492d4237ac6d681cf035e032a16cc00f1ada2fb4324961d1bd6399c73181cb2dfe4d8c64c40cb9a9a003c6b68bed1cd6587473382d91cc61514a96400f97da39ac0018d8d009a41b46e580cb1b5a19246f58161001e32dc6a682d92c6932de7338bed0c9237ac076804d000636348368dcb019636b4b3b83a1001e1be43c988250e1214d43d3861f1cd600f43d4865b0cb20244a8d8031281a04d40dd88771c8a18f41028821034a4d7472d40cb800636340658bec9957221c64cc899041d21de43b8afd15ee2fd63128af095fb18843138afc90ef21dc56d862315b12fb63258e6b0006363438487a70e161ea437c81b5035206dc10d861f0a7a372c72295e10872) (ReplayFast.packedGroup 6 0x196c32c839e83e307c419d80e9044619246f7433b83e203a4001848d0f361c0438487a70caa1be43c9833b0be618d431981a50b6214e473e88250ee21704438433b867607c40748003091a1c2437c85391b6239c473c85cf1cf2000c24687a70f2639ec2e085250b3e328219dc1f101ba03a432b865909aa15446b841f19a7a0cec0f88d4e90e332a454c41f18446350406d8003091a1c243d386f90f2658746a9853d1aaa17046a8851b0b3e038c69d81f12cce2b6469f81d703aa352469d8d5101de0c546a1433b9a7a088c6a088710b9e0cea438c00308fa35441118d4100b6000c6aa95fb067719246a94223ac8e27d407680db0006123432a865b007653fc5a7888f1c0e013404883111c9a385c11188791b9e21c419d83151b2239741ba81cd255921e632d865529fe381c001848d0e121be4b078d912a020b1429a80be90e303b46d88dcf039232ac07689f5169e013401d809125b203fc1888e1700b605141d78d2c844703b4001865b13ea1954a7f8e07169e0c4470b8223009a00ec04892d901fe1234447805b115222bc44088791b6221c469648799c9a00ec19d88e11b2121c602e83af2b290b66111805f00ba22ec458896d04d659ac1f586c284771f7c1a8842281971c0437c876710021dcc64640c9a6aa21f49fe80a8800708ec0018b9f2d7e2fb438486f90a76297458b80cb019239f471582d9051a38f2064c0cb047621c40648291051e3872438c4e909be24dc73840c994ba000c5cf8871297a165cb4f80c881971be458b8a5d00062e7cb5f8bed0e1214ec43c80cb169a0b665d0804b09b60b62065c23b173e000c380870b0cae196c13e963f01965fac13d42d9819221c40b38003173e52f42cb8c9914be375c16c8db8969b21e469184db00962e7c0c286f904762c5c52e80032d7e2fb4384853b019221c40b38519297a165c279804101764a346728c9914be2d346e182d91b41348e43c8b9f030a1be411d8b1714ba000cb5f8bed0e1214ec064887102ce1464a5e859709e6010432b8ba101764a347078b4d0c0249b47124ba1973e587473b4b4d806a13a43b4856f126621fcb4e4879973e061437c823b162e000cb5f8bed0e1214eca5e84f30082195c7138e7d051e02ec9468e1700922d3426f88791ce12d360648003173e5afc52e86f917da1c2429d887102ce52f42cb8c9914be373c16c8db0962f195432b86d304765c2a52ec23b019227d607680eb1c4d24deb0e8b9e90e3000c5cf94bd0cae21c443cc60124d921c60018b9f2d7e2fb428c80c90476360c0758d8f1b22136c438856f1272228c49b88cd042a018419c48718476000c5cf96bf0ed6360a11dc003173e5afc5f687090df214ec4fa81b301f2196c32a94ff00062e7cb5f94bd0b2e13cc06480410f4e1ea443880ed169e36447038dcf009a0244188823b2d4a4b6470b8e35110604841b98179010a0a8c73e85e3040255b41d0815890e327d40d98003173e5afc5f685190192082458b8d911af629746ac81cb169a21e49b1893911320834031856710e215146c74b4d8192072c0018b9f2d7e195c5d095111c5e363a52ec65b0caa53fc0018b9f2d7e2c5c6bf8d9113ea06cc52e8bed0a3213cc06480410f4e1ea40268091062208ec96c8d811b0e0484024827f02da5c046c784db2b312c5e4fa81b300062e7ca5e85972d7e032402087a70f522c5c026809104764b6407f81212cca05e40e394790bc6056258bc9f5036603e432d865529fe000c5cf94bd0b2e13cc0648041162e4d0c5a68d231aba366c32d865529fe000c5cf96bf01f20104279934313ea06cc6e28dcf0f521e4c1cd87010e12195c0bc9701010a155c15182951b8237346eb85452c91357608181cb2cc9348e064816700062e7ca5e859709e6359c6ae8d711ac2356c14497011ade012c26d8c98969b000c5cf94bd0b2e032409f8b4c962f03240b38003173e52f42cb804f00a635b458b8b4d820259949c493a0962f000c5cf96bf17da14640648daf1ab6366c26d8b1693eb03e432d865529fe000c5cf84f32d7e032402087010e121ea43c9839d169a348c11d9343169e013c02985571ada35cc6d78d5b1b3e369c2a2837513e935ce064816700062e7ca5e859719d255726b6c0c9169e000c5cf94bd0b2e35c46d881cf2d5d353626d930a9a8f137c9854d2380062e7ca5e8597169a03240b3865b0caa53fcb5f8d8b0262220c4748d2300ba03b45a78e3506220fbc70b83a51a5b0c5472e4d2380062e7ca5e8597169a03240b3865b0caa53fcb5f8d8b1a3304c4674c87d2d8d2d360018b9f2d7e196c32a94ff14ba03e427980c9008236440768b4d009e05e4b809343010a363c6c3827d0096136c0b6936a969b03240018b9f2d7e3644076865b0caa53fc6bf8d79169a587c6c58d87252a0a246c083ab13252d36064816100062e7cb5f8d9101f22fb428c84f3008208ec9a18d5900a6073c6c784db1699339632a865b2c7e53fc6fd4cddae26216266bc0f52a1132de28c8ba29933040caa44c1d854a4c4a58bc1cb162d306632a86570d661ab453a433b809e0cea5dcc7c1314d2e8e2738567269617ea5d0c1cb2dfd217e2e7885e973f0324104864a973b0cb41e382069737307473a4b5f839638825a7c0ed2cad2d366ac8d8f1b222c5e2a2937894bb00d401b8d7e925f3a0cb2e8e76922f)))) (q (q (ReplayFast.packedGroup 6 0x249e3a589269b3b1ed4a464d9b8f7e516a681c7491a0535d621f8d749abb077493c451182be357206ac51101a9006623580189143037c4504a418cb22902164c0dd059136460ee983c9b1f0774adb4d8d83ba570a1cbc1dd072d0e760ee839c873307741cc47d183ba1f426c3c1dd2ab5360e3c887930f2a1e3c2de817c9b03203cbb94d7f8e5e63f26bed725251d35ee0ee92769af31f049ca4d758f8258ba6b9c6fd30f935be3db95c89adb1edca634761901a1d826b5c7092d89359e01c96aa995332a40014d658e365ffa6b0c01509ee0a8c9a94d5d820204a2447c51f001221a40548005001a223a6adcd590d2f1a5c9e34d5983ba59ea6a6c0ed1a99354e5698ab108862a1a6a7c0152ec6112c0ee813b033a499412592ea9a9344747df81d521a1350e0e58f569a7f1bdc37e85569a7b074c0ed906e8e673b7c8b7851f22cd156e39994c0818713f42ad80c30a9134ee75f8523218134b666e864a9a4713d425586d899bb06d42e14cab932e574c9514ca1800612340a44c998e5e141429a848d00065e0a2aac5550a9e1c4a1cdc1dd073530462f1946c97db05bc1064be5802a4ad497e4ba786a62e9a5d6c2cf020d2e9e3f8948a9743137c4fd4b9f806633725afc1c9028d2d3e06f8d5c969b037c5af4b47820259fa58bc6610b4e2ea2573c16906e60fba53cc47d09b2126a35dc29d0f5a0e3caad866f0dba5ab43a686ba94e7138401c80ed02da216252fc5bb02fe479a4bfc07d00f61b6a344c7d70e8a12ec356868912fe151a51fd2151f5a151490b4a3789c213a49114a2f806a00cc74f4a2789fa1d142a34a23802a1e9499a92fe94330d341f58662940b07d4b8c49fb806e53ba4fcc1dd06b20e7231fc1ad02ea045c0f181530d0e0264079972701b218fc0d349ef82ca051a06ac2bf01aa028a4f6d1471ee615148a249e5a42e3c3428f9212937f1eec31193ed2f1924de3658770911f00e428f84e1283121de37b8707060921c60e981db20c91d761b9912087c70d6c1f146638f8252ba2d8c723126d0db68bc82d11dd501de29191bc80eb077493240738f762f92038c34d14d9010631187bb0e4a4fb44cb403f892a189c01ed47f26ea494a01dc85517c5005e0238a5e802b005400b883f146d005e00b888f1431006e3a595d4802f28fc43b8a27146e1d749c989e5003601d40398017080600f401f803b08ae0e5201dc49500ea01cc20189ef007e0104120918307d6281200dc9bf00e1005e4df807110ee005c438801b1446289c4cb8961127e258c9bf85750f6a00543e9880b0c9a1254390885127e2198ca2d89a30d460db4ab989f8803721dc53c89fb14e6214412085b113d9005e438807500e601dc43b89bf002e006c31686310c56055430597570db21014517803b0ea61cb43b98825148f1e3c3cb83dd87ba0c3c1ef4a2f80ee21dc4df80730c1601d4039840530f201dc36c8a371153200c4009240807700f401d8a2f115214942cf8eaa915301dc00d84cd007a010403a9041207a3f442e788a8945f00ec02085a90b463c542919224937f005451b883f147e0cac51b875d945e210c00a4019857a539c1ad92f304f21fbc3ae89be802b006400a8a4695331cac33f4a6d8c9a4d9a50ec579284a51c200ac03d008218f450e85c30c9218bc01e803b002e00549cb4a6b8e4a4fd2533c51f2e11297689183752281296e3d585c8943b259401e80410f1e1e742e44a11a1b63ddc8354a03a24e45c4330916493ef062c309d60b0c25006600c8a4693af3c7c2929224803300644eb807093eb15e422f87d9101e1ec4b1288212ee501c6039807100ea01dc50e49d7946e52d403980770c6a182c31e89d7057252d450249d780e6005c0ab803d0082280c50889d70bee050c7ea90c30b52434200cca4729da11cc4fa875b057a01cc038801500ea01dc0cb9331003218e4bc349f58eb6534a007c08901ba003c16449378c9a215c45f93ae91c3532421f98a8915329ac5338a5b00821b5c5368559269d162e3f881dd06a6162a447c03b008214fa43cc49524a521de3e2979a90e3115c43845b188b216c2438c1dd06a661a22d8c2b30e76594229cc051009a1346388870506591036b84854530190e7e276949e867754fc16e42ff83b2597a17dc1bd037e0bec05f423d93e216d42de87ac83e31c84ae8405d84461e9c3d481f100ba36740da81ab02420cec6ad805d01c636c2065cb95107e2e4a02ec1f10446000c24687090e161ea437c879300ba06d40d781bb1b7a37cc4138de50872032c6f7853501c6146c6af8ae71822103418a8de8819707c402e8223036a06ec6ee80e11abe0cec099823d2c82588c6f080cb1bf108f66f286f90f26209c6f9870b05fe376411e8821168501760f88223073e06ac29c822300ba13421cfc1f104461e9c3d48121067613443d387a9024207c4001848d0e161e4c0dc94d50b9210e42d887a90e1606e421c87a70e12187c001848d0f26172419d86550cb6356443894ff073d21c6001833b1aea16a40dc8d6b29aa00ec3d4865b0cb21e4c93b8d6106ea27dc5bd8ba7175a00c42218625016602d45a345b181c61e9c384861f0006123437c85351cf6373c0ea821b10ed13466af80e31bdd017632d81f10caa53fc111805b00ba1e9c3d4833b024206ac18a84d08a7337740778dee873f59346b2433b8076) (q (ReplayFast.packedGroup 6 0x2121eac3d50ed647d21eac3d51f1e0404197919b06ce568c1d591b09f1f04ec71e43d582760f5471ec76b2091386e22e832287ab38f41d08ddf065e386c85283d508ba0c8c730c17503d2274c0ac4e1b9c7a0e84197919b06ce165c0b4813110f6220c9b188e907ea4b7470d8e610ed6433a730c1751cc207ac31a81589cc305d44098e6121d2071c0f481e31f5e62048854e1b90260e8470d83a5210e05d47c790e982b2054c3f4835929153e3e0e381e903c63e3cc4090e8a5bb0e8471fc843112938f6197919b1bbe0d9c2cb92dd25b20f560ee8e3d1c7e478c852817503d60f5496fc47b02b2054c3f495aa87ab07ac0ee8ba707aa4a3a96ec32f233604ec1b3859708ba4b6471e8e3f214a4b7496f92eb25c20c8cc2a882d08ae18fca8d81c2a5d71fac1a983daa5c321145ec52df83ba2f5c19187eb174e07a494752dd8ebe4b7496f94a910864bd296fcc9508c6086c56852dd9bbe4b6e607884318154b660b495a102614b567fd801720e548d63979314a1b3436443452218a36567a8d3c1dd070a1eb28cfc2eb2f8d466e8cf919b051e0a048d3519ba33e466c14291b6a33f0a0c148828d233d3af60228ebd216a42f485b808905225b6c9aa8a72a43f1c4c30e8682a1b705b4ae750d98522607a831c6b31489418627f97d2a0af3dd486c81d520d13d8e82b90db039e3d8a7a6cf4d03b207340eb8f409e9b28440e581c91e9909167e3906120ce09148314e899d8215147444f118a46147c7db4e2f9e2238bc9104f118a46146c7884f1b9e3648d4292921e8a5b14b405352c382d2552295fd0272066400c799901a968f07545a352b783aa332a95ac5230a8a53d2959c4e1111d12862508030a55b1d24ae252a3894a19f26f3c0df1f4d353e245803099fb15e49fd898899e3077432b87ef2b812f0e6e592d48477062c11d4a238566274632a87370e251bae3d48a228c23188c41f8de70c2221544e289d11a9e33c46438dab2bb231fa308cde70aea188c41f87bb267252b4308818703161b8c37588231376271c6788cfd24de2f5ca738c0717862ff26f3c46308ca010441f8dab18162f5c61d94e70ea6061cc3b8de72543188cc1092bf27d54a7e0ee98708897112cb93529b8f2e1eac2e047098e121c042ab43298132027c194412d82d20dcc096529582de4d82055c4d908fa151405584bf123a21ba949c22b0626014427a8671253a0bb46e596b28b8f1334a1485870b8d4a3ead595eaa1ab3d7486a81cf20a14a362b987e529110ffeb9983fea403009c900527f846209ea93cc13f275207240e78f6ca4ef45942928edca4db05a40b68fc6a4cb0d3c1a88b72a4c74b0c37e96d2963b0d3c58e524789ce17fa920c0f5010948969128ea901ce406a912c0e901de3a8a90ac6712b99484e027805107b148060128364a3f7014414c8084976f15e42ba8b548f7f1efc3e18bb6a37f519c32349778cc625dc929516785a2198459d5145a28a1dac3b3911aa28b43bc3b290f4962f0dd458b51238dfe1bdc9a24bc5807200dc0198ee497032f141a68b80963b0d3458e511d86ae096a868ccd912c1422e21e8040a0db0a349b5506b8f5a17042468002a0831a94a64503d8eb20af4235827929ce0064bc3809906593f56147816310024ada7dfc29f054a0e6a536c34f14d933ee3639892976b63b42e24bab97562ed43e18cfa9eef3ddc629862518613dde311862718693cce165836f16293c763f887ef24d93bce27a848309610456b69861f022a04f2775c2a1053a0bf2256c4ad095e1f2c2e24edf8ed603bc2b74eab81d25b5273ac1d9001d1b9e37586e72bad064e08481d50325107e155821111e6107a739c353072d39be2f18e6b83da5dd2734c0dd26ca0b22612c29b072d2f0e5e192f3184933c63a38cf09ccf1cb43b84e63ad4602fa138c2710d9a617a34ac69524e93976406985a9cb7141c2454e51853a0fea724c7472b89391608997929c6f0dec9d182da9b5f075c0b183a71b5e552c9444e35875653da719c29d2a0924a6a808375115e220428845478fc212ec3a485010af224a42a34e2fa462147c78e41a382ca05ac7eb4015802a068a715c0152645085e00a82169c5300549004e25802a498a711c01527a9095e00a82569c3b0054bf94307802a0c1a70bc015308d385600a980a9c1f0054bcf4e05802a5d82701c0152e7d37ce00a908a9be300549a14deb802a50ba0cdc015033537a600a95e89bcb00549704de1802a4f126eec0152639376e00a93ba9bb3005496e4dd1802a4d4a4cdc0151335373e00a93349b9b0054923450d802a14326e5c01525bd372600a92ea9b8b00549464dc3802a4a4a6e0c01524fd00c600a8030810b0054042485f82ca217a03bcdc100ee472428f91be80ef149403b4dc19de63bbc28d8eec9b7f147c7634d6782c6359a6dec0a10a2d36d63d397450005353e3dc92a094af250c96d9768878b1e9c3ce87a30f2a62fa03ac0150896295ca218355102e077409d8d4f1bbe01d42e287ad053a0f14b654daf82c605125d1c1650b9e15145d146e190121b826d6c7bf30cd35360258d4c99b3203466c430185220c02064c0e50191108e3ee842286f300dc1bc4da782da08526d0c6e523f52ee63918bb89743012c5d04a278ab2289a6c2c8171b09238615588e09b3f1ef4a744c178e4e305a55dc7051575) (ReplayFast.packedGroup 6 0x4d8c47f82ff0ed600d491f920b219e20840af844906660cc217fc76b06ce165c09d8e3d11f60cbc8a28103025e220c47f83f5037248fc905882108920ccc17f4e3389b648da33bc05309da0212198c04703020cc4165930b232e135c14e968b009a5a547de42ff809e0fd40dc920b06ce165c09d904911f6446c081812f10f64d8c08281810596465c14e8e330cee48642c4858305fe05540f48fbc91f70fd409d81ad03561d9c1b385971b5e38f43b580e7241648fc41082cf089223ec47e887f10d6555409743f58276165c3b3927d06ce0fd471e4e3f9ed2386e0e7905a9bef3b2425c90d29b770a741ce43b783f60eda449c051112536de37f83249b330b340574d97a96a51b26a3c0451ea1346601280be8ce719cc7f3499382ce5b7c09848c7a852133424385c890bf011c42f48939be600c4115839c8d37073c0e98fce898b3cf40448eae87ab073c0e990bc87075d940598dc8866b28b43568a3a8593059cb3492ca842f012c6a341ff822e055a082c7670209041e0e88f34820b041c082914d01d6165c09d902d0327059c1b38d18820b04141468193020e377c09d83670b2e274c1ea81ff1ff64b64aae83a710f622048b09363119621ac10b90e3063e5a547bf4217887a061c0d98ee101ce45846fb831f066a3dfc16495332e12050c3a284fd083e30020ffc59706ce04ec083810507aa058c146819301d64dcc4c9889911360e9c9b1887d026240ec0ff8fe7063e228479e41ffa07606cc757831f1e7a073c73441058326041c09d836713a607fc3d58359070651a410b83530c1205a40ab8db71b7641cc83d80eb020a4dca10bc28d1fb23fec0758993074205e40ab41ff83fe377c09d84c5073507fe4e9828d06ce165c449816925b204c41d0887b10fa4d8c44d937320e644cc1d291610d36438c46381ff042e365a463c9d3118d365e0e381ff2cbe3dfa449c9d3051a04ec1b390111fb23fec075816d13260e841d2903b0d363f9c44988c7878a51b4a34489381d6071c0ff8e211e791a6e0fa92ec898b274c1468455027607741b38597253a4ee4262816925b204c41d0887b10fa49d49b1889b26e641cc34d90e3037a546c7bf80e105fe023c0629161038e0f14449469b83663b8497681c703e60b247bf44c5851a3f647fd80eb02da264c10a83a111324d8c26281bd1fce546c339cb4d1e79131697681b3038e07cc75782c91e79064e083813b06ce165c0c9914d205a0fd6075821982ce34620c9c10702760d9c2cb819304320f560b1828d07aa4b64aae83ab10fa44cc44d937287ab0a348088ffb0756567210cc107043249721ddc1fd034e026404f832684330d9c0838193043205a42cb813110fa226ca2f87ab28d25a849b990728433517c1a98d8f02763f6410c89d302b5086619781f503e6386c81d4193820e517c1a9879f02760e5402892b924ea064c34d421781c23dfa0c9c13b038a064c0df41eb8bde056a0c9c7ab0276077404985c908fe37ca083c13b06ce165c1ea8107205a064c0dc81ad1e02440c8fc80e7020604bc440886b2daa148c8fa4193827640b4028859728be0e548ed879f0f560d4c95c829324ea086433b869b214a3c0416780e70a5a021c044808b1be63e8c88184c703c9041e09d83670b2e07ac08383a106a6517c0dc81ad02c60a3496c83ef1d5e3f9c82688e301ce022c9aa80a90a464122083c59703d604ec6ef83d50776115c0dc81ad06ce041c0c9955d110623a40b1828d07ea085c42294c2842f0d9c14681eb0b2e04ec6ef83d50776115c0dc81ad020e064c02881dd0666005c26b8673098a0b34439829324ea0e0c10b8893a4f611ea439c76b232d19ce02887ab0f3a161c2c1839b257208ac93a8dc90d36035426644c5837236ba0c9c163051a3abc7f3904d0116039c019804700a2231c166900705260c7c79e81d5059221d4439885d26aa224c26b80a90326085c3128ad2820f1d7c262955d110623a4440886b02c60a3496c83a71e1e041c166918d1b2e49d21ddc1eb07aa014409d945f1b1e0e543cf87ab06ae4ae414992750d3619dc1dd8597027601443d582930cee0c7c6cc955d1102232c95c879f24ea1a6c1468673038536be3b58f228ce70a4c3d587a90f4a014409d81dd28d217240c18e2908fe036c6f983350aa60b14339929c9b330a3481c8eaf1e7a0b3c72c43bb865e04ec1dd81c29b2f4b641fa93311c7d19de09d81dd176a19da262d03b1fce04246d743bb8276077419485c908fe00c20f5c28d07aa0d9c2cb81eb07424b641dd41079e1e041c88543bb83ba04ec6da8d991fb22e9c1eb81ed251d07ae14683d504c6377c2628d9708ae10f42cb81dd027607ac0b483670262220c474845d0ebe4b641fa87d91ece21141dd82ab2985365e2cb81dd0276377c0f5816906ce04c444088cb006a0a34028945f072a08643d5829321660c7c7ac804501c24c2c26b95311d9219deb77946883d7365c6cc8fd902ea07ac96f44c5851a0f54262859702d20d9c098888311d2377c09d875f25b20fd433b84571c7e4cc493a839b0f3e52ca71fc3b31ecd19de09d839524ea4cc471f44c580a20cbc09d81dd1b323f6481d81751cc23cf410c8455037206b47578fe71cea0b34803829324ea0e0c94e9607299a19dc254821702b108660ba80511b1e0e540a98157052649d410c98cb098a))) (q (ReplayFast.packedGroup 6 0x1724b7686790dee1a747a881b325621974043848d054209f41b3859713a65aa42ab80cd098a3abc33987651e722d347f140cd806a03340b381311102264c50f821901da037c7a94a1f839e072450f8d4d1ed1264e4c980ed01be3e2c7ce8e351ea5033606682450ac607544f6d06f0eca41ca122d0e30eca437a066cf5910ea3c3c02d8131110222bc12280cd0ac73dec3b28f7e819b033407189ed1c6a44ba2afc5630abe2b5a787c0c51e1d3d6643f88ad2aba09127a8c07b00da04ec59983311bb5085e8e5821723853cf689d913f20ca3cd627480169d63011401a8eb120e641c4833970f02d2436236acd3d22b91296b8784e9008e058c148936c830704ec25281c5089a115c0de864b019e02d42cb89d30c0e18240c1804d010a036c07a8ba3032636020c1c6090c0e1b5407e96b7010a5ae40c1862f0c7a069a36ac60703ba0d9c3af834901b65a8418086d51e53165c1fa8639118e086478780451e5241bc8b8914722d6057c080829109be5522794c7651dc245cc8b6852309b61032180c75f06021b5636a8ecba96a0fd2180c301098b3fdc3b28ffa86033abc18083290eca3f640e78f3c8603083444c889b113a4d8c9aa88e51d9613143b28301204d3c3e01a8f731ef63d047bf8169008e144414884e928ad3b2e0628e871e725b6479d4eaf82da05847e544a58ebe062432580cf027602d42cb86070c123a04757864b094a52a4304840303ba04ec6da83f530ae363431e862f0b126212252c64b0c0e1824740875f0312033c09d80b50b2e1294757c1b30dae1d948a28ba322762d3c7c84e81809a03c404244a5827606fc04984a49ceb5454a878f909cc301347944dbb974608646c0d13b0eca44fa5d1d0210eca406a5d0c0e311f5129609d81dd072a517c3d583570b92096c9dc84a51f5e376a34dcab108c22b52083c69b020e3c9a439d01f20363a8c2918872967b0a6c150839a966704ec6dd945e91ff13acb7e48fb82622e84440487190e2073c84648839fda1a6c7974873a03a406c9128fc91e5e2e8c80c42c9a27e40841648ef48e1f3f248328b4f1e8d1b5e89f90211f2e2d3c87a455b95a21acc56543bb877620f223bcc0717fa26e4600435d8fca3602199c7b90ef5067e87590f121ce3f7487790511d96012414181011d01041610e821f0109033e3af80cf105a115419981052ae25d2c12b925503071d7c97a80d5908628ea067c13b03ba1d7c06a84f7033e1eac3ce85b31f7e1b7436d855b0eb23abc0c1867f07365f5c37f81851b92100c04280cf04f20cb423b8f5083071e74757813b0f563efc27b866b049e39d46e481831105067e3af80d509ee077409d8db5033e0a94bae81850ab6100c6c68f50833f1d7c06a86490ebe04ec0ee85c92ab20e6c1ca845711fe035427b835d00fe0a64151819f0eb60fd63af8f50833f1e7c3d28457027607742e48db507ea067c439435daab204ec1cd87a511fe035427b81dd1b6a1b7436d86690eb23cd436b410582760774a2f83950f56398206ac1dd027636d4a3485c30f461eac2c3858309ea55647df86dd0db60e6c47d86692fae1d646e4870f2d46154c06a975728b9034e59c8b37167a340c59940b5820a02d4152875f01a61e7478784f72e9606147ac80d31e1e16cc3af8105016a55c40c284f72e961e74152832f027607747c7838708063abc33f80850dfe0d746e480b1037a026407e4f8f81a63c3c3af8105016a55c4ba587ab02760e74335824f1ce93c3e069879d020a02d4152813b0ebe170c928864b03023abc10f93128e1f1eacbeb8e7481a751a409d81dd0b921d7c08280b52ae21294ba58759030a0a9419788fb0806307467882790e1e0c9c06989d32ead23ee029806b248a100a05ac0b50f56041409d8fbf0f3a23ec27b875f0db63c3c0c18f59843e3abc0424f0f827602d43d5839b020a1d7c7df88fb09ee1b74127866b0db639d63d3879d0f461d647578dc92d461b5e2a981bc8d231bec386853a816b02d432488fa87274cc441e86d30dee57ca194cff71fa6073c79c419f86b204ec7c786d7037a0afc04c832701fa47ea05acf591e1e041447d84f7065e1d7c73a835306b21ea43d284551bbe52a409d81dd0b9223fc0148329251602d443985531f8a06f205ac13b072602d436e81bd0532067c1dd4329827607742e487a908aa3f3c4398329037a3cd404898c086530264194869106453f3e09d8393016a1b4c0de8759065139d6082813b0ebe39d41cd46d787261b5c6ee48ffaab223fc1cd4fc59cc65a8c7d7c0691be53e3e1c983310daf01b475786d69eb352a43af863d1ea34bd46d58e599086324a47fc8ff0da6396492848ff8eb223fa79ac79f0f4a1b7436d84a50eb23abcb518df29e530cc4a8d4f0f820a04ec3af8e7507293abe3ac98109ceb04ec0ee8e61aab2172247dc75f11f6041272cc06d094a37ca47fc79f09ea60446f9847f094a507435048fb827651a42e187ab2ab20e6a441c21f2d6d21ce334873e88933ca47ed81cf1f890fd615f93cb064d03860708f7a866704eca3485c30f5655641ce433186b21eac05a8ddc85ff1b6c92a8084820b0cbc09d8597020a23ec8a282ff0ece0d9c6d78e3d01ce040c097888110d6593c5d682cd10e60e1c3b5920a85ff1d9c1fa81b911f60cbc8a2810502760d9c2cb8e3d020604bc43d88811106) (q (ReplayFast.packedGroup 6 0x18407682890522466483d91931dd23e1cb5d8676911f22ac123487385120a44894486baa4e0a6cc3f96e48e1f014414a80848aff15fc83a837521311b5694b84e909b65aa48b646b794ba0dc41b99124894b1294816828b1ffd12961448291200d112e2258ff9145e3cac7e38e9f1fde12947fd455d93163fbc1b78fe88897038c0768f2a80af015c274855d0d6e0dcc78090a508963e8a35bcee91f0e41ec225c1cf2471015e2ed805708961adc852828b20e91adeaae88810d6e3e8c4fd8f808d6f21f433bc89b3009112e144829107ce41ec2258f868bb700d400b85db06e6428c7a48eb92e1e01149b6467385360ba412c845b2bf20aec3ad84290659176e00b80351d663d0c83c8523008a032442c45c78662171caae888110d6176c339914b1db25c3c7b945dba2e63dfcb878ee08b8f0cc47588f408aff0dc41b990768a5b3e6c0e88f48895301147ab449d85de062422d875b052a0af4239832c88af15e4c5d444b839e332a224c51f2db6223c43486b71216127205ac0b508910eee88d88a11f790e0e00b8319008a3d021acc28b050a45d218cc0352c8907e604c81f9034d0c060b4816702be419a128c1cf03a63af484d421789c2126a0cfc6bf0d6e1ac468d419381ba13142b180890a5a27b20c1c04d24810606b5b80be81ef472c27291bc81bb3b743b28ee0819b5cc43ad8682816b02d40e581c91e4d02d67e381d51e5502ce2a6983a80eb3d347b181d303a23cfa010c13b0042115405a94690f560e7412580cd1666170c03a945f0302033ca4180b3043e19dc10d81c30b065004ad981dd28ba112ca5a8d6b237d033602689171b9102d63248075819e0084a4184550276071403a80b3816602f422a813b28d2170c2c38589112612bc037838280eb04ec0108455037e071405a804d00ea18243038e8104a227e40fd83b70c5a54aa05ac02108aa04ec0e280b9017a033ca4180b506ce165c06e80cd05d639d46dd40dd8276008422a81bf105a01b41288b3315ae01d44fc86c9072a1e7c14b83f50c5e0eea066c1dd073a0e543d581850b922ed42ed80848043033406e80f3009a033c0ee813b1b6a02d42cb875f01ee0d64ad994690b8650043d187ab0b12160ca54821d0436008494796712cc61a740cf808509ae12a4253873f030607946c283b683070d9c5d18ddd110a256c34e83f50326060ca5a945c833f165c1b380b50276033c5d18ddd110a256c440886b28d21eac13e8b33035a451410b819380be03a40c991cb0ffe471a0c9c05b01d217fc8e3418386ce3774440886b07364a748cd819f002e5b5484881830a464252010c35928d21eac09d85c3019a037407980cf0372546c0c984a70041085eb6a81832792425a0c1c03502be005c2b08216825f0eac1f840f7819a0374079813b0ebe0d2418a831915ae2cf422b879f107a0fd206ec75f019a060c2bf80f7019e02d409d81dd06ce165c09781c306b251a42e187ab0b06517c3438181060203742e38ddd11022214435895b143e087c33b86d50e1e472c8e3806111fd171e06e85c30b2e407480d901f1e5e21cc27385232e1e13b42e3886f0a825e5250fcf931f223e5c7a384e702d6005c35f924686033a8c77a8eef1de20c046ee84e902d61afcb1b40dd81ba03a47c8467389d20a4400b412f8ebe03340c1857f01ee033c0ee813b1b6a02d41b38597035a274c10e821b043e04bca3485c328021e8c33b928f10e63774440886b0d3a287c7ae8f911f2a148c3394a1f90f6221c06e8a1f21de42448e38b47238504be2cb86071c5202148a28ba30d3a013c0288103025e264c44080dd143e1c3c8e5828523393776aae813102d6424a50fc089110221ac054887b26c65c3c2ac90952d2643ca0c1c0cd143e060a56bc29b05420e5250fc27d010603dc06680cf03ba04ec6da80b506ce165c22b81ad06b251a4a0087a30f56160c59e821b251e0c048a28ba3020604bc44083f5132618e42e3870e86030c0475149939f221d947cb470f90d600d406e86d52122057c10b46d58eca5c3c8e6469d9dea1d947774673ae123aac7c843019d1e3bd47778eb701c63cd207bc193019a03dc0dc80cf027608741ac94690b861eac18043598c920332180c0210952129cabf952480430214b5b8021017e4ee4a924193819a06e40c1cb330f561924a3440cd8ebe033c0c1813b019a071422b8301037a02641ac864b2d4209f405a85970942064c5d144a1894203940768eee89433b5c074913a86b301b40ee813b1b6a0a6c59e87a50f560d646ee8df30b924a8c240873f2d050c0609d80cd037a192cb50813b019a071422b8183019e02d41b389d3066212841808ba289430cc413e81dd06ce165c250819383263cf2250c33101060a847944331866219cc25046798daa3dea339c0e901c63a2a250cedd01ba3dea198c0e501da037c74940cd8662060c06680911ea2115c03d83f50c725bda198c13b03060334730951b01223d440d9806d03ba0cc4124839b052e6022198cdc90b92048425040cd83063d4432580cd08ae01fc0ee813b1b6a274c1fa863d28da17ac6c640cd819a060c7a881b3019e02d409d859704fa0d9c8a28e751746040c79e812f10fa226cb7c870e819b060c03f813b167a0d641a980cd13a6055a066c1830106077403d806d02762cf43cf8295066202fc067829b0f56) (ReplayFast.packedGroup 6 0x57e455d409b81360362827d4290956507a826c399223a0e52385c70b29451216c1d8485285217e2824d03915a1315e6f9839887470e8c62b503b821e633281cc84515a53ec67e4837506e245e234cc2e305e61a6279cc30f1575287e26d8f392e06073c7d843e7841a226c43e8899110e04040a2851121560f9c50f4d47808e351a819ceb11f0a4c32816c4f32f3101fe041807ea04f01f403c860aa04b466c4fd885c889300e40198448a04313dc36d807f80fe182a80ed27920b9406e0bc81fea0333e1491f501785e24e72059d42101653ffe0bc8ffea02b03fc9f450118546060a806c3c12f6d402e838915f03ae4382803c1cd03a2417a801c29524fd381e37c870b06092d1e73e805d1aa2381c77a8b46a0030b8c17987129fff204c0aa946d0fd656aa7fdd6391b1a5eda7f8c0ed1fdb037c7de4feb8dfa51ca6f6c6f73129253e6e4894e9ac71acc3568cba890b508424243019d1e0c0217bc4ef09a50b9617282f69abf55ac29f4d4189e612ba055c0031ac6357c6f78ded01563502242c8132fc260ec242869886672e341998b829fd30aacb1d4fe39fc62d027f3c46326f93f8e58f83b316513e4e6de97bd1f253f7662585591875253e3e5894f00613f6eb5c96b7034d3f663e5959a9fa71d6c1934fcf8a1a155a7e4d17b23660dcc80a409b804e026cb0c4fc78eb64ffa20fc18b083d3f162228b1e9f7342648e783af23410be617c970697a72f4c5e78bcd0a8e2f22780d1f123f23e8c8529103256a3c027d7c5b5026a0d927cac6fd301d3e4e2c385c886672e545c4833317153e3e3e385c89f17059c9864f87806237242454f8589ca137c90e4f81837a06fc05c845a84bb5b943e5825c9eeb43746264f659776472a7b1cd4d1f711ade35b8fe91fde0dbc7f84f51a58a4aacb524f439ea23d0c819837323113d768fa919706e641227adc37323e53d660de82ef037d3d167a28ff68ebb3fb43ae91349ea33d0c1b8836f20053d361b992d891a32344bda8d1c9e8b451c1b991269e874614813837523a93d06a93829b05d250ac3d64f29804e3ca279fcd1b219d3cf627b9306945f00d401c80331d4d12862508a2e8d5f1abc35a8d4fa466136491446439026036c1988d4f0c8654226a7c0db00ba0cc43d6955f009a07ec04c9667076e0d84b388d4e9dc305840b690a4801345a48b98ee120e645348b181630011351e0258d469e73136c27090be86030c047e381631fdd005e89a912120ca44e47f68289002d332e66581cd03924232665d0ed03a241422edc5db063131ee89a913720ca3dc47f683a703b6332a164c2c92376074484b4a5da036470c8be8a5d23692eee5dd8c7b18fd3cd62de85b52d813c8e791923f1e6714949144eed82c205b475c9075213a42948b3909881ef3bb477a400581ee00149b54eed82c205b48448769214911262248eec9dbb557c0fc44a181d61282517c4a101de039c76e45c79e5e145a225c3310896171c8b89147052228ba225c44b1fed0b2616491b722fe0dcc8104ea1806a00dc0198ea09e5f00a4be643cd885e1eb21b2d7e124f608c611883cd06c9346e44d887d113a00d4aae957521911af67bf86bd20e52bfe7978b030d5a2bfa51bd0cf03a2486235ec1db22c11ad626d8a368d5f1ad435e86af1a3522864508289052246626dac3d51f792ba63c98db495372a6c8ee90b7075646b254dca9b213e0e948414a9b874e0ebc8d14a8b874e0ebc8d24a1195d62ad45748a9b15161acc470407580ea2842797c6b325013caebe3919f28a5296e3cb8a5a9e5300ac0d34f0f9bb601ec13045898b121614c424efd925244ec89382cb22a917e637f85f890e71d7c3698873033e453277ac16102da427a5ddc6b31775361607680df174236147c24ef19d3e4afa168ce9f202e0b44812401789c2005a05bc215113621f4aae80b702613bbeafc9485255d3b5e44d887d113222d444f85971dd202fc17f827d053e3b5c74f87cb0da61a044f68eef2e0640348018fd32a7a409a777d0251fa2402ca9e90009dd301ec4bf86dd0fce1d5435087cb118d3a7eaae8e9e9daf231c75ed4531b510de60d981af227244d4270837893db011c4f64eb79eca073c82c4eb38db61b4c14f98369d6303b4106889d113e21746a68a369c6b00e40768e3493f7011c4fd4eaf8392446a73ad0c90392444a6f3c0eb1ce92e860768de6942328447a68f5b03b6413a4c5c98b22aa45647ba912522a60c0435b8ba081c3038473a40b786e202dcb4f4eab81da037c7ce43bd877a0ff2751d013202a36147fe4e9f8afe04c2747c1671d5d3986aaf98848abb0614b5e40e181de03821c1c2a305fd0de61bc8fc70afe49b41c1437982c6005c7f4855d06f23faa494d06f1fee45548938929225d00260048e8f0019112678c87691e25003601c885d10d21494b5a800d2831001607b8047000a3adc84890970892423a07bce6101ed3a3e43495969d174b5426d916c9cc3138427491c09c6b13849b542d1a0023ccc81841efa13e47548fa91e5230a3bf48f9804702c20b44272828b01ca07ba6eed6d70b76071433981bc890b12142664dbba402069a5a3c0031cf614945a34d8586de4d7c5ca4b47806e1984272961a94bb0dcc47d4a2fa52e005c8374a1fa3d60a2c8c149fb8096012484049ed809201147a248a1a30e0a2c8fc467780ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22649b18b4d07761dac4c9473da66252d47e3449d837e1d7cafb80210e7a127457e4a118c9206f24b4c53f0e724cf429d850709611b863dd86e08e7b5dd4a3694d101c11b767d8901306de3ff236bd0470ed6407a070c0e1037d0c0e39e830281c306f405e845a819f379c07040098012033c81386390c7a19240df81c102fe5dd436b86dc90e70bac33d46dd8c1654ac27990491d6e350c174868e8daf625c38b8d1902791a3e713868f0396386a347cf6903923d4a2afc28323550d967bf90e303aa41ca178c7650ed647048e28bf51f2d033e0048649037e18f4bba81c10c7254ac30385bb02fe1d7c97890491a863adc71f80f9054e1c3cbf082f705d2389c0678e7510423dd2174c51b05c33f744228c3c854f03e41c1424582fe4c5c2b4855e846320ec38940cfa15a3e9c0ea910480131d7c067800900fe0a9c0bf860b204e18bc31c863d0c92508427b84f30eb65dd4409834905d20bc4170867b0e2e1154bc98245004a4f045dd93250e2649846eb4009819e0a9c409875f0b7616f42da860702760024aa99287267a1f9c7a09453046104d6576884515d50026153813b0b7a002499884731f5d0026153817f019e04ec98b81bb0c9218e4317863d2eea16f42dd859705ee0d9409a933d105a1abc9a88008826b08c417496050d5e00265dd8135062a0cc4004911b22e2072c7de40099d6e350c6a38bc51e02146c0048ee10cee4daa004c87300110d961978245267a20b42298aff14222b0417ac5591e45091621e8b4e846353b422d4135a00e458483981d70489044e5708ade819f0a9c31e863902fe1d7c067933d022613dca658da90da6182c03d82990d1e133499780290dfe03641934113819e4cf4153863d2eea192431c9145022601fc81398392a2606ecc4b81352f2638fc01280d8822719246c091451ef215a4067933d054e18f4bba86391026165c2dd85bd0b6a1b5c71f82f5039254ac41c869d0942044c3d6989708a608c41de8365233603dc17b86af13f62e7c0068d3a8daf4cbc37b85bb0ad24cf4bba98970abe06ec09a455f90260ff43f58f35107904d634e8f791b0203dcb1a89690ab63cca067c63d0c720a9c0bf875f026a13dc30585bb0b7a16d406786d70abe01ec14f80d929da00a422d96c91d79157e40986db0dba4cc43aa927b0abe0c74212854d13a2116a36bc649054e18f4bba8e3f02fe04d427b860b0c5e10f40678b4e826b0a9c31e97750c9218e4317817f228a36047bc86d72a561a742508033011604d403f95ff0c162b64a8984d709e60bd40e480f7063e40948cd89fb10d22e7cb5a8d3a826b0a9c09d8135296a0ff209ac2a7026a04ec2da85bd0b7618e431e862f0c921b5ca95869d006612848a28d810ad25dd421e881301ee2d3c17a88390f5a1094118845b06ca0b14b0282f72c9e1abc81288688daf45146c09775087a3d1c36b813b169d25a67fb96348d3b1a743b38dae8c531d9c867455fa6621f9c18f86a0854f1d7c153855f00fe19240de8f590311157e153875f0b2e2ba432486390c7a18243038ccb10321f1c99e932f1ffe231c6d486f70e76507c7478d47004206f49a8931901f25bb40c083010e1e543413e855f016a350c75b8bbb1e9e18a475790ce8c5303b4b81851b12d218a27a7c301048a3dec910916c8abf1abc1808d4715fe157c7588fed2619157e7bd855f25a93a3e9928315005238f641e879d1351332e3af82a70c9200840de8f592a361272570c84515c12e8e2a79682854f0a9c31786390c7a19245d182a70c9218f431c902700fe1d7c99e9839299645147bc8d81037a625c38b952b2c56098405f8de72a1a00a401296c92f1e60ec6a386af1c7e3a3c9868aff094a0f9c863810321552e8e813807f0ebe06f4a9586d709ee0bfc0bc8afd9c7e412256dcf4f22dd1b5e7bc8d8115b22bf43b58ada854f0a9c3e3933d0c922ba42cb875f0c7218f430388c71ffe36a40de952b1c7e1b5a153c2a7106e20e432486390c7a00840de952b29da52ec22d42f59996360200bc76b002d0a9e32481bd0c0e182431c862f0c7a0084574875f29662e8c027967928da3ffca8383d3005a53443e596c908b63e046d482f5054e02125d1c1bd2a5610f471f8b4f958e2a5c5648ad115a62b043db877a8daf45146c086d70ece2e8c5a789928daf36046f391450dae3d4471e507b97461d9c71e4ccb99961d9c8035065970630dc5fd8a4516613dde7bb8c5d187a188463b501d9eee30f27fbc76b00ed3de683d90649e9f1dac89e4eb79ef23adc0e581c91e9d38fe7b890811fee407471f4bf58a3e103257ecd81228a072c7c84adba28a072c4c94ad995b62bdc5fa8ad895b72bf456d8afd0c462b8283dc76b20f5420e3af86570caa4f6c2b450818ed63dc27c8cf910ece3ef27a3d01d1e8d41ee3b291cca0cb47243b3923e9eb746547ad9046a03b072c0e4876b1ea53fde3b58e269ef73dec83790df1fee451c89783ab256d3dc686a8f479ee2072c0e48f469ee33dc40ea90649c4f41bc7bd81d521bd27de2bc89f69a87407493c8d43275115a6b0b85690ece389a6c0d27d1b0141e60e881d31e95357e5748d5ea0e32f1c61e8b3117f61eec9944f7da0e2076c7be5007a00e442c0e490bc9d473ec4751505f96ea2e1c5b882b9172507d60fa968ca0b7024c05f5059a97a0522828d25725f6) (ReplayFast.packedGroup 6 0x26dc2e3871280af3f6417582530e790036004875f001a015c164875d26621d7427b81fb0a7e02bc2ec9663085e507c336927a8593002402b81fb001a5a84409958d2af214fc246966300061924c1d8333038a18bc31c950919ae01ec81394b50b2e57dc01085b927560f9c6c08325255e41244c98f650eca0b221f3c83908523b72199c4f32772128c8138d7d27bd015e00680090ebe18f402b875d0c924cc40e28429015f1d743f387550cae204c29f80af05e218e4a1440af8a7e1cd433698330d05015e004800d0c9202bc31e81c50a7e18bc02b883908523cbcbd195f70b7200846b5943d08b5015e006853f2af220f43f58057030a479c01083fc80af0024b50800d0c7a02bc324853f0c7250a4abc883d0f1e4e1c317848d00061d7c18090490cf2041c4c9887100ae497c03f90272f4600b40178f2f17860d2202bc0210b2e19e44c9887130760cc43af8ddd0d62015c10c40c989e614fa057c63d001a146400496a10ebe4ee439a933d00fe409c31786390c92121419898cf038a5634abc853f0a7626cc2798d470c1605740c280c9107210a46b58f29034e077433a80ff064641241f38349058a0ccc2168329094202bc434887f02523d741ac844a89433b0c0e78e92889702bc92c935509be226c6d391ec885b1d942158da711364d540578df7039e3a62215cfa3039e4292199c3330daa45c426f916a87cf3e5422d433381ba447c92c4323a96a09ea064c75f107a52d43c7978124ea0cb2006c0090ebe10ac31786390c7a3cbcb648f29001a4cf417880c9009a542404c90271b921f1c4d442f189ee36a2064c0092d421d7c31786390c7a19242158f2f001a4cf40e2989708b23ca412f8ea106465b246a383313076032403f90272fb258ac1a486af06023de46c0869d20f60bc47c88333039e18a48484333973e2bfc1f390ce8193117479796c91a8e0cc4c4b81c508b23ca412f85970c12181c25786af01924c5c2258333094a22840cf906504321af47ae433388960c041988ea126d50c8e3af842d00fe409c1a4873c85cb073c8674193932621c2064c3311b021a7407e8fdb04fa41ec0b3969f042a226c43e80c92aba158479f400d8c92071431c863d001210ac3178f2f2d921d7cb508813032620e441d800d00fe409cbec93df06620b9427b85430db6532c17f86a102ba0c3c191836703ba1154aaf83bb1b1a412419982151eee2a6c44d8ff710fa2b82199cf7715b50c8e0e28f2f1b7a288c22d42e5801218f431c875f085618bc79796c903260034813807f0c92071433b86390c7a0024215862f1e5e5b24b508193001a409c9ef8d470c920cc4bec8a2f107611740e2843d1b7a061c409845b058a176c1878673202e19ec6fd83330155003641d88390c7218bc31e8f2f1b7a19240e296a110261d7c304860700422ba422d901705ca1284750894f1b52507c25786af1b020034a84831f2c7227ec8cd830126d5003679780fd001a09f47ed400d9a8e12842cb983b1ef2360434e8fd9095e1abc83d82f102ce564400690c0832719240e2862f0ebe4cc40c9807f204e4084191867788aa0d242edcf771ef10c8e31e8009085618bc79781932fb228bc31c902727be1d7c998902100fe19240e296c92d4258ac18090490cf2264c43886731eee22843be4193a66219240e286390c5e10ac004802108b6064ca848cd7076e0acc03d94b50eb60c94015827a832710ac32481c50042181c30493310c7218f4004862f1e5e5b243af96a103264a1c4bf91fb0645064e6a3833108b60b142cb93311e5e1d7c0c98a5d095e1abc8248993020e21c40b38673262e0944358852d0cee176a52ec7cb1fb25ac412980fd1fb5253e3e587370d051afe8b9876522dd10b63e3933d104a1bdc71e442b8c9218f431c875f00125a840ce81c50332114c214842b085a1144226933105ee253c35f950919ae036c81396391b021d6c1928597060257e4824899305921d9452e49938ed61d9c51b46bf8c921afc0e2494f89ee1b6c6d490211e7a01b414c8235129d1afe31e904900125a8431c933105ee351c324875f066219e40838167132621c498c86730eb60cb414a8349204e165c35882e10ac2176c66588a08d6336d40b382151a361ac435f8c8699971d9417083d50a463a624c9c76b0ece36d2438c67910e2264a5e9d2171a7a3eea1e6c83907992e865d0936b0d6a3e14905477d8efa03b406f8fba8efb351c5cf821526d6227c50f901886670ccc57e877d02c2560a35ec51b0a461d9478c46798d7a1d9433c477da03a2fec61a8c3d069e1df257ec00326d638d426c8e7095c30ca428890cc953730c480e90708777186cbc24365823a00846dd42a795362f4a004c75f001218e431e8649077605fcbba836509ee1d74305904f2bee14fca9582a715f90d96bba817f0ebe0d9403f90270c1613cc29f81bb017a54ac92d834915f90d96bba817f0ebe181c2dd853f2a5602f405d8ae10d1e38fc75b836501da1c3c1a4803909c227b413e82a117ea4daa1b2c76506c92fd677087651de92e7e758930d2066353a5a7c56322da15148b84aeda2363dbc2a2911695c357dc824475d89ee408436d829f2e1912763ae876b1e890eee31c863d142254ac32480090ebe02f424e807f0312365c067875f1c7e412499e98550e72532cb158485228a36041808aff041a)) (q (ReplayFast.packedGroup 6 0x44409e81dd10260e143d698450775001631c8009001a0444002862f076e06c4a3540058c5e00342de85bb0ebe0024b5080050cae1be432a87010f36587441282f1107a07f43248017019e04ec2dd86550f361c0441e875f05e215a41878dfb0b7a1be441296290b2e091405c8b471bdd005e2b4813b2a4d001600685bd0b761d7c00496a10bea00143f387eb1072005c27b86db250e5d2c7598299054e3fdc1704017800a1f9c17b8839106e1e7c00685bd0b760024b5080b325e218f4324813b002e19f412980cf25e216ec12280b9177609447de401782764bc400b8253019e064c14d935104ba535c7944017a90a4f9437f84331e5259f405b4005801a16d42de85bb0ebe002440987ad0c7a181c0028393085e52d41b24005801200342da88130b7a1eb40d8863d25e216ec3af80050cfa005ca59873f1076015a067caff02260bd409a4017801a16f42dd867d001216d4b5086490c8618f4978881310ee20f421780171e5e04ecb648faf1a8e1abc82480b9019e07bc5dd90db232d02e6170876501721af486981cf1f850016004800d0b7a16d42dd96a110261eb40d886490c86165c1c28eef045e21ac12e89ed2fc21a746c0844904fa0a7417b80f7173e4dac5d080050d6a1abc7c282cf290a034a06ec5230a363b6a067c0dd0d7e280c8b291550a4a208466040b98eca1ad419880dd0d7e158c8b686bd081902ce00481b10019015e3d6842f0d05005e00b96411c0d005e77585b50b7a05fc3d68f3507020fea006c009001a005c0fd86392a55005e3af800900ae18f427b800d1026005c92f807f204e5b8c810862f184e532c3aa87e703664cf405980bd069202e41ca80cd1e861dac36e8fc8819b2e4c4228b9481731cd4aac866f0bf214d4aaf921f0912373c3d640b38ebe015c00b90210fce1d54998807f299618e48138009001a204c82d80b305c63ce44e840b380ae005c004800d0ebe18f48109331036613dc03f8c272996409c82d80b30e6e5bca059c7370fce1d5440982e70cde11cc90f40178ebe002402b84f70c920034b50859701661d743f381b3017a02ec01086390c12413c82882ff23f65734ab8827d07060c04a8689ed019e005c10a936b113621f416884e11de1005e00b8efc81672ba43af800900ae18f427b800d0126204c05997c7250e0b8caa993310eaa1f9c4e887cb0c3a35ac795842f2ad502ce3af8ae90b2e002402b84f70c92003404996a11026033c05980bf03660084978807b12fe532c317863926621d543e58ee91f260c6c80695f90e260c0433480b9042a226c43e8e9f05a23bc417486d681732b6c24e953681671d7c02b84f70c92033c2cb80090c7a003404996a10bea0b140d98717017218bc31c860905fe47ec13e829f054a0f84364830101661f9c35094291dae085477e876b06f102ce82489ed019e2ba42cb88130ebe1b4c9679885129e03fc3f58839054e0b843b5856111064fa463d4057801218f43178649019a01fc02b800d016606cc3af81892d42496c05b8839036641644098129030a58ac20181dd2e823982094cd8120f6059c0d9925b016e033c10a889b10fa11ccc428f2901fe04a46c782591d461dac7a140cd8166015c28c86490c7218f4004800d2d42165c304860715d257dc9dc80cd036603e4387802113da5f849a882f705d60b2441d82f30ebe03e41a4827d06024d444099049061651ac5dd853308561abca868d8526d50bce18084c50d7e262c74f969912062212164c1b30592094a175c2a1296a4eaa164d3510ebe0624824931904fa041c1808bbb006a3a7c51b83d51ec62202129c679026a2bfc5a740cd80ae4ee4afb86070c12165c05986490c7a003400496a10ebe3604067907b02ce02dc41c883b036602ec06697e10772371417540cd8012003431e862f2d42192402b95f7016e06cc41c93b90c720bdc16440b79b02064c82440b380ae02f400640578c9218e431e8009001a024cb508057107206cc05997c7017e3604813859720f6059c01a802125e201ec03e80cf0ad2204c8249639042a226c43e8e9f02563c3ca1595f9000e1f2cab5919b118e4dac05b86b51f0a10aa059c009001a18bc02b883b0126204c05987170bb6467c17982530fa20024006863d0c5e06cc41c8649102652d4a359885019a27e41fe8d8b20bd094e17189d1205a21ca059c009001a18f43178057036620ec32486392d42204c2cb860715d2094c059983b2fc20be426688c70d323cbc0ee8d81019e41ec237816707fa0bae6748e9e84a7204c004800d0c5e18e402b883b04a618f40d98ae90c0e18242cb82c51072192404996a105ee351c16480f9233e0b8c179870f0e2636f4bde80230d5e54340428df104fa0c041758bbb1fe24daa175c5631252038c5dd8e8a8593360483d80cf1a8e4bc457485971026412401082c9077a0ff4b15956b2e8209f4357901531090b266c08167019e2eec10c842b016e0dc414691b884a7024c3e58f932a7102be09a811315b22bfc2ac923e80af0024b50863d0c5e18e43248057001a409c0d9974f20b6024c8248679132621c417182f3296a1d6c38580ae80af0024006809300ae5f1c05f807b0e79015e30493310c9218f4004800d2d42015c0d9974f0b2e1d7c82486791326041c43881672dae008498b8e9f10fa226c5dd842b146e03b46d340af9026) (q (ReplayFast.packedGroup 6 0x7548334b25839607247a44b1bb18a61ea215c42b22992c66a1c856c8d1f350c75b851b0d1d2c4e57f880323b52c463b6876f0aa52bfe40087ff23ad25e64bc914095fb60744124af9a0aa073c7b04aef8ffe200c8f14ae98ef2561c3bb4ae789d2139c7194ae1851a0a1c8c04adb86460cb24b4cae912d10c7618e85549537210c5c94a8b92723b7a52eca5d14c526ce4d98b829493292421945fd900617f2536cc93172a0fac5ec43f5a5ea36ac1fa43a5874a3ee485383ab235117ce37f938e8abf0a442af43a78be60e7c2e043a59f720e9c1d2907e8a6314c4bde4135951604d48514a5d8fa61f7c5eb4a378b0617ca511d37b0add280e3b4856e93f72c4c58c8b1b05722c424f6cbfd18960ecc5e449d1852e4af24dbcc0b07d62f024d9cc3b07d62f1a1c1c3831895264e27385fc931716142e2497f82d63f324b4c5330b85257e120872305b5253e155880f2fe921c6868933885ef0bdc4384943989e12ec645492986e63ab2491c7d7100d121e24384d49207210c61d48d78af215d462848d1970e316c1f58bca919b24e42b748838a8a47ba43bc7e10fca2fc2439cb8b179e0fac63a476b8fba1daa038c7e500e109de3f787572d4e131c13b4871a66e1352436cc73108a31d2435cccd108633421ffc4bb07fd14ee397853a90771d2425d892b1302152c8a789428dab20343a486d48ed71f7c3b547f798a21fdc6344837979e314c15c8c748feb210c62d47c99086312a376cd0d0dda33ca3cdd35d192d1e0e1a9839a8f032344694477d98620ae45e344c38d96130a3b5c7d317cd1c2e3ee87e1191504fe922813f29c11b5625d864f0af24c7c46b870b12c6030415489810daa0cb23b2c461179d1d7641f8c7482172dac0858b2487db0fb46754755907e302a39fc83f18751cd641f8c4a87eb0fd464747338af21f5c25d931f19fa258c4c087ff137115ee328857b1345005600a8471194a14e4711470b8a024b1c4c4413f827e53f237bc9cd1396618c66c46dd8d665322211c34f08451b5e3ff880123bd1a663cd86988dab098c4a146c9902a161467846bf8ae655a2261c4c30ead11be237877685830b041b082348d7b1bf43828770801b003490546b18f064b9a073c76b01cd1abe6f4861e8777047c1dd469d977631f44918c8c8d331e4c3d487a720d510362068fad21760754884440d881a3db40eb8f568d1b31ac6008441171112e625c8c5c8cfb2a1c5698445152d0cde51182b32c29039e0738bad059e21b446683368cf71b4436780848cf308b4a1d45d38ba63dca33bcdc52e2119ce0488273006119b627a91fa8cd305940b581711f95190e27584e7247d18a61a983988bb7118c5fd45d3a1ae07648a145c7839607247a54569952e2b4c2208ab087b30c441ec42c7858e3e921eac3d51efa610a163c2c70b3e168c818456389be48ba2b0c1dd2b81150e57787c915f114be3dd87b90f7a2ea2287c2631a01067e3a9819e849309241cb43078e4e0c1a272c52f1a6d1336326880f069e5ebc92944c5901e29b225ccb3508862ffa20cc4191345129640a850e894714044af98de86e31d441b893ce8897112c646449d991a2f541f58b90890b298c6018bcf021631d2237c74d0772527222cc0030a4a146c6a8444b8fea3162224c47507b110be92985d306f510b63a797788853061498b440d83b2076c82e43fb8ea662f43b943e7a0a63d7c0e790d6877b0ef480543d587aa07440e78fac87ab42ec0e98f56877b0ef40e881c922110ef682e81cd21750ee627b87788727000c27284d91ced0e0e5e483eb17090de628f81ee86e35a0c2ab427784ee00c21b7c57525c90d1e1a0834301090d161a2834701090d9637e87050eed0cce3a387db27dd0c969748c048637118c60643179892118c17f43078e3e2cea17fc74b0e520aacadf8785265a1e049e942f9a6fe494a17ac72700e50bce9da968285e33d64bf342eb862e0c3c35042e986160c5c38942e78a0a4ed2171c8991136221c9aa9547028d0976084825c825304a429f42e181d24aca0f7c4db03dd0b4607484b88593039c6cc423b88c208ea153c80d30590a769328b8084bb05845af425385122b9a128c7e10d1909162748f84845f484c5f241ef81d210320cfc815060d064e3888e02831357dc22c951a81a303448fd8324826b0e9c1d2908482534cf427989693071044e3e595ae81ef50b4b8a929d2b79037659783b3164d02ae6b180aa81a712340018321063a14ca05bc0b70e65033e77d85230a4a4792064c6f71b6d02e6afc942b07b502de06e9276816740dc815836f200902be5588a87152e291456540ab998a32fa02bc8451875005e7de90cf03aa446a006d2050a3e3c2a004c4ff137d0016004800d035e0014006817f002e032430540178b7614fa002c009001a06bc3af8009001a04440bf96a1000a01fc81381a90362182caff813d0c5e18e431e93df3142508427b83311a8e005c32d86550006420c191803906920b1470380ab2c8202bc5fa8afd033e35dc0e78db8802f00340048005035218f431c902727be04440bf813d0c1613cc27b81b1314218bcaff96a1002e20e482480b91eee2f4a00bc0092d4200340bf80052bfe18f431c902727be06a4088813d03ba182c27984f7284206c4c50862f002e19f405780b91eee2eec91f4017800a0024006817f0c7a) (ReplayFast.packedGroup 6 0x20a421e8c8d31ce30e460498b5167e31cc6338a31069e1edc407864d055609042bc87d7072613144528491118223c446793af081210841bb837b051a06349614bc98f520ff23d1c7c12ba91e463c887a30b892bc60c58e6c8e031c045784bc3974e172e2e58c0e974f20fc3aa844316812e8e41f8c5a9743206434c4b9b87722e025a3c7492ba92c2e5858bea962f0774bb343a38746321a589c2e90eed2c4691695e307312af6395867b0ee128f6a9a951c8cab19542318a3d15791d963b28c02961b20dc60142ff887e0bfa585cc2905723452584c43d28d52c1e9b493f928e92a5615c8a9495bf1f64a6c46f383161eec1a78441104626fc4dd86f3310d2ace2228b6c813b0274384477d97f61df461d4aa395662a8c15c8ade95ef0d34a404abf90862b42557cabf16162bdc15c8aae95ff4124567477f82862f6218ec18b0efd0006000831c84630004118476d80021db2577c00116210f3e00083ce955b00048d3437180020dc254cc0012001129600084a48ac300042b042e980020ba253fc0012d9929ee000901694df00045d14a4f800256b2526c0011ff5287e000929e943b00049474a0380024a4a4ffc0011cc526560008e4492e700045d34533800214ca2aac0010aa908be000822e929b000465242ed80020bb235dc0010d7524f60009550847b000411e458b8002162a497c0011c491a0e00086828aa700042a948dd8002616243bc001297121ae00097588b6f00042db485f80025cda413c0012d451f3e00096828f5b0004aaf438f80020e3a3d4c0012d8105f6000817c8f4f000495d47a1800256aa3c9c0011b191e0600092988e830004ab54713800253ea2f0c0010bc11c2600087128e0f00043d647018f9e2bea37cd28d259226e237bcb471791093e0ee824f153111f623e84c08dd31bdc937454f80021d4437f87110a9d1b9e37f87070ee11b5e03c80d88da7103c531454f8a9e155a355c1d321350f36000881307991a766498bd907663032267c4cf15891a6656a840f881e2b4233cc9732ff119ce57786d72435196e57f8b13241d195e3ea865a8a63195c29843ff8fc20ffa179c00101ea0bca32dc741315919662328bd88caf36ac58388431615195655e84611559151e69b97c31a0914c65868b09161d133e56885f7158d088e2708222899b13a45014459809a19ca1c9c7c10999010e0b18042812f025c298435d8fba21da16fc2df0cf106960328a1e82931f9450e412f808e3f52096c6e90dcd02ae2788d5a80bb117c1ae4043850604ba001c28902590006021864900ba010c3248001194238ac02187a10df21e4c34c800301562f0c0db88271eed02ae650879302922372001c7a10d32000400181a51d06167c0558d570a4a328461840ab8f421a6402194d5015506963d086990002328471586550cae1e4c3698149b0f63dda055cca1000238ac7bb400193fe328402180030f421a6473f84e300023a14055875f271a06946aa81490352374c0458e7b0447147c07496db26ae15ba0d2c04303722c5c72a40ab80023a1432a86570d3900060018e7f09c6010c32a86570da61d7c73d80ab1aaa147c074856f126624c44859355000102ae32b86550da6000c73f80430e021ea437c865b036a06ac6ca8dd302064dbc3bb80ab29fe35ecb1841499cfe1e8434c80031b2a169c53d851f1cf5000600096db1b2a022c0d48dd2815739fc4018e3a808706945d087010df21dc4021405d800612340a48ba100a60e4c027805d00a200e43d084cf0d32293c5cd80ab08b2146c6728e791ce2217c6d840ab80a6013c5d087a10d32133c527892f00a2195c5298a5114f617dc70c4043834a000c24681490446013c02e8ba100a60144021804d007227fc2a380ab08b2146c6728def1b6235c40b081cf2065151e02680530e12000c2468149174239f46bb851b0d562932111c7a10d3225320d2d50b0c96587449e8a7f000612340a487010df206946fc8def0a361dc4055c6570caa02ac65e93c319850696111893d14fe000c24681490c961c043d386550df2195c32c87930ee21e042cb8601135238ac0d284590a3606ec73e8a6f1c99069638086f90ee2000c2468e0d029217d432b886b034a18e40028c9b17ca32cc6618547195d1e0649e87010df2192c3b88a7f000612340a48e2b0f0239f428d899510d6069431a800497cb000c32a86570a3629dc65e8cc312664f0c48595811ced24f649e864a94ff192c4ffc93d1d0a1c0432a86f90cae1dc434e493d8e02195437c865713fe24f253dc6550cae328a53bc51b0add1e0632a86570f02237465486270c4632c2537c8210f01253602780531742133c527892f0caa253460c8ca914f525362678ba100a6013c32a865714de29dc53f93c3125d21ae6d5886a91bb195432b88dd0caa195c4a64b1780061ea432a865b29fe06d46bd8e0b162e365242fc59f10bd2f0e5e18002830303e40c04995994e26546664bd39a0628b25e1c59f0b52364a530c5ef02b1293e0018655149e298424a8a689777380481d4bad853e0e5a5d0c06f00da309a5cfc2032ee9037606e8b6c87f7581c1fd4b818e9e2ba25afd5d915d12d3e1b292e68a9f153c3a896830eed2d1e62582b917f91db63b68cf691970a44141828922ed0ce646583388463205c2188230964b2a5c56883eb15410f9e1f38b251ee6)))) (q (q (ReplayFast.packedGroup 6 0x18f44ec8051146618bc31a804f24aa0074512818b1426062c034401d80a218f4519801d009e007c31781a700da495403786db00a6013419a8aec80d3301c12f8a1480a318e450d404f88e614e489188dc80471a84011804f1486448c3a987710ea60142027c023076a4954b9a862f009e63bc351806914422f4c51240698c7a2762027c62f2e6a495402780690c7a278c4ed89e113be189439940698c7a2772027c62f270a1facb9a804f057a1a32027c1c724aa01ac034804d009e01b40378fdb144a103439f86250c9e294c6198a0913ea283a011c6a113d227cc31e862f24aa18d4512802331de1a8c5168a211a062762011c47324aa18d4512801d0046150428b874f102652d4589872b144e27ac51d89d9141a27d4503431d8c4a0c724f5ca691866277453284732a6a52d43dc8625142627ac9948a0a944f19343278a7493e727a41dac3b5149527a622e8a430e5a28eca60933d13e628ac98d8717141a628c4f448418af21742350ca1b0d4218e452546a1809a014c3a88d3f0d62014452183b5907e28ea028c05300a201b4037933d0db20ed4350473f94e21894528468d80a201343a9832c8ab30704c6981c48a931cfc61f450f907e31fa252cba318bd0f862ba924885fb07746f9870684f32e245e683eb18d1033631780cd0c62547421e82fd1502117423d82b307c2323c3a98581067e1294a958c4d064e098c13c862b1912295c34643e1819a396454040cd819a18bc53e417b8e8a13f42ac8548819b0334220862d02f62104604417b887a5474318817b17fa20bc40a886b0b020cfc3a983e12a56635ca5d8263255e11ec315982b0d1a295c603417b88ba05ec9a042fdaa3a30343188569087a325c18d862d05fa18ac34642fd82f64d046478c4d05661734bb489cf139a24ac46d9451187a289c25b8f750eb24914196850f17b105ee40a952b05fa0cf499293e1276a245c0e0817b0229033651e80cc97cb356438340cd819a2e423efd4b520bd184e5ba8b950fbe2e540f888210ad22dd431a861317112f8e91681c28fbf032cc11461388ae52d45b8454f902248d442f95fd0a9d115e0c5857906a2117c22b881d0c251f0e0b680eb20d91ba6567845f18110e9e2c183a6825b1f0c2ba87df069a04b22f4c6e90bd251b25e3c07927bd2ef622e943e8ddf1bbcaf740098e4a00225c7c11728b12dce3388385155a16dc7794ab7821e055caef8ab696231374b394b0589b64c3257ac10127d12b96273817110b50cde0bf9775245a043c4f892a50bba158217ec2fd1bda3fac19b4ab78bba05f22b3c5230ace609c0954a31aa9e5c3a4ccd22d021e5dd41e583bf1b061774383482d854a37020f7c52303dd064e22882b71332064c41695f5049a11cc56e871707e920b622882b713324bdc14d80bd105a0414253853e905b114405e97bb0a7e16ec325482b86c60664a06419388a2064ca1e468996e604345de41f183e218f45cb41f1972607c441f8b9483e31a241958b91267a57dc0f88b928d1318f43188b9710162e1c40c8b8b0aea1a24396987b0c7620ac99e871717261ebc5c28ab7171a2c543e9874b0a022dd4326872317c60aac42a898f2baa18644e7841510691a265cb8a9b172107c60f88b850c7228c20f8cb83171a07c45c38ae5171228c42ac84fd103218bc41692f117162c5421e85790d122e3c55b863d26622dd454b845d28692b9654d8635172d07c62ac84fd0d661ecc0f88a9b0c422e5c3178b8a956f114c2268b94942f1d4c1a387769423189ca4949a9aa8a0cb2297c7250a5e208a414cc07183e308455b8d0318291a6e34d846508be303a412c5a30bf50ebe08483af02891f8657582b915c91e8e58282b915e91d5e0a18ade88af1f9422b46e98f424aa2249c7bb09251afe8958f89039e41f2356c1010b5204aa249c5010c460dba248c7a102b504b609686e886671d243278501101e1c9c1558fe9129e57544dd860f182d04be61984910ae60ccc1d087dd101630ec50b87b5108630e4c4f933d312e1c5c21e8453186e2e0c5988bfb0c9a1c8c12082ab069e0e4c26289a1114e229424988c1128e4dfc46793af0812523ca64812f0cc51246618832b120630e2199cc3b0666210c61c433398762f1c41783b306662fea13bc75700a609da199c453313d04660ad811916210c5e231833285ab193c3f086bf1371097e3568d02800b1f1ca26832b0c024e64afb94a91052209422986fd000a161431686312da618bc0d981b11f1e26a4246802f04be3a8421e82d531ce30e46048b3f159e0c5c64842d58e2a4b6c2488c9516822e4c6348a3918fe312c56882d5205d1246508880f0c9a210cadc8c3f168a313c4b882ab09fa06263a28856800b1f1c41484532bee513419586010b2e124400292db0c02165c19587c7289a57dc414845309220014412871529524e644078189192a2d045c98c3b18d231d463f874305560d3c27f87dd0af219343d141898c02165c19587c7289a57dc414845309220014a5481891463210c5cb41898c02165c19587c7289a57dc4148453092200149cc81891423210c64141898c02165c19587c7289a57dc4148453092200140c48843168906262cb860106561f1ca2695f71052114c24886b3069e209421e86dd20c60aac4708bb912e21174197812324d2581c2108189030e2842248c8250e2a) (q (ReplayFast.packedGroup 6 0x43600c82bd172e317c01f8d3519de04340c98b6f24d6539c0c3903d2f7234c44b1937f208104365fc810d1a6d006640b803f10ee2e5c32e8c5f0f7e063c1218019024a211464b412596da34dc0928224848715d4326880d047e2db469b8bf704821114311834d274a0a9caf286a3024a132c687423f8aea193440686b3047e35bc4b8884529922dba11fcb2717f2089631182a6831f15d4326880d16d234d4646862328fe0a9c35389c11a5635b400c8bf2831b06345cb4189901a14040c4418d99220d3c0c68c5f0aea19743df864d101a2d1464a843f05561b744b89269114a52c43eb8ad50c6e31b20c6c717192e2e5c32e8c5f0f7e1c7c3118441104626ec4ae803f2ea64e7c62741278c461bca06bc197002902364a68a41057a539c3a9846b0a160664c488030807f317c01f82250aea30fc27f86210e2e023415b8451024e035cbd88187281a0d6c53140d7892a258c06b892127ae35943988d34824f00fc046882b08a20adc38b8c3f0c4213fc2ba86c50d46089432e8a6306b650340c3819d2f62258c06b93d719de1cc413b95e71a6904969e18d2e811b023460740d7892a1f0432e896312c221549bf893f138a52ac2d783750a5d023601f86c5044a1f0430680d70cbe04944dd808d195a1c5c66a8cb90882208a046c125137624ec48f86c501ae1984112823f0cbe00dc1a7803f058a1f0432e84ff031a317c2ba862129c6366c12185ab0a5603a41ba84eb024e21649aa964f014e0234b9e41278e2e2a0a092cc5f044a1b1401f80d7024a25744cb41258e2e1f043268cad0aea198432f860d19aa32e42208823138224fc2d5834f101a15d445287f919a5035e112834f007e1b143e0864d101a183406b86e5024e04946568575114a1c5c66a8cb90882208c4e088d3031d08a6009965281af035c2ba8c5e81af08941a787c10c9a203409380d71149049e01f822512e2049ca558c5e831b1894220852e824f32b4093871719a9049e1a784412749035e112834f007e1b143e0860d24d20494656871719aa110438f8cb90836208c06b89c10752234c6cf412590a2317a06bc60d195a2f7c38b8cd50e3e32e43798ae30d4655cc66486a52fe2333c06b8c9e807f1b1411287c10c9a203401f8c5f0aea1c8452c8a551692304c3918241069e10fc15586b904524ebc20482db051e04943b080a9024e21a41bd8d7511722354467818d26fe49a445286672b7e123c4268861076209b2114c43f069e09042ba87c11182234c262818f86ee1fec6694125855610fc1a782410e4615d43e0885d109e21a445a89fd024a280416d88c1117e25ac46984c524d20ddc21095bf031e0ea413686670452123c424426d8d0a09b2500c761015127f6155843f069e090439187c11aea38dc0c780a88d731ae46694761887e022c28186168e43317c1128897007e2cbc3628c5f16da1a8c35382b916ce55cc593403f987e317c36282250cba2d1401f8c9708a6627ca1846c598be32ac61f42a7984651fa112c2251731090e2ba8621092a366c0b585aa844b1c845d78621092a13fc4fe8a01132e32ac974885112c6258414584eb124224fc29594e31b3603a40b5885900ce22ac4c682250ec24ddc15386df0d8908961128da10485185e2ba82ab069e35d421088f311ea4dfc42a92530b52185a414d76d04e64d44193449190521242481c843159d20f64818c3e905351b491694008feb1fd462f864588a651aa2c4c7b50f6e1ecc5d443c5b10a1eb40df4325878a30343179897296a4cf438b8c0b0b120c94978843d180a2dd46018bc10af220343268d6f119e28645944325a67a2ffc2fb8325180511dec4b8b92878b20643178c03181a162431e94b5078a2ac40a18bc0878b16249b489611292302c322863d0af21f5c2e693050bae523c3ff8803096e11dc3f383c5105111de4b088db12c62604a5a875b107a2f0423b845d28ed19166058c0d142a19142c494b5078a2ffc5588b07178128562c494b5078a2c322c4c63518010f163178c0d0a3218d431e94b5078a302c3eb87b12762300c5588bc126d21dec31285790286258421e8db31292268c6b6947106962dd42fa813b28d2517c599945d0b110f16bba946d02b605641e285c50b8600b4040946294272b442318c0a856b0ad4bdf4615a95a185427f8c30941f5f440e0436b86d63362506c35303ba5dd453f83cb0731282e3f8856081af0acc19f847501ae4cfa504cbcb17fe0ecc62d4a07825e30fa4fac1a129cd24de3a6893693e71134b93492f84be24ba17ec4e709d648ca00ec01d05f9064e00e819293d7007450b49e9803a2af24f1c01d1f9d19ee00e867a8d5f0074357419f803a067a1a3c01d068d0d1600e834493c3007462b49df803a3e1a082c01d0209277600e8c1c8dd7007437549db803a5bba4ecc01d1ac11dd600e87748b2700742c9492f803a24ba12bc01d04ad207e00e881e9337007470e48dd803a35ca39fc01d1c2d1b6e00e8e148d430074702468d803a37ca29cc01d1be1143600e8dea833700740cd43b5803a379219ac01d2625097e00e8de081ab00746ec4085803a3742037c01d133501b600e8dcc80d700742864069803a372a029c01d1b9100c600e803080a30074042404f8e9e61da026c1b11315008e53688d10c4621ca00fc44124910076011801d14660354525401d8046) (ReplayFast.packedGroup 6 0x390c00380130b91040e69c828305220a247088e571bfe0f441eb8be4800f01646f18597001e1944326811b0bba5e3c0e3800700ca126c484889b0ad6392a003c5dd02365e3c02c8de30b2e004c6c48035001e194432680c50936242448888852d4a5d246e3800703e6216406f8d68818b1384725405f80b6071c02c8de30b2e004c6c483a10ca61944327864d078e3844030826b116e22e443e890910ea5a94ba4849b1b8e002c02f81f3018a35a2030c2850aba395a02dc597002636241d0800f0ca61944327864d06ce18a41e38e11026221ec44088b5121a09ac032849a80b3165c0098d8902f2003c69c80590c520d4c4b983c7079628343438e4b1c221d040f48dc70092016c7218d6902061384071954880b3165c0098d890742003c69c86530c9a049472b89d91c3e057448880591c8616e42d98061127a37fc5708e2d06e6091c948928882bb049472b85970026362469c864d110a22cc0a88dc70d0e17740ae8e430b72018449e8dff000638b20aec11703c6569c72386870b9a1944327805909b2279a092c1250b2e004c6c4814b1c8601644838911110a05444768dc7014e1a1a0a8c00f2a99052e1d08d390ca6193c2dc85b3127a38b4148826b1c220f441eb8706824b165c0098d89001e34e432688b7117a21f44558909123a016472185b90b6624f471680031bfe018472b80a70d0e55346e340a78ca2193c2e685e71c8e137c260406189e62764a019215053e00bc11689db06065a6a02dc281050a387c4ec8e5680b3194432682171c95004e00980591cde378a009c0131c5a05e469c827d051a0a0c14882891c3e384472b8dff07a20f5c02d8b7309ee2ab47258e4300a2060c2ee80f91ad202ac6a283791c8d016608783a1001e34e432986510c9e193402c89f10b2e16ec721805b1c2209ac45b88b51212226424d8a7900be391c10581c72b4d016e1e883d7047901660098e2d0742003c69c836702760fbc19b88e5038e2274107401382f2003c69c8999077e0f1c1e581c702a208f47088a5f07ee0e3409d8049204e390c7148dff2dc600e413f821b1c963ac46f1400f9a72194c3278061001e378c0b3816f02da05846c48e4f1c5a369400983a1077e0f1c1e5823d1c2255041124013801e378c0b08da502ce3624087816d1c5a05bc727806302ba34e4328864f0c9a40ec55b96030b9a165c2dd8e472dd6390a007c013001e01546d2815f0352362202ac1e3171d003e0078e2d02e205a40b18e4f1b1239bc6d2400f9b8e003c6c4815f1b4a05ac72780131a7201540ee821b0bd101566e3800f1b12057c6d2816b1c9e040c02c805500c20574329865100b6261445a8849011e35a4092818d1c21016e00997471cae018c030864f0c9a1b0411f93aa801f004c02d805900aa05743298651036a394c6a2808b014e003c6d28109109221940a5400f836a351491681c703d235a4a038e511c3e37fc166800e814f06d46a2808b0026016c030815d071a08946ff88ad10d2029c16697a51c3d08fe15098f4844b194c326823e8027016c03086530c9e0e840098e4f02d605940b88d891b4a38b40d483c71b8e384413588b726aa089211fc367071a08fa112c1b51ca63514045814b8152148c72540138742016402a80610ca6194432782251b4a057c6c480131c2209ac45b81a9056d004e1128da502c638b40af8d890742016c02c80550ca619441e08e41035206d47298dc71a8a075c084808b1092004c432888d2d6a052c72185cd14bd0ade6e38109109609de045826d836a3512134c08f048706a46e3423f848e37fa112c21b0742016402a80610ca6194432782251ad208fc07f8117021e371c6c4808f02d2212c71688b7078e09ac708423f8742018c030815d1a72194c328864f2bd6569c95285cd0bba391c2b084c1123622ec135823e844b018c030815d1a72194432780f3044a57acad392a50b9a177472385610982246c45d818d047f38441e383d11c5a08f40b48d88844b018c030815d0ca61944327802d004a053c08780d91b1215040b48e2d078e0f2c7088269117a247425f8e4709de20b433b418d8ca66382092c1e901e60a5c1e395a91b8638a4a7c8a2913a25772083c1071fe504362e981cd03a63d7a06ed34d25824da201fc8670ad500f623182fe802b197401f80190e5e005498a95fd0e5e141497387512736638c1b88311068213d43cc8c1a802b043401f801918be1834092803d0cba1cbc29a97ab01ba1f44283870d06ca1af41518015031a192c0da82c71c265c9c531418d8e5e1974bd4962713d61814bab8a62802b1cbc22d81b903661bac32580150bc2191a06ec5070e5e633c9c3925b1cce0d943ca8797037206ec0d982a32b9a192cbd49627068e5f5c0bc8121006100f632e8019007e317c086812501761234afe92b1007a496c0dc864b2f521cbc98d80a501ba063c34440dda4b610f4397865d031a03740c7c753248a4c044c89876831b2044929897b118a257c15487530e1100f601e8623192d049601f80190cba35fa01ec03d172d043601f80190cba2b7201ecc97007a2d1200cc019021a4bbc01f410d831a303a00cc18d181e00fc0c9810d0e3e00645cb8c5f044a061c1218b6916a6063c2808125047d090e0c3871f088a26fc2808c4e844b539c531418f8a022acc4df4125a9ce5c9c0c3843d137d))) (q (ReplayFast.packedGroup 6 0x60c07c8d691a8a011401995930112018442480ff02ad00de1488003006e018480d903b1b8e362419d811a80bf002c71680030c9e193402f8e4f09e6276404281251cae157c14d8e111bfe029c81d8d8906e614da053c0370c9e1934053806105b2246a02fc0fb02ea002c7168e4b0ca6193c02f870f00a2384413e82a31cae02e4ab1898480bf139c0ba80030ca2193c27a84ed1cae391c05c898511da13042e686a88017000c4644007838e27c42cb92948007003c0018e11001605dc1e18e4100be390c003827d050a0a0472b8e1f066a03ec07a80f91bc635a46a281d31cd1001e0038e4f015a139c72540ad8742194c32780031c2209ac326800b015a22f44c688bb1b1200d402f8e4302ee01240038e4f001e216c06d89dd1cae1ffc36140ad80be390c00583cb077e000c70883a11a72194c327864d021e16dc4f8958906ce37fc13f954280bf002c0018e11000e393c1d086530ca2193c32684e302063624087805f04fe37fcac48597015a126a081c0071c9e138c0018e110742194c3278059015b243c45d826e8017000c70880071c9e0e84329864f1c5a0a0c13588b71212040c6c4800b1c86138c02c400b9c5a000c70882830742194c327826b116e22ac0818d89023637fc31480071c9e22f44c680b91cae21f49aa800f09ea48543389403058a00bc258969b0b2e146405e812b1a8a002c056411b8ca619341b982468207001c7278e2d0742194c32780031c220a0c13588bd131a02e472b88b5113222dc9aa817300be390c27a81031bc606a40da8dc71a8a00cc08d82a3053e387c1c58dfe82370e84329864f00063844141826b117601240038e4f00a2036c5728e4a8207003c9b982151c3e036c055c2a30669017e1d086530c9e000c708826b116e24240038e4f0ca2193427180138936167c7294003800e393c69c86510c9a0f1c1e883d71c5a004c2cb800302e616dc72184e30936243c484896d113602e472b805f1ab21c1c2c18a7f038e39ac1008de31ad2037c5f6405f800e393c1e38e2d0026165c326865107a20f5c69c80030b6e390c271849b121e25b405c8e571212226c488803902e60f4c720800f1bfe0a240558de30206036c033820b0096017c2f78e4682070a646e08e471c96012c53940ab801e06d46a282e11c95000e00983c71c5a0f5c1e880071c9e0e846c486290006238c4c380ab1c8602e472b87e304a637fa05cc64f0c9a201414884eb0d8502ae00381e10025000e6c485971c5a34e4326887d1156000c6ff822b255e1f2c38380530b0636247278e53276e371c34380930389004e1e38e2d000e393c1d0800f0c9e19340098e57100a0a4427586c3131a23ac1f940598ca219342d3849a80270f1c71683d707a20e8469c86530c9a004c0a583d707a234e43ca80b9020602ac70f8013078e38b40038e4f0742003c02584dd1c9603bc02c8e43090655847398dff13e200dc6c483732c1102e60558e1f00260f1c71680071c9e0e8400786510c9e17342f68e4700961374260891b11da23a4944836713e2362401a95b51c9502ae05c814f1c96046c2f6858d1c8e02ac07180e91ad211646a2411b8172004c1e38e2d07ae0f441d08d390ca61934505811b0e0d02e600983c71c5a0f5c1e883a11a72194c32680b902971c1c2b0811b9ab227c46ff8d8906e6091c45588e304a502e61eb83d11a721e5408d80b90156040e72384f10d2d02e61eb8d391c9603b40718de31ad207a450e40ab800e393c26e804b00260f1c716800f1a72194c32680591c86280c7398dff13e200dc6c4885906e6223a02cc0071c9e137402583a1001e1944327864d0072598403388e7123a2444260849b0bee169c1f88d8906ce27c2009c299078e38b41eb83d307a234e40818289051a1e5408d8dff1c3e08ac50183131c86016405580130172096c33583112766278c11787090b264efa02cc0071c9e003c32885cd1c9657ec729401385da2374244400782f2004c02c80071c220f1c716862905220a241468e571bfe387c27b91fb067a57e2003c059000e34e4141827f050a052c7168dff1cae1fc42ee85e7077e13dc35d414b85060a1471696e31cad016600380131b1200d40bc83a1001e194c32780591c22012413588b50296378c2f181511ad2037c42784d70c1505462f1814b00265b0c0df414b8bc60e84329864f00b2384413588b710fa001c0098d8902f21a1c6e38e5302a216a48f38e4280b301643248de2824b0a5404240618bce391c025800f014e137cb7d4059800e016472184f30bc605e4305405980b2004c6c485a91ca5017e0e381cd29b6371a02dc0ed1c9501661e38e2d002618a41eb83d1000e36241d08d390c9a057496c83731bfe016438386752c02390c723804b14f224245398e4a80b30a4c11581790f2a046c2ee8a7f2dc25b9424186310b29001e0098d89074234e4329864f0b2e01646f180070b7216cc49e8e2d0c52040c96c83731bfe016c135814b1c221f8c72b405b916e21f4b5296a11b8d001e02c8de30b2e004c6c483a10ca6193c3268e4300b6001c1e3805f1c22018413588b710fa2424ba48a7901fe569c72340079c86001c02d80591bc6165c0098d890742194c327864d1c5a040c092878f0f2e1f2c0ae8e1107b609ac45b887d12125a9453c8dc71c8e179c0fa415d87424abc7a68dfe824b) (q (ReplayFast.packedGroup 6 0x16e02480371bc6392c0018da500b635a40ea8dc71ca6003c0d48d890b4628c4033c1ab1a89012601b8de31c9601246c480031b4a019c084824280cf392c01b8de3009236240338d6900b6029c0d482771b8d029e0018da5008e194c32889ef1112029c42540679c9600dc6f180491b12019c02c80a7806609b202cc0e30016390c0018da5008e003c32986511096016444485410a8a051c72385cd2851019e02482691b1101260058e43000636940238035020201242e685cf00b6391c6b4942901c6150402c8089011e35140d58dc680b3194c32880c68093000c6d284e7133a22444ad805e80731ffc716958b1cad00de72584e701da01246c48035006e351401c80590b46394a02cc0032d5e369201cc0031b4a071c0e780591ad22474a9580390aa2391a01bc0031b4a00d4007806712b6029c0e78d6900b600da053c0031b4a040401a8047001e194c328820d1132221c424899d0112016c6b44067801e228c02c820c8093392c27380031b4a01240e481cf03a2371c6b48e41062a394c70f81af1a8a00cc2918a8b00b1016e0058e43000636942e685cf0097598c72340499c9603b4273800b1c86000c6d2804b0b2e4a542e685cf1c8e598ca148d690a8201249b1889917d901260018da52d265b3c024404b81da139c0058e4300063694007820d113223b401c8e472dba14649bc85412852173444582e30093012c6e340398ca2193c2e784c0802738b408d8dfe8017392c32686510016031424c851b1ca5002e062800b1bc6016c0568d89007224440248e4f00063694023800f00ce09f40098e1f051a0a1c7168dff071a58aa009c0031b4a011c00789110072019c13e80491c9e02b46c4817f1212392c0098d69030613dc72b947b014d004e0248e4f015a36240bf890b10d2241c476803901be391c00980f914ce351206fc6510c9e151425f40ad922222140018da5001e1ab472940a786223842030cd39051a0a0414782871c5a384472b8dff2e8e08ac6ac96e30d2a0dfc029870680b3000c6d28047001e073c0e88d691c820c5470f80eb00ce0a0418f8e108093002c6f18911110a000c6d280491b1204042d39748809706bc6a240498072241c488800b1bc601246e3800b1bc6242444d800f035e351407282148093221c0018da5008e003c329865104ba072408485cd0b9e05144248e470742023c0458d691a8a1544a9582051c820ebc70883112506387c72b80eb051e019a005c9070072002c3248e4f0b4e001c6c440139222243c0018da5008e003c327864d09de38a413e806701c603bc6b48e1f20221c3c29c829b1cae384471682d91bfd002e488888500063694005955d1b11002e4838039000f000c6d280470ca619440da81a91a8a371c04581091091000e00381750016390c001864f03da298491694f91822391c6c485cd1c9e137423e968900b1001e024800703ee371a003c00b1c86012c72784e31bc6001c6c485a700b255dcb5240078016390c0258e4f09c6000c328864f0c9a40ec2e680071c8e11f448a89090025001e6f1805b000640ec2f685f10b9a002c721804b1c9e138c02481c71bc6003c69c86530c9a001c1b381dd155a1e9c6ff83811c5a0a243498212809701246f1800b1c8600e4001800f02f2178c0ff8dc7040235a402280df011e029a024cde3000648b40248e4f2cde06fa024c003245a36240058e43001e138c2d38059121224444a988850bf65a942e692ed1b8d002e00180ad245a392c0058e1f0c9e1934025817529f25164024896f115e018472b828f09d21da43604061804a00ac0168d891a7203d471689e1051a046ca018dfe809302b4001804b28b20094015802d29f205d40248dc7245a362469c888100c2395c07a8e2d13c2500c16e8dfe81eb163c20089f9071e1fb42df406192ae02b4001804b29f217349168d89006a002c70f8e4b01de003c14780611c9e1ffc4c9404b8016387c0078de30096227c9b9404b815a000c6088919000602b49168d891bc600d4725800b1c3e003c328864f1c9e139c07a8e470096130471685cd2bc503d67258e4f09ce24d40248003015a48b40058e1f01ea1734a148541136103d67278d891b8e02e6b3a8e528093000c056922d1b1200d40058e1f1c9603bc0078055282259bc9768de31c5a393c2e6828d09ce017c4ac8957116225b46a6930b023602e472380491bfe395c708822b2dd102b60fb81c70016387c72580ef001e371c0f682011bc638846b4404b81d6012c26e906c810b48b40e2405f801e00de4128e528017017c01b800b0b9a378c7258e4f09ce03b40018bbb1c9e378c0078d891ca62554412400b80be378c72580ed0006003c32986512076362401a80ad1ad2011400580ff022e371c04781cb0109002e0568d69008a000c81d8d89006a017c6f18e4b006e393c27380ed001638b4007815b038e4d6c0078d392152217472b8289050637fc5018e10815b000c81d8d8900be378c72580371c9e139c076800b1c5a0c5472080ad0402056a056c035022e0c446e38e11039a01241418f8a814f194c328815702b203fc0e3808590925bd201bc05f1bc6002c7168e4b0006003c329865102f213cc01b8e570546404419a8d6901f201146a280330112178c0ab903b01fe36249218228806f05e40768003001e194c328829109d200dc6ff829b00a2) (ReplayFast.packedGroup 6 0x634564857926d21dec4b18961130225244ba85d103be05dc31c8ac283bf1f5c56987b100422b3c351880707ca077c3989621068a014433d939b0d9a2b2c56183091599077e0b9867d1bbe354a0e4c021159e1d3c1a3987680432b440109038834b160ca30871324590086568802110862b52010c717150e1c740b98021152e06345648639267a4bc45618acb08a6193436e8ab112e20aac0c4418d8c5e031a01bc0371fa505de25b84bb30762b32063c0c702e62e841958ad282e705dc34c818d159605dc5698ac5015e2b0424a8172831b06340d2862f159106960ef818d102605dc56980af15822b143ad82b32f5a06944dd895d0391069650881a50ad1077e0c6817715a602bc5608ac5039221544e28a11034a354a0e4c0af1582265c56241a5961228420c6c1770d31060e32787470fb610644c74177a67a02bc5608ac515961c5c543817715aa18bc5649897112e2a5a0bbc0af15822b1456584950e2e2a1c0bb8ac70ae61f74c4b8a9710f20e4c4b88ab112ba61b44cb8ac882ef02bc5608ac51596193438b8a87312e2a5c43c896b02ee2afc567417790161c5c54387290e5a18cc98d8ac315621d2c27e82ab10c502be56280af15a61eec0bb8ad503062b0c317817315921234311939f10aa27140c68ab1182e2a1c05e853e831b060c56180af15a62b140bb8ad50c5e2b249cf896112ea18d456387bb031a2b3cc2298ef134a2b442678b250d46248a0c6c0af2091060e0bb863915a905de20780af958a2b4499e8acb03062b3cc4f93871afe10f40ee80a50a9e2a5c56180af15aa05dc564818d08a62ac20c6c5010aea1f4c26288c112c2273438b861931be2a1c20b895e815f4e1c0ee989f0e9e2c6cc3b98ef08ba0bbc3518453015d060e99e8acb158a2b442ad8abf15aa18bc9c3925b159207742ba8639158618d456384cf03ce2b34998871708a611740574177881e2b4448181758e721424c4f983503662bf20b9cac50f7618bc31c863515922b0c31188d7273e258449f84cf0b5505be6278735189901960328c7882db1d64993416982e205a4825416ba74e461c1ba91d882bb065c0e04101820228c20abc6270c4a314a042c055010905461ca839d06a65b2a0a7d7ab103d052e3d18c068293152461e41478d362a820a2c4d5311101be4d4806e826b0684323938504624efc1e6412b808e12a2092cf0d03ae3b5208dd11903ae485a08bc7310609043e75d8f050b9e3c1a084c64d0c9e32ea083c075021206c42d48106821342d47d581cf22b5040e1a2849681eb102405482da81e306a430f40ef900651c2075c1df2bdd0396398939b085a191a06fc96b11a653244008662818f2b444818ad4818b1d0c3ee88f68173572c3bc40ad83ba1ea431440a78b22122a044c72509fe0c72033c4e114ed01963ae8c7680c3101c3cd405f943e3d02007c5e5001d016e26e82fc80b316245d5404b81da0692024c80d029100fe3c88968807304d48d7813521760eac8f0403789ee47ea01ac4f70a71003e277800f0d15004e3358ab8801732d43118cd0800f0a7c33897392ac1000e0b6829126d500060058e430006369472580071c9e13cc01b8de301da000401a80331b1235140bf85bb035e371cb78888a801f1fb43054001802600046a28e4b006e378c076800b1c86001c72784f3000636940078e530a4615ac17181c50b9a05fc2dd860a8027394c01f8039006e378c0018da503a2390418a8e1f000e393c0058e4300023514725800f0a46004c6c485bb02225e4c9b981dd000e393c0058e430b7605fc72580371bc603b469c889b113e4d5449a82c9099a37fc72b83850bc25b82009c0371bc63514725852301da002c72180031b4a003ca4b889b113e4d5443e893505a20b2428884cd058a37fc1b392151cad000601c803f1c9600dc6f180ed000e393c0058e43000636940238d39035e03c46c48013038e0744a958e41063e0c5406980012cce384470f905b0e6e391c140983909b6165c57a40139c9600dc6f180390016390c01f80071c9e06bc6c480031b4a040404c80ed001e15acb3288991136227c2cb8887115624d4b16938b0b9a0124723847f28525b742a0851926f2606c0328e572ac25b8c009403f807235a401f8d890006369408080371bc635a40e78e4b01da002c721800f0ad6599444c889f0b2e23b444389352c5a17340258e4728525b74afe85410a3249c42b286390c761d7c298404b89b6037a01fc0371bc6000c6d281cf1c96003c0d78d451ca600fcb874039806e378c72580031b4a371c08481c9007235a40478058807300dc6f180031b4a371c0e48e4b01da002c7218039010e022c6a2888b2cee173402580499c9600dc6f1800f074203b40058e43000e393c27980031b4a011c582827d00c23a0470f8185062a0c441d240398006369408480470ca61944425889b006e378c0018da50392392c007856a806f001c3248e4e800f000c6d280371bc6001c080810904863622003c0371bc601240538e4b09ce000c6d280470ca6194402d80071b1200e46e380ad1ad2017c4a888490112019a056ce4b006e378c024805b0072371c0038d89001e06ac0f28d450a82394c07484e70b46159a01cc0071b12139c05c4007814e139c0058e430006369400781a91b8e07546b4800712a2264c2fe8038814f00d4019826d1b11))))) (q (q (q (ReplayFast.packedGroup 6 0x636a5a815c83131ecc3db8b8c82f71c5c317871b16722e2c3db933d28fa26ac637866512e225140bd8c03087e0d3c6bc94b510e505ee31784530c7a4bc4ba0802118a618d45e794eb18c10576062884303ea057438b8b4482bb01240628843172e00640fa875f267a320cc0b86dd12e224940ae8c790c6261b40c68c0f03e6628c0ec862d02f6313a0aec64d172e1c6c40684ff002a4bc42298c0f055623843b188568093625c0fa401983ea625c0fa8717018a210c3af933d009220f45cb8b4519064e1cafb92ef00321e546078c79288a061c0f940498c8a18bc99e871700924e1c5c18c3516622fec61b81f30c7a062c01040498e2e4cf40ae86b30312012421e925b2e9e117483241898f8e1f7a0aec7c7180a315415c94b517a101263c786390f8e1ebc31787170c9a18f431a94b5296600843fb8b0d08ba01246208b3517fe1d14280841e80931bdc2fb815d069a01220aec5010e8a2c7c20f8bc0818b07d40628717168103160fa847703ea057410c8c75018a14041148c3b0312302c229927125e231fc44b8c5a831307d40ae821918ea03142808229187620343a2818b055610fc1a781892e7a31fc9cc8c5a84534e1cafb92ef30aa496c3e28c5b18162e4c21e8c7f0316185a10cc0c50e8a07d4c368c0b312e4cf440782ab19f22e4c63f834f031213ec27e8c3b0e72496c57e81870366108429e88f3091a0be20c4c64d0e3a16c4431876712d653220aec173018a07d438b821b312e18c45a08b93267a31d438e8c7f0c9a090410c818912e222fca648767275e0b5c21e8cf9014a057460542198e2e2d041558d211815031606282190c7a18e45754219818a08a431d8ad0818b031410c8c750c5a08a63e48cec843347dc062c219189603146054227a5e6321a062c1f50e2e2d0431c863319f232540628c688433312c31c81f50e2e18ccc4b933d16822e4c63f824125de114c50392f110a21fd20fac75f07ea07d442282190c72312a10cc75f07ea18d43af83f50432089631e8172843307d43af83f5044a07d44228c691d962f5c0a187e504321d7c1fa822729be321a113c5010af21c6440484bb07fe252c2eb42198ebe0fd4a5a81f5108a302c3af83f517ae0864634863d20920884112c62f10d908863f2880908ae206c10942198ebe18d41fa41f58ebe0fd431a875f07ea18e43af8c6b07ea18bc31e82192092324c40687d7189a14041108f67044e25844a494b503ea2f6498287fd042508863af83f50c5e08643af83f50c7a52d44b290491926545c31c87e718d6313486e8c890e8a260c32b42198ebe21b463b4085810a2f8a10bd1d50a8a474a10ac6f71881084e1a8845f0af262c41138579315d084622681a9041504362e9810d21f2072c7cd420d8a5a073c355420b86aa26ba102c30d2a560cfc42f951a840307741be870683ff57349a8877283ef0aac1a7864d1016037c431414f85560d3c21f81f30842339c47984fd0e8a053a0bec11102f907ce1a786dd055610fcc4d414f887e0004108413586ae092206ac43b036610ca035c397054a2c5a033c64b00ce04ec03540ad80a21dd45d6406786aa003c3bc8fbf07720e640c2805101b617cc9538439140a0e740358597089e1d7c1b388170c02053c1d09741015a11b41e085b30b0e161407286470a821d4491a8ae916be1a04b94825b2cda088403381f3080e1a640a48219026a146c06a903083e71a6410c832880cf1a640a481f7117a07cc49c8ff90652019c7fa41f784de44c4897851b225907ce45b88bd10fa24e4098851100c615b4837414f86aa0e6400787791f7e5b2a06ac0d51042111a09acfd7039e3cea06ac8fd11f224d444d856d00c60852035c00f07720d543bc81dd102e01ac1cc8fbf03ed01ae0bf85e10c15003ea52819d06aa192c40b81dd0bc207fca52811100d600bc00785b5076a1652007c1ff0c960d5440b81dd0bc25294035802f057a2924953831502fe1c1c1e680d50276003c28692e70c8d03560bf86bd02765b82035c355057a2924953881703ba17840888031026a144c06a806b079a191a09ac35503920af452492a7062a205c0ee85e114be05fc3b6989306860144714814f275a181c97380a70f3a191cc2b81350e6207ca0ffc3550732072432581f7ae4e5b2a0fac77f18d507ce12d8b1683db0a945d641e3852e0a4c1cb41c9854230920bbc3f707f201420b9c021105e031a010c17700422b3c0c68ac902e62b543a7832b15a6078c0f686251582192cc3b81c904cd07b60b981e300422b3c0bb8ad515a218e45618635158e06345648733159a07b42e1813902760ff4138840483db05cc0108acf15aa18e45618635158e0634564898912c64dfc5688733159a0cac56987b1091a50a4c1d86a30d8e4f3456541e382e60084567832b15a62b543a78177031a2b24a0d81e30c4a2b0432598772602087405581e999ba14fa0f1c021159e05dc56a8ad1031a2b2431a8ac70af218e456189890e662584566894903d21b340f141e98fae50cc45487ff23f1078e0108acf02ee2b5431c8ac30c6a2b1c0c68ac915a21ccc56686cb03c3041432541c980422b3c3a7817702e6192cc3b98ef043a03ec15183352b6105de0b9817700420cac56741778bea05cc30086090c0e2b1c5688699039205dc56041df868a5de20bbc021159e1d3c3eb8ad30f62) (ReplayFast.packedGroup 6 0xe8a01ac75330ee0d0c980872f296a191c10d864b2f5200d44f5814d089209cc0a7819500d1023606b808c83cf1e84bc741a5800a2c3c0a18bf8831f1ba45ea417b928631b20a3c69b028e3f9c5ed412f82f2293a094c76518f1040e3a680510d9a040a090c1a5074d041e15d870881eb193c3a38e5c80bb00646044059848225ac469842e807b08348338f7303b6450a002c0050c5e1c5c01e832b00b2314c02e80f516ba0ae4a5a8b2081eb017402c8005007a2c6c22e933d312e18bc5c58c75314631ba02ec0050c5e00f402c872d2636300a02cc0f500b200f4002989f087a1cb498d874f0c6a0cac99e805d18162ffc6028c01284609045fd8d7f260261dc05286a3065e0b4c9c894c880bb03d401e800530f61e3c31c872d26362c6c3a7863506564cf4c4b881117262de45bd8b7f16fa01746d685f716ee079cc3b8c071e722c4a07ac059007a001431c8b1b08ba041cc4f843d267a625c195872d263618d400c882f103252d409080f520bd048659281212b7e0d3c47888d30cc62c0c5e882b915e504865c98a95153903d6155924b11e6230c0c5884711ae2754830924f26aa1b8c280850301ea0904623405d8aea15e45d24059800a00f4396931b0656625c38b8059296a27ea02cc005267a1c5c59d864d007a18e458d845d020e627c21e989706560164396931b0c6a52d458e805d1652048420e818b151a0ae4542405d96b22a4c591805d165904865db88f111ea131442a87d716aa2a3cc008b4a807b00f408380050c6a0064c4b933d191a086438b862f296a2f543ec86e9024230243ec8219101e04a46398213153e0abc580412997620abc684412196b62a445958b57101a084a083c63d000900f63228004802b2ad43f08aa4800b001400a9897007a4cf438b8121087a114c0838129166a31545c38c5b18625d345ff84ff314620cc0fb4129a67a001438b803d312e005409081290e5a041c114845300b2063c0b981f1043618ec3258c2f0bea18dc03f812f04c258ac0bd862125d2033c1b78c7f188e0dcc1b487d31c1221c20c7c43d031e265c4b3932d27a207d436f8c04831f2fec61b8c3b17062cc42ed98a2820f4cf401e9897002a001409081290e5a114c30698cf1afe06e405d81b30c96041cbd480af0a9e191c06c85e30bbe01d40c7847a8253114c00c871700b220346468b9118fa2cfc62c8c090fa619343918575069e628c44b82ab072620cc61c95d5091a1ce427d853482430064002803d267a496cc4f822f18b1041e38b9897267a001431b807f04c218ec92d8129037606cc9c387970f2a1e3c39c88112f52041c3058179024105ee408872d020e5f1c3a98826824301fc81383492f5261d436c814f2fae2aec1748120829f0c3c18882068243048410380690f9d00169788453000a4cbc39d92f1087a192cafb87c70656005401e8019167e07fc61c8c090b8a086c27f82ab0ae205ec0b94015b12e00f499e80150656053a0f8c1f102e508f632787d5168d08be00c8c8d18721b7c63e41ff836e4bc200ac015190505d60c593d126661852083c72d08dd01363a98b12807b00f463a8717267a013422e9897171631e46378b39108631cc396931b180629143a99310809b013438b803d045e4cf463c817318ea300c2319897167231bcc518b8a809b114c96b403d807a08bc026862b02ea04bcc4f986d30f61cb4316832b047a1c5cc4b933d102207fc325983900fe11bcb1582f30ea61dc427b860b02f205cc523847b1fce282408383d483ff627c195872d312e08740d681b70372192457e87052f4e0d940ff9317019e08fc7ad82430a3e410c1b99190848724a4773423f847e146c2918ea706e63b9211fc23f0a4a463c1b9903e847f3b4478f8ea91e26200cb1e403d845e01340ba8717047a61b4316862b003204bc0b98b3f181200f462440cf819e3bfc8f4423d8e2e05d4c4b933d17062c545c687290c9a61b45ba8dfd055608f45c8989f0c5a10f43c28b84847b625c54d417582ea61b438b862d24b618ac0b9823d00322cfc6048c4918ce533c66d423d8032639a118d0270c95053e00c8c90809b625c99e871730da013462f87bf0462053c316862b172e303c5a28c8318da21e4407864d092a15cc4b883932bca1c2c99d8bda829f08c438b989730da4cf40c3823d313e18b4607814f192108f60c382310e2e625cc36804d18be10f411e8b97181e2d141a788790556626a11ed33d190508c699e8c83312e013462f8231172d013600292f10f8e01349314231b0da1c5c61f8c0f168a1ce43158509069e0aac21f8c9518da2bf42b987d7030e1314c64422f8c6231e4690989703e218c4601822f0c763112117c631267a31d4242822f065608f2117cc6f18ea202c629822f18e208c4c3d823d908631ca118c7970436102c325422f8f820d3c35382d50c6e3182114d865096a551405c42198f661edc5d941f588a6302a0a7cc95172e053c5a241f3894a31720c6d5352a35022e045822283130064225417b88c65f4a0aec4630316108a062c34d0f6e20343ec81430af22b7c46c92e30dde2682024c1b70b8900660fa815d0c8a07d40628843003201240ae818d267a05ec4068717031207cc0f88b7516e2008431a87d904262e220f9c80d0c7a0c9431a8021031608a40f98b1f04322cda114c80d17a2318c10cc7d90425)) (q (ReplayFast.packedGroup 6 0x4cc43bb8b810ef20a64064405d8c7a52d431a94b3011a18bc00c8bd505c20b24639801900ba088412741e38f560d8c72d803080b72b9c0f1805b2479044e4b28473011b006431c81130fce1e7c417875b057a5ecc31e862f060a0264a848cd7011a5e1c03d8b9b04c6094401043058fd618bc3f4863d0f3e5ecc976983f0eb600643ce878f105e4b44c2281ad03620ff401083d5007a008c24e9401176a0c0e304834684a33214624825118e5019e226806685fb42f43ff90b88227044c3f482e12a6a2cda089c79f2f66061cc1f843d0fd61fa43ce878f04ba31a439387b10c5e18e46308c4300e629ac6288c33179a10f422681b104f22e242e48113069a12344bb8c6284c30af4935903c834b069413042f9a19a36fc86242f590de13a446642ef8a4614948ff42ed84ea3f145b842e38a363c0a170c01918cd0b7631696712a125b4a0b5c59702d50b6e27b818500a10b666ea8df5039a397a16bc94d08f508061c398d480cb2054c1780af0712080430d81bc800b0014032416f800a05ba0a4c0050291008e002802285ab001454040cd800a0332169c0050c250b460028a6c859b001432c42c9800a2bfa15dc00516150ae60028aae856f001418d42b3800a151a157c0050dd901860028060853f0014272429d800a547214bc0051ee90a560028f768527001456c40e1800a0382065c00501950a4600287cc851f001467a4289800a4ec2143c0051a2d0a16002935c850700146404281800a349a13fc005168509de0028c3c84eb00145ec4273800a2daa138c00519a109be0028c2a84db0014644426b800a3032134c005189909860028d1084bb00146354255800a30b2129c005192d093e0028c8e849300145b74247800a338a11fc00518ed08de002845a845f00145df422b800a2e52114c005193908960028cc6843300145b24213800a3302106c0051a15082e0028d1c83ff001462e41f5800a33ca0f9c0050fa101b60368aa90d5e10ec289851503e30d8c0184165a40e48342918f0682bf0594857815f206905960b2897e83c713a4275856282fb0014649400b8c5e001431e86350e9e05f431386230016341c57d9877260200d431c86a32852338437c8d130fce0bac998417d87421eec2cb817d03c60894a5f883683c705f431e863918161d3c23994ed28d60af49989535030e10f40f18afb19c2344c5ae928d282a4faa0f1d2a130422d445b189630a0220ea0bec63518d104663dd8119000a1b4c5eb94bf00c904665eb8351000a1734369814708f62f5c0a1817d28a204640a480cd151105f65eb814703c620840be8a6283c72f0cc094119800a514422a81490232189c85d417d800a19543ee87bb0ae64924c268623139605f4316806482fb1954bb486f682d720fc531862f05721f5c00c8bd502d6110ca9a8b1e82d71b8441b40b382d602ca09ac291050a1afa078c3530b16020c1fb81e30c5239cc318862d2eea09541ef879d0fde134c31881c903c601ec09a80f10e221c14a484135826a18bc59980830d42187c0d7819b014e12d4c1a814f800a0fd20a5c74f30ee0a8cc77410b954630c206ac14b155502be0e081c5077605f2046c1e50c9500ee00284b8801f001491a87530e5e4cac2bb98770a7e4c0429a98cf0bf20d0c38684fb0a0e02bc01a86370c6a0b9c007808d133601940f9803b01aa512c33d40d5800a20a43e8892e8077001431b86350d32077450585e104be192c12781b9036a0b1c002816f00be1d2c5d38c0d1686320401d980080bf00142e58c96801f1d4cc3b83430e5e14d401a863705ce18d405785f9260214fc2bb932b246a017c37580d5061e003c00283fd0c6e1a8c2fc81f30d32042c531814f0705042e386810b033206bc0349029046a178433795cc801f1134a04800f035e082a085c439037606e40859028829f00140f980650aea035422e8a5d31be499c25189cd0c46061c4ba8c930872529c3da81b90046504c325410b8bc60f9a02fc0050ea661dc1a1872f0a6a00d431b82e70c6a02bc283870d260217e4c678577246a051c23d97870f0200fc03282150d3a188c51f403f800a07ca01ac0af0e5e14d42bb9235006a00fc02f80d70fed017e01f92350aee1cbc29a8035015e17e429f864700be1fda057c53f0e5e34b4bd4860913d5017e3a9872f0dd611cc06a403f800a48d42bb872f0a6a00d4283875326025d54c3b83410bf2633c29f932b00be18f4057864b037253e40da945d28d6278401f951d058e23448eb91d30b9e4262057c75330ee1cbc29a805f0c7a48d42bb8035068217e4c6793012f5227ac304810b061e20e455d84730d4608540578b0d029b340c1d1410b8ea64e1499897870f1e1a5433f962680bf001491a85770e5e14d401a875330ee0d0428384fb0e1a4c04351853f014a17e4c67932b0c8e035c10d864b0bea5ea4b6589eb0c1205fc0bc814d029e06fc070843d0d1a298c02f876526ba08547f182f51411017e531839b03ba10f4197810b19f61fcc02f8571042a39241d1410b82161d540cac0050d39042e002839b046e06541f69769139e230c169810a832b001403281f30a1e49343119426829f07ec692414d800a0d04b6580d71a2e141c27d86a30e5e098c0a78187032a06cc03489e104ea08aca8e835d2c4e19fc00087af00ca15e4af7896312c226044d1829d134e) (q (ReplayFast.packedGroup 6 0x19e033814e85630ac40a7410b8216053a005c00b029d040e081814e801f003c0a7414b8296053a102c205029d06360c6814e822f045c0a741df83be053a05cc0b9029d013e027814e87f71b9c0a740e581ca053a1fcd8ef029d0fdec1a814e87eb24dc0a743f3969e053a1f8c9eb029d0136026814e87df26f40a743ed93d2053a1f5cb9b029d0f9629d814e87a71db40a743d195de053a1e6cae9029d0f2e2f9814e878f62340a743c38986053a1e0d32b029d0efeb8e814e87731af40a743b58cf6053a1d8d2e7029d067e0cf814e86cb0d940a743038606053a1d7d33f029d0eae24b814e868f0d1c0a74345868a053a1d4c3b9029d0e96bbc814e874748d40a7439799f6053a1c9cc99029d0e3e984814e871b624c0a7438ba61e053a1c4c581029d0e1ec71814e870b15dc0a74381abe2053a1bfd877029d0df6a9a814e86f763440a74379b0ea053a1bbc81f029d0dd66bf814e86e75ea40a74371b0ca053a1b4c73f029d0d76c15814e86935f3c0a74343b092053a1a0c86b029d0cfe980814e867b217c0a7433bad0a053a19bd567029d0cce9c0814e865f4e6c0a7432ba706053a191c6c7029d0c76368814e86371b3c0a743138d9a053a186c6cb029d0c261a1814e860b1dbc0a742fd8ea6053a176c751029d0b863a7814e85bb1cc40a742d38e5e053a164c72b029d0b0e19f814e857f0d040a7424f8eee053a11cc771029d08be3bc814e83270b443928a63107e2f5c0c989bb138e52543188b2483270b440778823020f10f428680cc81df1ec408340d181b200640a780d105a2208413c8579164a064c06580ef14c6251c31c92e3263e0e0a0c9c2d1103a03642bc81a5032626cc9b4808914c620fc57b8bd6834b0b442228b4107d60bb2044c113011103be5c980ef16e1041e3de8b928113022406cc2d105a611044db4089802a18f422e82d1164a022419240c7843a087c3a889e9018e0e7c5a740c78ea227a4055839f0d61014e04e870b0af2031c06c82d100a6032c08387b70f8231fa083c0cb02fa08e417640d98af24da440e8a6329020bb204ecc6914c620fc12e4053834a08bc83a402da5f2170c14c941b005a014c27a930f0c961de410d988303ca0b7418a899f122e0054a1b823680a7170c3c8875328ca12bc3958053057e0272029c58500a6145c083402d8b861e4414c941b005200b424080d90c6221ac10d82db017e0edc0de41f186c207c20f1c55103c5062e0ce82c2829f053c31a82e103160bf4164824f029e0884a5b43038a0a0c0a06ac0cd01a90b7631882dc85b7612c06842a5854a0b6a053c513014d012e031804a86071cbc1b842fd85fa21b412742fd8c5e053a0c5c1131811049e0c5812708820d3c37286e308424cccbc642c9829e18f4164401f88c2007a17cc7d30fba31a2179c83f18d108e61f5834d0eae050c46c8da31341065e8928f83039e41da097c6b712f22a9c1b9857f039e3e0a06bd51902f901a6034894c80630b0401840d1832e5df43cf879708e2035ca2a8239057a205c10d86370c96086c3a9812f040e546c0de89950272181c15c80d10ef10926115827f04820a0a117c2810492090411742ef8fae1f945ee42e394de0bca138c5332f8d08a617782e2844b0b7c17c41e386c2078a109c21304520894184827085bf34ec292851b1d850aee1358755181d0ae6c14834685331d4c007987726020a6407d821d01550a663a9800f30ee192c253830285271924ad9427b8852192a128d535029d07a6b138d2303d2192a108d4490da22ba20c7c1a100d9062682b85c715f100d625580348217019c10894a680271de4009877681ab0b4c5c540c98992036204dc029277902369e8846315e10176221833280430aec6294015a9660234a5a80210312008402e863d0eb64cc431a86391026032403e8081013627a400a952b264a0bcc6bf80290ede051200ac0c9010652d43ad809b00ba192ca2e80810c7a01f44f4863502b2204ca9a8021296602343cf862f266218e40c780d50e220b7c40f8015021606b40d48d5d20be0a54059410b8c5e0a5420640d580fa02044f48083065a09ec01780d51afe145c3b6814481ab02fc299800e802b1c0406a8543002a0ae4149810b0e4a1b52064c05d01920d040f0418f8eb64cc401382bf15b50086010809b0192063a04dc63d296a1d6c998863900fa020c04d873c831f52d431e801917aa3234a59878f102618d4248805d011a4cc40c782c905c20a640a1940b2172200c84d402180ba52cca5a879d0f1e170431e88130c6a124400c808d266200841289287053300645ea8c8d031e0b24170814305f90946646808309ea192ca2e818f0ce5008602e94b3296a50043ce878f0b8202343cf953504a255f427a864b036e517c14e865b0c7a20bc01094b3011a18bca5a863518ea2f5c634817d0442302a128c139068d0176a5a933100ba09441fd82990c0e0c0a14cc75b00ba52d4998825107f60d04b65863d0c6a51b432494b3011a18bc417802100ea0f5401e8f2900460c8c19682bf034e363c0d9958d0529094602e94b3011a52d4317875b0c7a4cc431a8639102609441dc86072f520bcc38a82990e0203542a1801505261b5214cc05d04a252d431c863d00fa5424bd486070c6a51b4324862f052a0ef2128c63d0c7254ac32480c927c2636c1a340c98eb6) (ReplayFast.packedGroup 6 0xc2c138800e806f000c0b98635002a2e7c01b805900c6192c0bf84f7008e182a031c1730006005431a8b9f00b2350c31782e106fe0a5409d94b505bd016600a8635000618e4317952b062a070432580e5046e05fc1d4813b0c1500de00a803700970c54117403785c20cfc00a8635173e000c0b9862f1a8600dc3258295008f181c09c813b068a0a7411b8188806f0eac0238189006e0a72023c237006f04ec14a401d812e2e4a001c0030c95003622080d4800718bc7978015107218e40b9863505c2204cb4696c9000600340e28037014214fc517809f1b7a02dc112806302c2039403b9373113e011c1db8099023e007402c404780ee089402380b701fa01c402582a50f86033a050cf2f2a5e0cdc341409f806e000c00681c50c6a18bc79786391e52005441c82e1102614fc6de806301ca004c11b81dd0f5a07e407e82a50f060e6c52d877c80c729ec11b830503ba1a0a01bc003001a071431a862f1e5e18e4b64968d1e52061c00a883902e60b84409833f077208bc11c82ad04f20c54164830f06ce07741988d4128761eb40d38087006e0eec2cb809f186602840318141015e15bc4998931120a4d540548e891d7e3b24760968f1d6902be194816720dd02861988d4701420ca40f4824506b20c62050ca2f1a8e1ad42b78933126221fc42e93550262447c0548e87039e3a6a04fc331016e08940b08071039e38bc7888e8d1d0e23ec74c403783ba0b8411c82c930760cfc21e862f0512005422e863510261e4c38385c9069600dc05b822500e2073c78882951d2d00de5fd8c311866042420e857305de23cc478898113461eec109400d8006005441c862f05c2204c0d99885078a047408f81dd001a0cfc1dc82ad045d00360ee86392a5618bc00a81b30c6a5a34794883902e6361c006842907ba007c4bc837d0539003631c952b0c5e06cc0b9863505c20dfc072824f20b60b24526829d2f3a04bc0cb8249170618945c540038c5e3ca40d780150362283c05083e51e5e204c17085530592350416e811103f20cc431a968d0c725b246a3809f02fe20e40b9803707a250ec5e2830f0006182c09e83bb015e135c3c981350efa02dc776936a80072f141988d4708ba165c09d85b50b7a2f2414e813512f20034122800320d2454c8a880b71acd003614e800d20c900de0bf822f01fa00da172c2e505ce168c862911103aa3eda173d0c31f6a075488742e59e6e3f440ea8fe085c735242d38fd71e7607547f242df87fa007c1f342d1a1423e7c0ea90fe855b09e411b8e0e84f329ec54c81c484cb08dc6ed4235837a3d64be342338dfa0b8c1b24135826a232c21541e99f7a0b948b84033806603a429196d526aa51ea0efc1370731053ea7382bd029d069617383e482975b2c98b82012aca15841e48234809f0f0401ac04f0296005431c83f908ba18bc40982d308e611e417484fb0a0e5d540c98191006a07a20c8c1730322314a0c9c7e705d5064601d8bff11ae4f7459a40fb81f608c20b5d4010b8628dc23f8232829f01540c89458828714cc98a83910c8d04b645093771eb5049e0b98005029200fc00f83fd0c42265c8ec8e391f42452c4b081cf2146298c52e922d01960dac815411980320b6a081c11304a103be40a80ef0c12181cb6987050032077a077c61d00320d0203ac1732a5606bc03a40c3936a41e406140d185ba0fd408140c3abda41a204bcc7f04822d02044d09921ee07547cc4071894201c40e78fb30a4a3eea038c2df2199016611b8a0e804715444ef401f804621cc00f863102e5007e00f802310e601c4316838305a2298c41f8bd7292a273c495846501960fa431582790e96006417e876b01de0a640a48725032613f4061882100b2302c17f82511fc50166232834d292a273446d932104c620fc51c8a350c5a161400c8809080e06840a796d30dfa02246438abb07ea1e3c2a680590d3e0c8c287408988ca52544e688db264215ec4a489cf1302050c25d89b92fee526413285d509d651ec156857d109501c6011862f10e5008e044860d0032007c16880d1102e008c5318a5d0c0218dc41f80cb164a2f5c2328071087a20840d286330706637c4e592e31282061ca06929b0682025c1c44071811218cc0118a6305a220fc5eb80890c6e2c942328a5d0032007c077838331be272c429807101b31c945f440d1811218d406c808914c6297415d8637164a23dc3a586330705022600c801f05a203bc13c80d100461dec038c2990291008e00c801f01120a644d9401f8046044c20080190046007c59288d105a2101c82f834f024e21cc320827902d6002c5eb4023803e2c9446882d114c620fc01183ff05760464439862b04f1008e1688a6314ba20fc5eb80cb003e2c9400c88d10046184443980710c5a0e0a011c2d114c620fc5eb80cb003e2c94468843d104204b42868872803f006446882d101de18c401188730aea18f4531883f01962f5c52e801f05b61d5200fc34d003d10064db905e87ff2344168905f024e26da0a7cc0b0db62d02038c34d05a203bc4048465292a27344e588db12924b8c9cf88730c5609e417e8573028601c4bf193210bae31fc6438263096e0c8c34f40c7818e053a016c02d029d0b6e16d814e85730ae40a742118422053a14cc299029d00d601a814e80d301a40a740138026053a16bc2d7029d)))) (q (q (ReplayFast.packedGroup 6 0xd9415183b8806701b40a4803f036e05cc40a861f2e421e543ce80370642539c1f6801f07fa00ca010d4412f32187a00dc01b043e0874038401b8c5e00fc03181b50c5618c4bba802f00de18b4324862f036e021c03782bb02de052440784fd0042189c03b851b0a4614846a58ecf1e2a104c20885990b420acc17c801a80ef275c31384fd101e16642d0859f056644347328f1305f21d2c20984110a525752010c22502de13f415d880f02e6008491d8f21244e446408d85270b4a12542cd808a80430894010808f2fd10086112817322223c5c01081d71f6e279418a80e700ed023e0b784fd0576203c0b9851d0a3e169424a859b1daa0494045cc7f0826104423d85f7047a4cec632408782920594043910724123c240459202810f08a42cf91fe80c700bc037864900c60334163837d046d018e10e821f005e01bc31681f30c6218ac40a80630bd65a0453f815901920f5c1e784d080df5e9cb43861e80c700bc31686490c6205cc31782bb029200dcc41802900c500de17280370a36167c2d4904480c718bc3168649029205bc01786310c56205411998832a560df40cf861f004e245c38a87ab087a0164082825b07365174bab8487028a1a8c03182971c5e3c6c918859f2439018e27e8a1111be26ec59d850f129e347a017c1a10c3606a4324862f00c600bc0d6806f007e029c163837d019a077431782bb0c5618b440a80d70766010c1a98cf101e20e74abd838d04b501be031821d043e06a431686490c5618bca14837d00de12d4038c2fd07d901be0d6802f03561a1c041849f09ea096c03780cd19fe196c0a48c691726043c7a18523016501be0d6904d1aba0d4ca2e40638c3606ac0d4864900c612b427a84b300fa02041fd822f07da066c0d69545049a045a031c1a90c5e00fc0cd861b0c5a07943248815004e00ac0d682c7019a07741ab806313c20e7444989af0f5208b403783ae80c70d5c22a82dd049635ec15a4059967a3efc117404f8032000a021ca6317ae20fc13a40038c7a044c001403b84ea09740be822b018a08fa019c1b9084a1c1cb43802da05201c2005d0a31f420754880400382e6000c00581b7035200b401980430c5e52d41be804f0276314c618803b309e0c92027c01f07fa0a748ec40438c6a013a019c02d0c6a013c0058003043a087c0da8033027618d40db8043186652d400f83fd06fa0a7477b852323a9010e00581730006087410f81b5006604ec31a8649035206dcbba8015296a007c1fe837d053a022484c91d70c720c542e7822f23a6011cabd40338c5e0b8401a8294805b000c10f800b036a087431782e10b2e00b4019803587da0dd2019c597052900b62cb8003043e18d40058649035206dc0da9775043a05cc00a82e1296a0df401a863907da010c1ba802d0182620c18a8033010e02e41119110805b165c6a4802d002d00ce31a801506fa00d42cb817305c20fb41ba8043011600cc05c95cb062a5e947e18d49002e3e8440280d68087165c91d802d241100d62cb8f09005a3c92019c597240648ac016c7f70bee035a010c08f03aa433476382232189005e858910703aa3ea2005d4b500060874170821f07da00540168639062a192441c81730c6a5e94a7c837d057e0c3c1a384d700b2018c21e81b9046e0d9c0ee80171a92068c0058035004217fc4ac895311d221f4098902b201e010c7eb40218ffe200c8fc80ab00e1002e6a4801508ba18d431782e11026165c01b837528520dc4b4381930e2a1c1c1a580210f76208c4e0800b0bee1fda005c63518d2002c3c48bee8043165c15780210bee27dc137401785c20fb431780170b2e0dd414a4017802a0df40b9831505c20fb4bd282bf00c608dc0ee8367068e135c185830f08ba18d43178813006a025c00b80ab07a6170c27d8190802f0df431a803509ae18bcbf08033002e200404f84f9091a05f431a8c690c5e02845fd8bdd044232d2050c0dd18e900cebf08635006a18bc019809f85ee0a52019c09f014202a47e08f8d1d2a3d540b180328153075476281ef219502867b5911503de3b4a04fc171100617fc4ac895311d24d5443e813101425c3c04f8e9c81433cb40218f26813f255c49a895326aa038c0ea970f1d1215b204bc2d100e202ac04f9429012d027e87e8f9d03aa427a04bc6691e0223fc4a9887d02623a9480480331fbd01c62e180cf1861018e826801f053a022202cc003002a0df431a94f9043e192410e802d2f4a0b841f683150c5e3cbc0d58f29035a50ec1ca801f053a476477b91d1204642640af91d502023e62016d4b5005900de17182e4805b000c10e821f05c219241178047049e1bfc31c80370b8600b43368fd2808f0c4c1868050806f08bc31a86a30c7205cc3178215161a05343fb40038c72000c01b81bd2a5606fc00a883902e618d41708813008e0cfc1178f5901f208dc11a89ff03ba00a401382c92876192c0f38d411a8602d475b868f0b5230c43038a5b0a720e6a023c003006e00541708813008e0e9440982e1002a000c01b80470c7206f4a9581bf107205cc31a862f046e0d9c0ee805900fa01ec03c80db283629fc05a8f7104620fac2cb88c72942403418083e702620a3419c888080b307741bf8173017e27fc01480270592571c009864b03ce0a946a1839b14b60a52023c1bd1eb20c1407c89ff104e) (q (ReplayFast.packedGroup 6 0x5ae00c8163015205942bc87dd0c5a03441b3801f02fa03ac13a810304fe05ac6b7864d0c9e05be141832304d905ae00c87b70d4625c44d694c9100e0a0c2fa831b063a07820b2c62d0009058e319825d05e602d20afc35b07c65f241ed40cd819a08fa0aac00d1805054600c83a92b6213d4117414d8e4607da0a5c13304d900de1318036829300641a44147803212f426d8b18828b1d2c3a38cde828739cc0dd8782828304dc1cd410b8032042a09fc2db02e504f600c85790a0204f495687150d4608e209ec4bb2fee252c42041398c7605ca09ac019053104ce00c835c826318dc0b9412f80320de2094c21b0171049e306828f0aea07d2061c1732a5606cc06141258c0205aa077c0050c4200fa055c0ef2b65018606e862501d5013e14280610155010e02780428243013c0934053809e014a08fc04f04a1047602782ba8237013c63c405f809e017a089c04f02f504460278128821f013c0a34005809e001201fc04f007d0426027816e8203013c50440f3809e0b52075c04f0329039e027944681cb013c4f640e1809e2972030c04f00c10376027848481b7013c53140d5809e2252069c04f0765034602782868193013c64540c5809e11ea060c04f192902e60278646816f013c60740b5809e31b2057c04f189d02ae02782548153013c12940a7809e2e5a050c04f1689026e0278c8280ff013c62f4015aa8a08e2001c01500ca006404d860b000605e403f409b85da13dc27783a907720c542ab40038062026c00c80030c9218b4813860b02fe001401f8ddb211601d204dc019056101fe00c800305da0b4c282837f05ae003c18a83b105d20c3c78e87a507bd0056324807f00320054316902702e617d4002803f0aea01d43dd8623077a061cc1082b112c224fc2d585ad091a048c1d180311bb610f4004407fa04e05e4b4681552eea182c01284f309ee00641d182fb066501d600c85f5000618b4002809b006201d4974828280eb01fc04d80310c5a00640018005204e0bb403282c906760cbc27b863b02e601d440b810302160af44ff801f07a65e64067407f8c7600641769027000618b400285f5013600c4974828307da05e4164832f067627640b9862100fe205c15e846b0aaa0f5203fc62d0032000c00285f5013600c497481730c42409c17682bb00fe02041e183ed04160c5c140407f82e6006400182bb204e01fc305810502fe05e405080a7038a10f40ba8252814f00641be905a814305cc0de818d1a85026e31680190006001403f82ed00ca5d4c1b9838706fe0e4c1d1860b020a001c31d8a5f02f205cc03a8783046e0384c428f2f06be5fb434583dd0f320c0a03ac2bb00860abc11d829e80cb00640c280650752182a032c019030a1924b7185f505420fec1dc807507ca00c43058429000613cc0ee8201007e0e34032800509fe4ba43108c7f0f6a0dbc0918151087a01041414065830a182c27984292bfe0a8432488150c62029c032879d0296066c30f407580320a840c280f900a20dcc01884f31c521924b7185f50852100c00181dd007e01d40dd81b301360bc411a8631004a028203ac2a101f201440ee838d2b0a100c1a9800300620ee41fd839d024606bc099809f05ba0344199823902de1c0c03a8631000a124c974862118fe0834399820a80eb05541748074813f00c4a8d809f014305cc0aa868e813f0bf41be84752a362e7204dc3b9045e06ec178823505fa519c04d82390c8e1bec23a893d040d0276291803080931924024409786a604fa037c06f2b7d0246724826c80df0734a27405789fa13fc123403184ee052402b8002804710f400c80231c1e04e415c4023887a025c00c829d033206740d0801300de416c325822f00fa01ec300864705da0fcc048802304224c0c263803080df10f404b801900260a74b9382bd05fa0c9c1fe801f14c657e404e806e81230bb41e64013853a0af40488433063e0c5400c801305820c840114039aa560cf4a8d4023849e08bc16495cc80270a74a8f8097002600e40cc819d020e0eb4034951b004502761b682cf05963b8a048c29d2a3e004c01c819d0f560d840f88019053a547c04b8013007206640ce8107075a0af40488023838a192c11985590c0216ec01186468123563ca95951b0aa214cc72d4039875a4d2469981c12a56546c069809103c5004e14e83ad007234cc18a809d064203cc009409d853a54aca8d80190725004e14e8d3308ba0eb4b93809726920d8c3cf834b0f2e56940e18019043a04f4a2c8107050e007c1fe829d00d20fb4009822f008e00140a480cf0b760484029403983ca18fc0d481ab043a041c0798209053a5c9c00f83fd057a0eb406080970032010c00281a50292033c04e8105066a13cc117831506224fdc01c92f90c4200fa04ec019029213fc0c3817301060afc117863323f602741f7845d01d5025e089829c811f452c8f081d12145022e5c9844502f9021e00182d3028501deb50864a80e35b4c00d406f968220fc13f406da5da53ca01bc679311d00ce30482b8805f0a4c00d4021aa8a08ba00dc02f003614340db9831043a087c0368649020618c4315862f102a00fc0a48021006e187c01997d52d0e08bc031d54507d900de0b986fd0e0a08cc1f68371006e11ac0ac4021803660c410e821f005e143432486310c5618bc08280210066) (ReplayFast.packedGroup 6 0xae00c803706ce0e2c011c019043a087c14d805100c64d4200fc019002700dc117401180320044011810306ce007c1fe803705fa0b6c0b98013005600e48f091dd013a1464291802d1df1004e00c8023057a0bf4081801106ce007c1fe8037087a10dc9fb95f50316004c0cc879f03e20ebc19680692f8e400c01880cf08fe0efa01cc01900460bf4008810306ce007c1fe8037067e006401582db02e60af4018802d007200ec01e8fa1008a023c5dd806d037a18cc5e392d2808b05cc0d6814f2202075c851403d83b2074c88081ad229500ee0b9852300763e740ec81d321fa06b48a3403b82e600f48a381cd03a243f401d909e807b063c0d694e5036e192497c80ee807305cc01c8e91007a3b640d6814f24e6075c75c403d82e607340e88ecd1d7200ee0ce92ed25a618cc36b403983b2074c4898ed8805b546c0d981b9021900ae00c82bd086e57d40c591d923aa066403480310a463bdca8d97c7075d008e00c801106ce007c1fe803705fa0e2c14e8237239e4764087804f0c620444312809c8023006401b838b00320d9c1fe803705fa00ac21e829d075a004c008819d004600b411782392f8e0b240429351007a06a4059402d803200dc19f4023803200ac00882fd08ba00dc19f8367020e0a540c3829d087a0eb40b98023104206a402a81250075004600c836700560a7421e83ad02e60af408380d10026547c17e845d003e0ff401b93492b4a00443cb834b0f3e0d8c034821d043e19240a98031045e0fb4005830f2cfa03bc002832b074e014a015c019006e012c00c803706ce0ff400f803905fa01e406a8427102e0b6c0b98011043a087c0db864903720cfc11783b907da028c018802d061e0d1c0389351073e1234063837b09ae0b040218005021202e42e6825f008a029402d80ef00561ebc024405b910647ca015c34d0c4a183c0548283293225dc10c401182e60d9c00f83fd006e0f9c5dd8c11037a00ac2e685ef00b60114008914b21ae3fbcb3a9148808b3e8405b8f5e805700640ac815b010e2d82008c36707fa007c7558c11177605cc01b80450396440487e91031fbe5e2c87f8011005603fcb48827d051609648724011982243fc5dd8fdf03d6056c87d85cd0a8a2c44008814680f343dc7cc80790436080c045914080f33e6487b8173018a4d2404481cb06c651648a0403980320bf40fe817301ce03148ec91d50862066401c8f9901c6037c0d781ab204625e48a096a125da4b4c0f5816723ae173403c82170b4632dc82d40df8032476477b8523013b0cfc0184039803238c417e831500720e0404e8ef681ab006401b8367071608da05bcf312cea3e7a052c01922023b3487e910301d2148c17a970e807b05cc00f83fd007a039c062850d12f2040c011812081172d340b0909880df00dc1c5405d803202ec1f24037803204e41b3805d023e00dc41f80a506360c740848b4101160414393806f18d218ac63a807301be316a037c019014a017401b883f0646321c09c81090d4626e44be92cd10a62734037976908ba063c63a8d03027d02960528037023e0c1c02e883f0f7a04e4351810918d22d0428794c912e2271cbb4845d016e0014318818f142502dea6489710c9a1d2c4058501016e215c155811c814b006401b811f060e017441f81390d460d9c315810918ea2d04045850f00e60a9c0b18c5a806f006408f805d02721a8c1b3826904fe029406a825d02fa1f4c0918283299225c44e398df08ba0b6c0b982cd0fe209840af803704d9048e00c831b063a041416480d504ba192c30283f081bf180432540d58032029402e813904d21d2c08f827f0d461f7406a823f031e117441a89cf26fe2604a6489b902dd035600c805d027209a42e680a50e96047c13f86a30af205f43db80b705060c6c18e8323020a0a5c1368be1139102de2bc85010fba1d2c405864d29921c8c4b8895d138e215c45295ef2ed20aa41a58bbc814b05f400c813900ba0d9c08f829d014a0974134827f04d6336c15b81730c6208fc2bc85010fba08dc000834f0e96202c35187b7029a229c1418981064626e413640a584d609a43a5862b02fa00143e9863711ee05ca037c01900ba20fc3de86a306ce0c8c08e8c87069e00343ed806f18d218ac63a80d90dc200c49f1803e80df1f6c327880b137225f496689a1139a15e4bb480050c62284a02ec05d023e028202ec0d5016e0d3c1b380f301521a8c1628727055608dc060805d0136090406f8bb92e862304091944f12be061c05281c280bb006406080d506ce0b1411b80b7069e03cc05487bd027202bc351831b063a0c8c08280c90faa017408d86310c5605cc05a957b022626e48a9897d11de01ba06ac0d5023627d406d40d5818200640548103014211143938139015e1ef435180d5016a01cc3bd8149007d035600c80d50152040c05084450e4e01cc01f928501360a9c0b1c62502930a6401841298252192a09cc1630b9a04e401880038032052405d850505da04d41bb863b0006087432541398c5a00140b181390f7a1dec2208445023a040c5a0813902c6040c3de883f014211143bd413982c602a40b2816b04d6057409c416b8032058c0b2816b02e225c42e686a3020609fca64828305920c6c18e832f020a18ec00c864b0066000a0b8c0a909fe2574af781870c7605cc0ae94e704d5))) (q (ReplayFast.packedGroup 6 0x640008007087a36441a980bd0176002c0098051015a0724117400b8032002c27a800e801700641698015045d002600c8001000e10f46c883f70a120e14a2880f101760ddc02883350041001e00c800b0152002416998cf000207740018269000e005cc1983e50a7e1a4411f850707720d9434686a309ea0a8c08280670c9603ac2fa85d90bc20044678825d024e024200bc019000e002c0048001017606cc0d581af00ce192c07583730025001e00480030002001c00b40038c66000a00bc01905a6633c0ee83e50a7e1a4428383b906ca1a3427a82a3020a192c0de85e114bd001e00c800b015209a43a58017047e00240be87d3000202f400680eb04d6004447b8173043618dc3258065028604bc003800e802f00641b4800880170064004800b000a2054316863107ee142400b8369035601dc061401780320b4c026401382ee18a2005c00b0012047400980db01c2010c1a88461002e04d408040178f76188c1f0401380320004004835305fa0d0c14c800f067e0dfc00384f506120d1c0bb8140802300641a989d3027604a402c86090c0e014402e80bb0e1a0ee429f8d5f0fde348a005c00d00010026000801313e6002c0028011002e1ec4004877b0061005e00480130062004439280010016030463a8c0b0ef601049b487b918fe00fc4b1825702662d0400d8c868013004c01880110e4a002c0688001002e03046348c751816274c27f8c5b0f76284403980090aea270c4e08c4b0306089a00bc11d0016005c00280110f6200c4392800b0002274c0ab88231376257400e807f308204c200ec83f0021006e15580f4802f004441f80b4802700040858013002e2f3460080d318d1005e000800b02160374018806101c2036c008883f0af22f5c605822108c205cc933863b01c9004e005800102160374018801113a601040804011800205f400889d303fe004c08582908027000400889d300160a54054823f0c6e05cc0ba89f30239004612e8019001608fc01880d1002205cc1be811901d602a413f801700261d2c31d8268802f1934327814b0505004e00c800102320474155872901d615e405484ff02fa1f4c72e88631296258c4e782fd0c7611d4af788350212025c20a826d13461ff409e40118152002c11f8001011a0474006c9f30215002e00c8031000260c431686310c5604740848173001602a412e82b70e965da44e789cb11de1bc4c5b837d04fd002e018862d021213f40009831023a203c31881730c561c9400582f908c61d2c41f89271396214cc378a11055600fc0558b40801700c4392862d021213f40009831023a203c31881730c56036c06080b50fae002c01f86c92b6602ac06481130bea02843278749055662dc37a88f3129624b42e885d50a961e2c0ed98c28017006405a800103ba189c5088573138627049bf893f12921e346ce859d013612341cb81128003000406580a680030064000803706ce002c1c5829c8017000421e97270021000600c806f00320004008803705fa0cfc018800d13ea005c077800b045d003600c803705fa0cfc018800106ce08dc006801f1c1e0ee4325800b02fe03bcbee8114801b006410e821b006e0bf419f801106ce08bc1dc8267068e0034315807100365c8432481a9148e262a006c019000204741b38237001a042401b82fd067e00c407780050c0e189432d80a914260bfc139400d803200dc17e833f0062000400883670c5a18ec11780ef000a05cc15f86330c4a02a40058267020a005c3038237023a196c0ae8c6880170064019864a80030064005817300220e8423a836705b60034161829d046e47f410d9157041e22644808467069e11a444f8935006e4844184801304ca0004318920909d203b42b6864b000a20c40bf8871057200fa009c01902e6086c28c921122ae482410780ed09d2288a006c019006e002c0b982fd005a00c416d80112ae618ec31880230056007400989c3001a300c6388c45028a193cc5b838b16710036006800b02e618ec084400d8032007400680131386002c0b982db006e1d2c9ac811d0c6e1e1c1c598b7166d00363de800d0ef5007600581730c7618c411f826913120072015c019006e002c0b982fd005a00c400884752ae618ec318896310aa2714009805704d209b41c7883b0039004e00c800b02e60b6c31883670f7a1c940158013104500b600c838080571ef400680d880470064005817305b60bf4318803706ce02a408d80f300461ef41c088550062271406c4023801605cc318811b0c7602bc4c486370169007600581730c6e0972006c00b02e60d9c008843d086a003408e401382aa0332005c019002600b4008800b002f5834b93400b803200dc005802d0056005c10f821d06ce08dc14e921123b2200417e802307da00748c5402d80220d9c016803929ce00641618237053a3ea488381cb22ad00e603b800a805b002c03b8019038e0c54161801106ce539c16c8237040a0702015c3673049002e1b3800b003e099c13d400b803200dc117801100160c541ec400b8016007c1b38017005608dc14e979c80570f542358010802f0064161400b8032071c00f802b006e0ee41fd86490256228400b81ad036e06e40058d491eb63a841f28169048622a4321807101d204b4b8b85410b9a02e200bc01900220d9c05981a9036a005c08b97510539) (q (ReplayFast.packedGroup 4 0x181c71484f70c0613cc03280cf007e03dc324806700be035c5d38801050601d424a82972445001600c807d0102047c005954507da020c325800500320004001802f0436047c0058009000e10f40e1904d2f4a0d4c4f9839d1e5250ea002c0190002000c0178005023e00c4003813b007e003402f80d7174e1b7c141400b8032001c21e800907960f1c000800b06aa017c1a98ba701d5002e00c822f0002001c21e81ed0012002c1d4810500ce003c07e81c1038a07ec04c813b141e18ac813400f83da014415281de801700641178001000e10f40f686a30c96087410f8105076a054400c80010006192c0178031007e0014655809b0a1e0a0a004c01906fa00640008007087a00246c883530006002cbe380f9039200a40138025012602540c0954507da549412d84b31af639cc3258603013d002e00c800b0162009c0008007087a00246c88353045e0ed402381ed04b6589c6bd864a80170064001951b001202fc1e5807d00f60bf40b683cc8013000408580db01d60064003883f06fa035a001c0070002000c06d810b01d6002405e8ba68013006400182d3319e001c21e800107ca14fc28383b90d1a13d40f6806b020a0804a2f9560800700640018007087a00040ee83531b220024008800b07ca55e4348803506ca03ec2f0941a8017) (ReplayFast.packedGroup 1 0xc811f0016000c003843d000200140048137068d002656b81051c1d001600c811f001600240018031000e10f4000807d0102020caa283ed000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38289 : (runProg 6 (evenMask 217) (s38289,get4 s38289 0) p38289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6605 := (m.poolC false [33, 39] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 45] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h87 h96 h104 h110 h111 h112 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38289 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3070 64),Z7087,(R u1 Z4 1)⟩,⟨(R u111 Z749 111),Z4311,Z7743,(R u111 Z749 111)⟩,⟨(R Z1444 u124 124),(R (R Z5512 u32 32) u96 96),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 Z2269 112),Z6362,(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨(R u68 Z172 68),Z3417,Z7220,(R u68 Z172 68)⟩,⟨(R u4 Z976 4),Z4730,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1692 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6681,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z389 1),Z3606,(R Z7349 u110 110),(R u1 Z389 1)⟩,⟨Z1125,Z5043,Z1125,Z1125⟩,⟨(R u53 Z1885 53),(R Z5783 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),Z6837,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3789,Z7512,(R u68 Z589 68)⟩,⟨Z1317,Z5339,Z1317,Z1317⟩,⟨(R u57 Z2102 57),Z6118,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2920 57),Z6948,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 Z3174 64),Z7116,(R u65 Z26 65)⟩,⟨Z811,(R (R Z4436 u32 32) u96 96),(R Z7799 u110 110),Z811⟩,⟨Z1472,Z5543,Z1472,Z1472⟩,⟨Z2353,Z6454,Z2353,Z2353⟩⟩,⟨⟨(R u65 Z219 65),Z3473,Z7243,(R u65 Z219 65)⟩,⟨(R u68 Z1013 68),(R (R Z4953 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1743,Z5663,Z1743,Z1743⟩,⟨Z2665,Z6734,Z2665,Z2665⟩⟩,⟨⟨Z436,Z3675,Z7399,Z436⟩,⟨(R u87 Z1175 87),Z5094,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1938,Z5858,Z1938,Z1938⟩,⟨(R u53 Z2759 53),(R (R Z6870 u104 104) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3835,Z7578,(R u78 Z635 78)⟩,⟨Z1341,(R Z5370 u124 124),Z1341,Z1341⟩,⟨Z2148,Z6186,Z2148,Z2148⟩,⟨(R u121 Z2939 121),(R Z6988 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 Z3266 64),Z7147,(R u68 (R u65 Z65 65) 68)⟩,⟨Z882,(R (R Z4463 u32 32) u96 96),(R Z7844 u110 110),Z882⟩,⟨Z1507,(R (R Z5598 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u111 Z2439 111),Z6533,(R u111 Z2439 111),(R u111 Z2439 111)⟩⟩,⟨⟨Z281,Z3530,(R Z7266 u104 104),Z281⟩,⟨(R u117 Z1067 117),(R (R Z4979 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1789,Z5696,Z1789,Z1789⟩,⟨Z2689,Z6757,Z2689,Z2689⟩⟩,⟨⟨Z500,Z3712,Z7434,Z500⟩,⟨(R u87 Z1215 87),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1977,Z5970,Z1977,Z1977⟩,⟨(R u53 Z2807 53),Z6902,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z3876,Z7665,(R (R u78 Z702 78) u110 110)⟩,⟨Z1372,(R (R Z5418 u32 32) u96 96),Z1372,Z1372⟩,⟨(R Z2183 u110 110),Z6242,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2955 57),Z7029,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3357,Z7188,(R u4 Z155 4)⟩,⟨Z916,Z4556,Z916,Z916⟩,⟨Z1566,(R (R Z5617 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2576,Z6594,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z340 4),Z3581,(R Z7303 u110 110),(R u4 Z340 4)⟩,⟨Z1104,Z5000,Z1104,Z1104⟩,⟨(R u4 Z1831 4),(R Z5729 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),Z6791,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3737,Z7459,(R u4 Z551 4)⟩,⟨(R u121 Z1279 121),Z5183,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2042,Z6046,Z2042,Z2042⟩,⟨Z2865,Z6922,Z2865,Z2865⟩⟩,⟨⟨(R Z731 u47 47),Z4104,(R Z7701 u110 110),(R Z731 u47 47)⟩,⟨Z1392,(R Z5461 u124 124),Z1392,Z1392⟩,⟨(R u111 Z2221 111),Z6306,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3013 57),Z7060,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 (R u53 Z3110 53) 57),Z7096,(R u1 Z11 1)⟩,⟨Z758,Z4324,(R (R Z7755 u104 104) u110 110),Z758⟩,⟨Z1448,(R (R Z5517 u32 32) u96 96),Z1448,Z1448⟩,⟨(R u112 Z2281 112),(R Z6385 u110 110),(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3424,Z7227,(R u1 Z176 1)⟩,⟨(R u4 Z984 4),Z4909,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1703 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z6714,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z398 1),Z3633,(R Z7366 u110 110),(R u1 Z398 1)⟩,⟨(R u87 Z1156 87),Z5053,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u117 Z1905 117),Z5803,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2747 117),(R Z6844 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z614,Z3795,(R Z7525 u104 104),Z614⟩,⟨Z1326,(R (R Z5343 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u121 Z2119 121),Z6129,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2927 57),Z6960,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3207 u110 110) u128 128),Z7123,(R u65 Z30 65)⟩,⟨Z833,(R (R Z4447 u32 32) u96 96),(R Z7806 u104 104),Z833⟩,⟨Z1476,Z5564,Z1476,Z1476⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z6478 u110 110),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩⟩,⟨⟨(R Z250 u14 14),Z3488,Z7249,(R Z250 u14 14)⟩,⟨Z1023,Z4958,Z1023,Z1023⟩,⟨Z1752,(R Z5669 u124 124),Z1752,Z1752⟩,⟨Z2669,(R Z6742 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R Z461 u14 14),Z3683,Z7409,(R Z461 u14 14)⟩,⟨(R u87 Z1179 87),(R (R Z5102 u32 32) u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1944,Z5864,Z1944,Z1944⟩,⟨(R u53 Z2763 53),Z6885,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3841,Z7588,(R u78 Z679 78)⟩,⟨Z1348,Z5376,Z1348,Z1348⟩,⟨Z2154,Z6196,Z2154,Z2154⟩,⟨(R u121 Z2943 121),(R Z6997 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3317,(R Z7161 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨Z892,(R (R Z4467 u32 32) u96 96),Z892,Z892⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5604 u32 32) u96 96),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6542,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩⟩,⟨⟨(R Z304 u23 23),Z3547,(R Z7272 u104 104),(R Z304 u23 23)⟩,⟨Z1084,(R (R Z4983 u32 32) u96 96),Z1084,Z1084⟩,⟨Z1805,Z5701,Z1805,Z1805⟩,⟨Z2696,Z6762,Z2696,Z2696⟩⟩,⟨⟨Z517,Z3719,Z7439,Z517⟩,⟨(R Z1234 u96 96),Z5137,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2001 u47 47),Z5994,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2818 53),Z6906,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z706,Z3881,(R (R Z7674 u104 104) u110 110),Z706⟩,⟨Z1376,(R (R Z5432 u32 32) u96 96),Z1376,Z1376⟩,⟨(R Z2187 u110 110),Z6254,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2979 121),Z7041,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3375,Z7192,(R u68 Z160 68)⟩,⟨(R Z940 u23 23),Z4600,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z1578 u23 23) u32 32),(R (R (R Z5622 u32 32) u96 96) u124 124),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2598,Z6610,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z347 4),Z3586,Z7330,(R u4 Z347 4)⟩,⟨Z1113,Z5006,Z1113,Z1113⟩,⟨(R u4 Z1837 4),Z5745,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2727 53),Z6804,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3746,Z7466,(R u4 Z560 4)⟩,⟨Z1291,Z5189,Z1291,Z1291⟩,⟨Z2053,Z6061,Z2053,Z2053⟩,⟨Z2878,(R Z6926 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z736,(R (R Z4140 u32 32) u96 96),(R Z7708 u110 110),Z736⟩,⟨Z1397,Z5479,Z1397,Z1397⟩,⟨Z2225,Z6314,Z2225,Z2225⟩,⟨(R u121 Z3037 121),Z7068,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 (R u117 Z3136 117) 121),Z7105,(R u1 Z16 1)⟩,⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z4386,(R Z7764 u110 110),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1453,Z5530,Z1453,Z1453⟩,⟨(R Z2316 u47 47),Z6409,(R Z2316 u47 47),(R Z2316 u47 47)⟩⟩,⟨⟨(R u65 Z202 65),Z3430,(R Z7232 u104 104),(R u65 Z202 65)⟩,⟨(R u4 Z990 4),Z4917,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1724,(R (R Z5649 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2646,Z6720,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z418 65),Z3641,(R Z7373 u110 110),(R u65 Z418 65)⟩,⟨(R u87 Z1161 87),Z5073,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u117 Z1913 117),Z5816,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2751 117),Z6856,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z620 u14 14),Z3801,(R Z7542 u110 110),(R Z620 u14 14)⟩,⟨Z1330,(R (R Z5348 u32 32) u96 96),Z1330,Z1330⟩,⟨(R u121 Z2126 121),(R Z6146 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),(R Z6976 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3218 64),Z7129,(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R (R Z4455 u32 32) u96 96),(R (R Z7819 u104 104) u110 110),(R u65 Z851 65)⟩,⟨Z1487,(R (R Z5588 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u112 (R u111 Z2431 111) 112),Z6496,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩⟩,⟨⟨(R u78 Z256 78),Z3495,(R Z7253 u110 110),(R u78 Z256 78)⟩,⟨(R u53 Z1043 53),(R (R Z4966 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1762,Z5681,Z1762,Z1762⟩,⟨Z2673,Z6749,Z2673,Z2673⟩⟩,⟨⟨(R Z466 u14 14),Z3690,(R Z7419 u110 110),(R Z466 u14 14)⟩,⟨Z1195,(R (R Z5115 u32 32) u96 96),Z1195,Z1195⟩,⟨Z1957,Z5868,Z1957,Z1957⟩,⟨(R u117 Z2783 117),Z6890,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z684 78),Z3860,(R Z7621 u104 104),(R u78 Z684 78)⟩,⟨Z1359,Z5386,Z1359,Z1359⟩,⟨Z2162,(R Z6210 u104 104),Z2162,Z2162⟩,⟨(R u57 Z2947 57),Z7009,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3325,Z7176,(R u68 (R u65 Z117 65) 68)⟩,⟨Z901,Z4496,Z901,Z901⟩,⟨(R u78 Z1534 78),(R (R Z5608 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6550,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u87 Z315 87),Z3564,(R Z7283 u110 110),(R u87 Z315 87)⟩,⟨Z1093,(R (R (R Z4988 u32 32) u96 96) u124 124),Z1093,Z1093⟩,⟨Z1815,(R Z5705 u124 124),Z1815,Z1815⟩,⟨Z2705,(R Z6773 u104 104),Z2705,Z2705⟩⟩,⟨⟨Z538,Z3725,Z7445,Z538⟩,⟨(R u57 Z1248 57),(R Z5145 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2021 111),(R Z6006 u104 104),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2835 117),Z6910,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z711,Z3885,Z7689,Z711⟩,⟨Z1381,(R (R Z5437 u32 32) u96 96),Z1381,Z1381⟩,⟨(R Z2210 u47 47),Z6274,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z2998 u124 124),Z7045,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3382,(R Z7198 u110 110),(R u68 Z164 68)⟩,⟨Z952,Z4632,Z952,Z952⟩,⟨(R u87 Z1593 87),(R (R Z5627 u32 32) u96 96),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2602,(R Z6630 u104 104),Z2602,Z2602⟩⟩,⟨⟨(R u68 Z361 68),Z3593,Z7338,(R u68 Z361 68)⟩,⟨Z1117,Z5013,Z1117,Z1117⟩,⟨(R u68 Z1854 68),(R Z5758 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z6824,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3775,(R Z7477 u104 104),(R u4 Z566 4)⟩,⟨Z1300,(R (R Z5314 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2083,(R Z6078 u104 104),Z2083,Z2083⟩,⟨(R (R Z2906 u104 104) u128 128),Z6934,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u111 Z740 111),(R (R Z4263 u32 32) u96 96),Z7716,(R u111 Z740 111)⟩,⟨Z1418,Z5502,Z1418,Z1418⟩,⟨Z2235,Z6330,Z2235,Z2235⟩,⟨(R u121 Z3041 121),Z7072,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3158,Z7111,(R u65 Z22 65)⟩,⟨(R u78 Z786 78),(R (R Z4422 u32 32) u96 96),(R Z7785 u104 104),(R u78 Z786 78)⟩,⟨Z1464,Z5536,Z1464,Z1464⟩,⟨(R Z2321 u47 47),Z6430,(R Z2321 u47 47),(R Z2321 u47 47)⟩⟩,⟨⟨(R u65 Z212 65),Z3469,Z7238,(R u65 Z212 65)⟩,⟨(R u68 Z1006 68),Z4940,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1735,Z5658,Z1735,Z1735⟩,⟨Z2658,Z6729,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z427 65),Z3647,(R (R Z7384 u104 104) u110 110),(R u65 Z427 65)⟩,⟨(R u87 Z1165 87),Z5078,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1924,Z5853,Z1924,Z1924⟩,⟨(R u53 Z2755 53),Z6861,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3808,(R Z7562 u110 110),(R u78 Z631 78)⟩,⟨Z1337,Z5362,Z1337,Z1337⟩,⟨Z2137,Z6164,Z2137,Z2137⟩,⟨(R u121 Z2935 121),Z6982,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u111 Z3256 111),Z7135,(R u4 (R u1 Z39 1) 4)⟩,⟨Z869,(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z7828 u110 110),Z869⟩,⟨Z1498,(R (R Z5594 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z6517 u110 110),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩⟩,⟨⟨(R u78 Z268 78),Z3501,Z7260,(R u78 Z268 78)⟩,⟨(R u117 Z1059 117),Z4970,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1773,Z5686,Z1773,Z1773⟩,⟨Z2680,Z6753,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z479 78),Z3696,Z7426,(R u78 Z479 78)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5119 u32 32) u96 96),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R Z1973 u104 104),Z5914,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2787 117),(R Z6895 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3868,Z7650,(R u78 Z692 78)⟩,⟨Z1366,(R Z5409 u124 124),Z1366,Z1366⟩,⟨Z2176,Z6226,Z2176,Z2176⟩,⟨(R u57 Z2951 57),Z7020,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3351,Z7180,(R u4 Z149 4)⟩,⟨Z911,Z4511,Z911,Z911⟩,⟨(R u78 Z1546 78),(R (R Z5613 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6562,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z329,Z3574,Z7297,Z329⟩,⟨Z1100,Z4992,Z1100,Z1100⟩,⟨(R u4 Z1822 4),(R Z5714 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2716 u124 124),Z6782,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z544,Z3730,Z7451,Z544⟩,⟨(R u121 Z1271 121),(R Z5162 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2033,Z6030,Z2033,Z2033⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6915,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z719,(R (R Z4072 u32 32) u96 96),(R Z7693 u110 110),Z719⟩,⟨Z1388,(R (R Z5441 u32 32) u96 96),Z1388,Z1388⟩,⟨(R u111 Z2216 111),Z6294,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3003 57),Z7051,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3390,(R Z7211 u110 110),(R u68 Z168 68)⟩,⟨(R u87 Z961 87),(R Z4682 u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u87 Z1599 87),(R (R Z5631 u32 32) u96 96),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2608,(R Z6654 u104 104),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z372 68),Z3599,Z7344,(R u68 Z372 68)⟩,⟨Z1121,(R Z5026 u124 124),Z1121,Z1121⟩,⟨(R Z1865 u104 104),Z5775,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2738 117),Z6830,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3782,Z7501,(R u68 Z581 68)⟩,⟨Z1311,Z5329,Z1311,Z1311⟩,⟨(R u57 Z2095 57),Z6102,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2910 u104 104) u128 128),Z6938,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z745,Z4294,(R Z7728 u110 110),Z745⟩,⟨Z1423,Z5508,Z1423,Z1423⟩,⟨Z2258,Z6342,Z2258,Z2258⟩,⟨Z3060,(R Z7078 u110 110),Z3060,Z3060⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3071 64),(R Z7089 u104 104),(R u1 Z6 1)⟩,⟨(R u111 Z750 111),Z4314,(R Z7744 u110 110),(R u111 Z750 111)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5513 u32 32) u96 96),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u112 Z2273 112),Z6370,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R u68 Z173 68),Z3418,(R Z7221 u104 104),(R u68 Z173 68)⟩,⟨(R u4 Z978 4),Z4731,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1694 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z6682,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z392 1),Z3613,Z7351,(R u1 Z392 1)⟩,⟨Z1126,(R Z5044 u124 124),Z1126,Z1126⟩,⟨(R u53 Z1891 53),(R Z5786 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2743 117),Z6840,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3791,Z7514,(R u68 Z590 68)⟩,⟨Z1319,(R (R Z5340 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u121 Z2112 121),Z6122,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2921 57),Z6949,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3183,Z7118,(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R Z4438 u32 32) u96 96),Z7801,(R u1 Z814 1)⟩,⟨Z1473,(R Z5548 u124 124),Z1473,Z1473⟩,⟨Z2354,Z6462,Z2354,Z2354⟩⟩,⟨⟨Z225,Z3475,(R Z7244 u110 110),Z225⟩,⟨(R u68 Z1015 68),Z4954,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1744,Z5666,Z1744,Z1744⟩,⟨Z2666,Z6736,Z2666,Z2666⟩⟩,⟨⟨Z440,Z3677,Z7400,Z440⟩,⟨(R u87 Z1176 87),(R Z5099 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1939,(R Z5860 u124 124),Z1939,Z1939⟩,⟨(R u53 Z2760 53),(R Z6872 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z637,Z3837,(R Z7582 u104 104),Z637⟩,⟨Z1344,Z5371,Z1344,Z1344⟩,⟨Z2149,Z6189,Z2149,Z2149⟩,⟨(R u121 Z2940 121),Z6990,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3269 64),(R Z7148 u110 110),Z88⟩,⟨Z885,(R (R Z4464 u32 32) u96 96),Z885,Z885⟩,⟨Z1509,(R (R Z5599 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u111 Z2441 111),Z6537,(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨Z290,Z3531,Z7267,Z290⟩,⟨(R u117 Z1069 117),(R (R Z4980 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1797,Z5698,Z1797,Z1797⟩,⟨Z2690,(R Z6758 u104 104),Z2690,Z2690⟩⟩,⟨⟨Z512,Z3713,Z7435,Z512⟩,⟨(R u87 Z1218 87),(R (R Z5125 u32 32) u96 96),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1978,Z5982,Z1978,Z1978⟩,⟨(R u53 Z2808 53),Z6903,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z3877,(R Z7667 u104 104),(R (R u78 Z703 78) u110 110)⟩,⟨Z1373,(R Z5428 u124 124),Z1373,Z1373⟩,⟨(R Z2184 u110 110),Z6246,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z2956 57),(R Z7032 u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3359,Z7189,(R u4 Z156 4)⟩,⟨Z917,Z4586,Z917,Z917⟩,⟨Z1569,(R (R Z5619 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2581,Z6602,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z341 4),Z3582,Z7305,(R u4 Z341 4)⟩,⟨Z1105,Z5001,Z1105,Z1105⟩,⟨(R u4 Z1833 4),Z5730,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z6795,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3738,Z7461,(R u4 Z554 4)⟩,⟨(R u121 Z1280 121),(R Z5184 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2046,Z6050,Z2046,Z2046⟩,⟨(R u64 Z2868 64),Z6923,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z732,(R Z4112 u124 124),Z7703,Z732⟩,⟨Z1393,Z5462,Z1393,Z1393⟩,⟨(R u111 Z2222 111),Z6309,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3014 57),(R Z7062 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 (R u53 Z3116 53) 57),Z7099,(R u1 Z12 1)⟩,⟨(R (R Z779 u14 14) u32 32),Z4336,(R Z7757 u104 104),(R (R Z779 u14 14) u32 32)⟩,⟨Z1449,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1449,Z1449⟩,⟨(R Z2292 u124 124),(R Z6386 u110 110),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3425,Z7228,(R u1 Z180 1)⟩,⟨(R u4 Z986 4),Z4910,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1706,(R (R Z5646 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2635,Z6716,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z402 1),Z3635,Z7368,(R u1 Z402 1)⟩,⟨(R u87 Z1157 87),(R Z5054 u124 124),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u117 Z1907 117),Z5805,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),Z6846,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z615,Z3797,(R Z7527 u110 110),Z615⟩,⟨Z1327,(R (R Z5344 u32 32) u96 96),Z1327,Z1327⟩,⟨(R u121 Z2121 121),Z6130,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),(R Z6965 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3208 u110 110) u128 128),(R Z7124 u110 110),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R Z4448 u32 32) u96 96),(R Z7808 u110 110),(R u65 Z840 65)⟩,⟨Z1479,(R Z5584 u124 124),Z1479,Z1479⟩,⟨(R u112 (R u111 Z2428 111) 112),Z6486,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩⟩,⟨⟨Z251,Z3489,Z7250,Z251⟩,⟨(R u53 Z1032 53),Z4961,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1755,Z5670,Z1755,Z1755⟩,⟨Z2670,Z6743,Z2670,Z2670⟩⟩,⟨⟨(R Z462 u14 14),Z3684,Z7412,(R Z462 u14 14)⟩,⟨(R u87 Z1180 87),Z5111,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1945,Z5865,Z1945,Z1945⟩,⟨(R u117 Z2780 117),Z6886,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3854,Z7595,(R u78 Z680 78)⟩,⟨Z1349,(R Z5379 u124 124),Z1349,Z1349⟩,⟨Z2157,Z6197,Z2157,Z2157⟩,⟨(R u121 Z2944 121),Z7001,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3319,(R Z7163 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z895,(R (R Z4468 u32 32) u96 96),Z895,Z895⟩,⟨Z1531,(R (R (R Z5605 u32 32) u96 96) u124 124),Z1531,Z1531⟩,⟨(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),(R Z6545 u104 104),(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128)⟩⟩,⟨⟨(R Z306 u23 23),Z3548,Z7273,(R Z306 u23 23)⟩,⟨Z1087,(R (R Z4985 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1808,(R Z5702 u124 124),Z1808,Z1808⟩,⟨Z2698,Z6767,Z2698,Z2698⟩⟩,⟨⟨Z519,Z3721,(R Z7440 u110 110),Z519⟩,⟨Z1235,Z5139,Z1235,Z1235⟩,⟨(R Z2003 u47 47),Z5997,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2820 53),Z6907,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z707,Z3882,(R Z7676 u104 104),Z707⟩,⟨Z1377,(R (R Z5433 u32 32) u96 96),Z1377,Z1377⟩,⟨(R Z2188 u110 110),Z6262,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2980 121),Z7042,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3376,Z7193,(R u68 Z161 68)⟩,⟨Z941,Z4602,Z941,Z941⟩,⟨(R u87 Z1590 87),(R (R Z5623 u32 32) u96 96),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2599,(R Z6614 u110 110),Z2599,Z2599⟩⟩,⟨⟨(R u4 Z351 4),Z3587,Z7332,(R u4 Z351 4)⟩,⟨Z1114,(R Z5009 u124 124),Z1114,Z1114⟩,⟨(R u4 Z1838 4),(R Z5750 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),Z6818,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3749,(R Z7468 u104 104),(R u4 Z561 4)⟩,⟨Z1294,(R Z5190 u124 124),Z1294,Z1294⟩,⟨(R Z2054 u48 48),Z6062,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u64 Z2879 64),Z6927,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z737,Z4156,Z7710,Z737⟩,⟨Z1398,Z5486,Z1398,Z1398⟩,⟨(R u111 Z2228 111),Z6318,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z3038 121),Z7069,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u117 Z3142 117) 121),Z7107,(R u1 Z18 1)⟩,⟨(R (R Z783 u32 32) u48 48),Z4388,(R Z7772 u110 110),(R (R Z783 u32 32) u48 48)⟩,⟨Z1455,Z5531,Z1455,Z1455⟩,⟨(R Z2318 u47 47),Z6410,(R Z2318 u47 47),(R Z2318 u47 47)⟩⟩,⟨⟨(R u65 Z206 65),Z3443,Z7233,(R u65 Z206 65)⟩,⟨(R u68 Z999 68),(R Z4918 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1726,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1726,Z1726⟩,⟨Z2647,(R Z6725 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z421 65),Z3642,(R Z7377 u104 104),(R u65 Z421 65)⟩,⟨(R u87 Z1162 87),Z5074,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u117 Z1914 117),(R Z5829 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2752 117),(R Z6857 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z621 u14 14),Z3803,Z7544,(R Z621 u14 14)⟩,⟨Z1331,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1331,Z1331⟩,⟨(R u121 Z2128 121),Z6150,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),Z6977,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 Z3220 64),(R Z7131 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z854 65),(R (R Z4456 u32 32) u96 96),(R Z7821 u104 104),(R u65 Z854 65)⟩,⟨Z1495,(R (R Z5589 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6502,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩⟩,⟨⟨(R u78 Z262 78),Z3496,Z7255,(R u78 Z262 78)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4967,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1763,Z5683,Z1763,Z1763⟩,⟨Z2677,Z6750,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z472 78),Z3691,Z7421,(R u78 Z472 78)⟩,⟨Z1198,(R (R Z5116 u32 32) u96 96),Z1198,Z1198⟩,⟨Z1969,(R Z5869 u124 124),Z1969,Z1969⟩,⟨(R u117 Z2784 117),Z6891,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z686 78),Z3861,Z7633,(R u78 Z686 78)⟩,⟨Z1363,Z5404,Z1363,Z1363⟩,⟨Z2164,(R Z6217 u110 110),Z2164,Z2164⟩,⟨(R u57 Z2948 57),(R Z7010 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3331,Z7177,(R u68 (R u65 Z118 65) 68)⟩,⟨Z903,(R Z4504 u124 124),Z903,Z903⟩,⟨(R u78 Z1536 78),(R (R Z5609 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6553 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u87 Z317 87),Z3566,(R Z7288 u110 110),(R u87 Z317 87)⟩,⟨Z1097,(R (R Z4989 u32 32) u96 96),Z1097,Z1097⟩,⟨Z1816,(R Z5706 u124 124),Z1816,Z1816⟩,⟨(R Z2713 u124 124),Z6774,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z540,Z3726,Z7446,Z540⟩,⟨(R u121 Z1265 121),Z5147,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2022,Z6010,Z2022,Z2022⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6911 u104 104),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z713,Z3886,Z7690,Z713⟩,⟨Z1384,(R (R Z5438 u32 32) u96 96),Z1384,Z1384⟩,⟨(R Z2212 u47 47),(R Z6278 u110 110),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3000 57),(R Z7047 u104 104),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3384,Z7200,(R u68 Z165 68)⟩,⟨(R u87 Z954 87),(R Z4638 u124 124),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u87 Z1594 87),(R (R Z5628 u32 32) u96 96),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2605,Z6634,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z365 68),Z3594,(R Z7339 u110 110),(R u68 Z365 68)⟩,⟨Z1118,Z5015,Z1118,Z1118⟩,⟨(R u68 Z1859 68),Z5759,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),(R Z6825 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3776,(R Z7484 u110 110),(R u68 Z574 68)⟩,⟨Z1302,Z5326,Z1302,Z1302⟩,⟨(R u57 Z2086 57),Z6082,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2907 u128 128),Z6935,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z742,(R (R Z4264 u32 32) u96 96),(R (R Z7719 u104 104) u110 110),Z742⟩,⟨(R Z1419 u32 32),Z5505,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2239,(R Z6334 u110 110),Z2239,Z2239⟩,⟨(R Z3050 u124 124),Z7073,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3170 64),(R Z7112 u104 104),(R u65 Z23 65)⟩,⟨(R u112 (R u78 Z788 78) 112),(R (R Z4428 u32 32) u96 96),Z7789,(R u112 (R u78 Z788 78) 112)⟩,⟨Z1469,(R Z5539 u124 124),Z1469,Z1469⟩,⟨(R u111 Z2334 111),Z6442,(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩,⟨⟨(R u65 Z213 65),Z3470,Z7239,(R u65 Z213 65)⟩,⟨(R u68 Z1008 68),Z4941,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1736,Z5659,Z1736,Z1736⟩,⟨Z2660,Z6731,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z428 65),Z3649,(R Z7386 u104 104),(R u65 Z428 65)⟩,⟨(R u87 Z1166 87),(R Z5085 u124 124),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z1935,(R Z5854 u124 124),Z1935,Z1935⟩,⟨(R u53 Z2756 53),Z6864,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3823,Z7567,(R u78 Z632 78)⟩,⟨Z1338,Z5365,Z1338,Z1338⟩,⟨Z2138,Z6170,Z2138,Z2138⟩,⟨(R u121 Z2936 121),Z6983,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u111 Z3257 111),Z7143,(R u68 (R u65 Z62 65) 68)⟩,⟨Z875,(R (R (R Z4460 u32 32) u96 96) u124 124),(R (R Z7833 u104 104) u110 110),Z875⟩,⟨Z1499,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1499,Z1499⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z6518 u110 110),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩⟩,⟨⟨(R u78 Z269 78),Z3505,(R Z7261 u110 110),(R u78 Z269 78)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4971,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1782,Z5693,Z1782,Z1782⟩,⟨Z2681,Z6754,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z485 78),Z3707,(R Z7428 u104 104),(R u78 Z485 78)⟩,⟨(R Z1208 u32 32),(R (R Z5121 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5954,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u117 Z2788 117),(R Z6897 u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3873,Z7658,(R u78 Z695 78)⟩,⟨Z1367,(R Z5412 u124 124),Z1367,Z1367⟩,⟨Z2177,Z6227,Z2177,Z2177⟩,⟨(R u57 Z2952 57),(R (R Z7023 u104 104) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3352,(R Z7182 u104 104),(R u4 Z152 4)⟩,⟨Z913,Z4518,Z913,Z913⟩,⟨(R Z1548 u96 96),(R (R (R Z5614 u32 32) u96 96) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6570,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z334,Z3575,Z7298,Z334⟩,⟨Z1101,Z4994,Z1101,Z1101⟩,⟨(R u4 Z1825 4),(R Z5722 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2717 u124 124),Z6785,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z545,Z3732,Z7453,Z545⟩,⟨(R u121 Z1274 121),Z5168,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2034,Z6034,Z2034,Z2034⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6917,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z722,Z4076,Z7695,Z722⟩,⟨Z1389,(R (R Z5442 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2217,Z6298,Z2217,Z2217⟩,⟨(R u57 Z3010 57),Z7053,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3412,Z7213,(R u68 Z169 68)⟩,⟨Z967,(R Z4684 u124 124),Z967,Z967⟩,⟨(R Z1602 u96 96),(R (R Z5638 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2609,(R (R Z6658 u104 104) u110 110),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z377 68),Z3601,Z7346,(R u68 Z377 68)⟩,⟨Z1122,(R Z5033 u124 124),Z1122,Z1122⟩,⟨Z1871,(R Z5776 u124 124),Z1871,Z1871⟩,⟨(R u117 Z2739 117),Z6831,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3783,Z7502,(R u68 Z583 68)⟩,⟨Z1313,Z5330,Z1313,Z1313⟩,⟨(R u57 Z2097 57),Z6106,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z2911 u104 104) u128 128),(R Z6940 u104 104),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u111 Z746 111),(R Z4302 u124 124),Z7736,(R u111 Z746 111)⟩,⟨(R Z1441 u96 96),(R (R Z5509 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2264 u48 48),Z6350,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3061,Z7080,Z3061,Z3061⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3072,(R Z7091 u110 110),(R u1 Z8 1)⟩,⟨(R u111 Z751 111),(R (R Z4318 u32 32) u96 96),Z7746,(R u111 Z751 111)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5515 u32 32) u96 96),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 Z2275 112),Z6374,(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨(R u68 Z174 68),Z3420,(R Z7223 u110 110),(R u68 Z174 68)⟩,⟨(R u4 Z980 4),Z4906,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1698 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2622,(R Z6694 u110 110),Z2622,Z2622⟩⟩,⟨⟨(R u1 Z395 1),Z3620,(R Z7356 u104 104),(R u1 Z395 1)⟩,⟨Z1127,(R Z5048 u124 124),Z1127,Z1127⟩,⟨(R u117 Z1900 117),Z5788,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2744 117),Z6841,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3793,(R Z7516 u104 104),(R u68 Z592 68)⟩,⟨Z1322,(R (R Z5341 u32 32) u96 96),Z1322,Z1322⟩,⟨(R u121 Z2115 121),Z6125,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2922 57),(R Z6953 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3205 u110 110) u128 128),Z7120,(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R (R Z4440 u32 32) u96 96),(R Z7803 u104 104),(R u1 Z817 1)⟩,⟨Z1474,(R Z5556 u124 124),Z1474,Z1474⟩,⟨Z2356,Z6466,Z2356,Z2356⟩⟩,⟨⟨Z228,Z3477,Z7246,Z228⟩,⟨(R u68 Z1016 68),Z4955,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1746,Z5667,Z1746,Z1746⟩,⟨Z2667,Z6737,Z2667,Z2667⟩⟩,⟨⟨Z450,Z3680,Z7401,Z450⟩,⟨(R u87 Z1177 87),Z5100,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1942,(R Z5861 u124 124),Z1942,Z1942⟩,⟨(R u53 Z2761 53),(R Z6874 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z639,Z3839,(R Z7584 u110 110),Z639⟩,⟨Z1346,Z5373,Z1346,Z1346⟩,⟨Z2150,Z6193,Z2150,Z2150⟩,⟨(R u121 Z2941 121),Z6992,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u64 Z3275 64),(R Z7158 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨Z887,(R (R Z4465 u32 32) u96 96),Z887,Z887⟩,⟨Z1518,(R (R Z5600 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u111 Z2447 111),Z6538,(R u111 Z2447 111),(R u111 Z2447 111)⟩⟩,⟨⟨(R Z302 u23 23),Z3534,(R Z7268 u110 110),(R Z302 u23 23)⟩,⟨Z1076,(R (R Z4981 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1799,(R Z5699 u124 124),Z1799,Z1799⟩,⟨Z2691,Z6759,Z2691,Z2691⟩⟩,⟨⟨Z514,Z3716,Z7437,Z514⟩,⟨Z1221,(R (R Z5126 u32 32) u96 96),Z1221,Z1221⟩,⟨Z1984,Z5989,Z1984,Z1984⟩,⟨(R u53 Z2809 53),Z6904,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z3878,Z7671,(R (R u78 Z704 78) u110 110)⟩,⟨Z1374,Z5430,Z1374,Z1374⟩,⟨(R Z2185 u110 110),Z6250,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2977 121),Z7037,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3372,Z7190,(R u4 Z157 4)⟩,⟨Z932,Z4592,Z932,Z932⟩,⟨Z1572,(R (R Z5620 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2582,(R Z6605 u104 104),Z2582,Z2582⟩⟩,⟨⟨(R u4 Z345 4),Z3583,Z7309,(R u4 Z345 4)⟩,⟨Z1107,Z5002,Z1107,Z1107⟩,⟨(R u4 Z1834 4),Z5741,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z6798,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3739,(R Z7462 u104 104),(R u4 Z555 4)⟩,⟨Z1282,Z5185,Z1282,Z1282⟩,⟨(R Z2051 u48 48),Z6054,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u64 Z2876 64),Z6924,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z733,(R (R Z4138 u32 32) u96 96),(R Z7706 u104 104),Z733⟩,⟨Z1394,(R Z5470 u124 124),Z1394,Z1394⟩,⟨Z2223,Z6310,Z2223,Z2223⟩,⟨(R u57 Z3015 57),(R Z7064 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 (R u53 Z3122 53) 57),(R Z7101 u104 104),(R u1 Z14 1)⟩,⟨(R (R Z780 u14 14) u48 48),(R (R Z4372 u32 32) u96 96),(R Z7759 u110 110),(R (R Z780 u14 14) u48 48)⟩,⟨Z1450,(R (R Z5519 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2295,Z6394,Z2295,Z2295⟩⟩,⟨⟨(R u1 Z181 1),Z3427,Z7229,(R u1 Z181 1)⟩,⟨(R u4 Z987 4),Z4911,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1712,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1712,Z1712⟩,⟨Z2639,Z6717,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z405 1),Z3637,(R Z7371 u104 104),(R u1 Z405 1)⟩,⟨(R u87 Z1158 87),(R Z5055 u124 124),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u117 Z1909 117),(R Z5814 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),(R Z6852 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z618,Z3799,Z7537,Z618⟩,⟨Z1328,(R (R Z5346 u32 32) u96 96),Z1328,Z1328⟩,⟨(R u121 Z2123 121),Z6138,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z6966,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3209 u110 110),Z7126,(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z4452 u32 32) u96 96),(R Z7813 u110 110),(R u65 Z843 65)⟩,⟨Z1481,Z5586,Z1481,Z1481⟩,⟨(R u112 (R u111 Z2429 111) 112),Z6493,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩⟩,⟨⟨(R Z253 u14 14),Z3491,(R Z7251 u104 104),(R Z253 u14 14)⟩,⟨(R u53 Z1033 53),(R Z4963 u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1760,Z5671,Z1760,Z1760⟩,⟨Z2671,(R Z6744 u110 110),Z2671,Z2671⟩⟩,⟨⟨Z464,Z3686,Z7415,Z464⟩,⟨(R u87 Z1181 87),(R Z5112 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1948,(R Z5866 u124 124),Z1948,Z1948⟩,⟨(R u117 Z2781 117),Z6888,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z681 78),Z3858,(R Z7599 u104 104),(R u78 Z681 78)⟩,⟨Z1355,Z5380,Z1355,Z1355⟩,⟨Z2159,Z6202,Z2159,Z2159⟩,⟨(R u121 Z2945 121),(R Z7005 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3321,(R Z7168 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z897,Z4472,Z897,Z897⟩,⟨(R u78 Z1532 78),(R (R Z5606 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6546 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z307 u23 23),Z3550,(R (R Z7279 u104 104) u110 110),(R Z307 u23 23)⟩,⟨Z1088,(R (R Z4986 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1813,Z5703,Z1813,Z1813⟩,⟨Z2699,Z6768,Z2699,Z2699⟩⟩,⟨⟨Z525,Z3722,Z7442,Z525⟩,⟨(R u57 Z1239 57),Z5142,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2014 111),Z5998,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2833 117),Z6908,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z708,Z3883,(R Z7683 u110 110),Z708⟩,⟨Z1378,(R (R Z5434 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2189,Z6266,Z2189,Z2189⟩,⟨(R u121 Z2981 121),Z7043,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3378,Z7194,(R u68 Z162 68)⟩,⟨(R Z942 u23 23),Z4606,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1591,(R (R Z5624 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2600,(R Z6615 u110 110),Z2600,Z2600⟩⟩,⟨⟨(R u4 Z352 4),Z3589,Z7334,(R u4 Z352 4)⟩,⟨Z1115,Z5010,Z1115,Z1115⟩,⟨(R u68 Z1848 68),(R Z5751 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),Z6821,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3756,Z7472,(R u4 Z563 4)⟩,⟨Z1296,(R Z5191 u124 124),Z1296,Z1296⟩,⟨(R Z2055 u48 48),Z6070,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2892,(R Z6928 u110 110),Z2892,Z2892⟩⟩,⟨⟨(R u111 Z738 111),(R Z4178 u124 124),(R Z7712 u104 104),(R u111 Z738 111)⟩,⟨Z1410,(R Z5496 u124 124),Z1410,Z1410⟩,⟨Z2230,Z6322,Z2230,Z2230⟩,⟨(R u121 Z3039 121),Z7070,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u117 Z3148 117) 121),Z7108,(R u65 Z20 65)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4412 u124 124),(R Z7778 u110 110),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1459,Z5532,Z1459,Z1459⟩,⟨(R Z2319 u47 47),Z6418,(R Z2319 u47 47),(R Z2319 u47 47)⟩⟩,⟨⟨(R u65 Z207 65),Z3446,(R Z7234 u110 110),(R u65 Z207 65)⟩,⟨(R u68 Z1002 68),Z4937,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1729,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1729,Z1729⟩,⟨Z2648,Z6726,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z422 65),Z3644,Z7378,(R u65 Z422 65)⟩,⟨(R u87 Z1163 87),(R (R Z5075 u32 32) u96 96),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u117 Z1917 117),(R Z5835 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2753,Z6858,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z626 78),Z3805,(R (R Z7553 u104 104) u110 110),(R u78 Z626 78)⟩,⟨Z1335,(R (R Z5350 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2131,(R Z6154 u110 110),Z2131,Z2131⟩,⟨(R u121 Z2933 121),(R Z6978 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3237 u47 47),Z7132,(R u4 (R u1 Z37 1) 4)⟩,⟨Z859,(R (R (R Z4457 u32 32) u96 96) u124 124),(R Z7823 u110 110),Z859⟩,⟨Z1496,(R (R Z5590 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z6510 u104 104),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩⟩,⟨⟨(R u78 Z263 78),Z3498,Z7257,(R u78 Z263 78)⟩,⟨(R u117 Z1056 117),Z4968,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1764,(R Z5684 u124 124),Z1764,Z1764⟩,⟨Z2678,Z6751,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z473 78),Z3692,Z7423,(R u78 Z473 78)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5117 u32 32) u96 96),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5871,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u117 Z2785 117),Z6892,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3862,(R Z7637 u104 104),(R u78 Z689 78)⟩,⟨Z1364,(R Z5405 u124 124),Z1364,Z1364⟩,⟨Z2166,(R Z6218 u110 110),Z2166,Z2166⟩,⟨(R u57 Z2949 57),Z7011,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3337,Z7178,(R u4 Z145 4)⟩,⟨Z905,Z4509,Z905,Z905⟩,⟨(R u78 Z1543 78),(R (R Z5611 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6554 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u87 Z323 87),Z3568,Z7295,(R u87 Z323 87)⟩,⟨Z1098,(R (R Z4990 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1817,Z5707,Z1817,Z1817⟩,⟨(R Z2714 u124 124),(R Z6775 u110 110),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z541,Z3727,(R Z7447 u104 104),Z541⟩,⟨(R u121 Z1268 121),Z5148,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2023 111),(R Z6014 u110 110),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2843 117),Z6912,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z716,Z3888,(R Z7691 u104 104),Z716⟩,⟨Z1386,(R (R Z5439 u32 32) u96 96),Z1386,Z1386⟩,⟨(R Z2214 u47 47),(R Z6280 u110 110),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3001 57),Z7048,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3385,Z7204,(R u68 Z166 68)⟩,⟨(R u87 Z956 87),Z4676,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u87 Z1596 87),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2606,(R Z6638 u110 110),Z2606,Z2606⟩⟩,⟨⟨(R u68 Z366 68),Z3595,Z7341,(R u68 Z366 68)⟩,⟨Z1119,Z5016,Z1119,Z1119⟩,⟨(R u68 Z1860 68),Z5766,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),Z6827,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3778,(R Z7495 u104 104),(R u68 Z577 68)⟩,⟨Z1305,(R (R Z5327 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u57 Z2089 57),(R Z6086 u110 110),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2908 u104 104),Z6936,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z743,Z4272,(R Z7721 u104 104),Z743⟩,⟨(R Z1420 u32 32),(R Z5506 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2242,(R Z6336 u110 110),Z2242,Z2242⟩,⟨(R u64 Z3057 64),Z7074,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3171 64),Z7113,(R u65 Z24 65)⟩,⟨(R u112 (R u78 Z797 78) 112),(R (R Z4430 u32 32) u96 96),(R Z7797 u104 104),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1470,Z5540,Z1470,Z1470⟩,⟨(R u111 Z2336 111),Z6450,(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩,⟨⟨(R u65 Z214 65),Z3471,Z7240,(R u65 Z214 65)⟩,⟨(R u68 Z1010 68),Z4942,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1738,Z5661,Z1738,Z1738⟩,⟨Z2661,Z6732,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z430 65),Z3651,(R Z7388 u110 110),(R u65 Z430 65)⟩,⟨(R u87 Z1169 87),Z5088,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1936,Z5855,Z1936,Z1936⟩,⟨(R u53 Z2757 53),(R Z6865 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3830,(R Z7572 u104 104),(R u78 Z633 78)⟩,⟨Z1339,Z5367,Z1339,Z1339⟩,⟨Z2140,Z6174,Z2140,Z2140⟩,⟨(R u121 Z2937 121),(R Z6986 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3259 u128 128),Z7145,(R u68 (R u65 Z63 65) 68)⟩,⟨Z877,(R (R Z4461 u32 32) u96 96),(R Z7835 u104 104),Z877⟩,⟨Z1500,(R (R Z5596 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u112 (R u111 Z2437 111) 112),Z6526,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩⟩,⟨⟨(R u78 Z274 78),Z3506,Z7263,(R u78 Z274 78)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4976 u124 124),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1787,Z5694,Z1787,Z1787⟩,⟨Z2683,Z6755,Z2683,Z2683⟩⟩,⟨⟨Z490,Z3708,(R Z7430 u110 110),Z490⟩,⟨(R u87 Z1211 87),(R (R Z5122 u32 32) u96 96),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z1975 u110 110),Z5962,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2789 117),Z6899,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z3874,(R Z7661 u104 104),(R (R u78 Z700 78) u110 110)⟩,⟨Z1368,(R Z5416 u124 124),Z1368,Z1368⟩,⟨Z2178,Z6234,Z2178,Z2178⟩,⟨(R u57 Z2953 57),(R Z7025 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3353,(R Z7184 u110 110),(R u4 Z153 4)⟩,⟨Z914,Z4536,Z914,Z914⟩,⟨Z1553,(R (R Z5615 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2560,(R Z6578 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u4 Z335 4),Z3577,Z7299,(R u4 Z335 4)⟩,⟨Z1102,Z4996,Z1102,Z1102⟩,⟨(R u4 Z1827 4),Z5726,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2718 u124 124),(R Z6787 u104 104),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z546,Z3733,(R Z7455 u104 104),Z546⟩,⟨(R u121 Z1276 121),(R Z5169 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2036,Z6038,Z2036,Z2036⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6920,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R Z728 u47 47),Z4088,(R Z7699 u104 104),(R Z728 u47 47)⟩,⟨Z1390,(R Z5451 u124 124),Z1390,Z1390⟩,⟨Z2219,Z6302,Z2219,Z2219⟩,⟨(R u57 Z3011 57),Z7056,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3413,Z7216,(R u68 Z170 68)⟩,⟨Z970,Z4690,Z970,Z970⟩,⟨(R u1 Z1663 1),(R (R Z5639 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R Z6666 u104 104),Z2610,Z2610⟩⟩,⟨⟨(R Z384 u104 104),Z3602,(R Z7347 u104 104),(R Z384 u104 104)⟩,⟨Z1123,Z5034,Z1123,Z1123⟩,⟨(R u53 Z1874 53),Z5779,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),(R Z6833 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3786,(R Z7506 u104 104),(R u68 Z586 68)⟩,⟨Z1315,Z5331,Z1315,Z1315⟩,⟨(R u57 Z2099 57),Z6110,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2917 57),(R Z6942 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u111 Z747 111),Z4309,(R Z7737 u110 110),(R u111 Z747 111)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5510 u32 32) u96 96),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2267 u48 48),Z6358,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u64 Z3064 64),Z7083,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3076,Z7093,(R u1 Z9 1)⟩,⟨Z752,(R (R Z4320 u32 32) u96 96),(R Z7754 u104 104),Z752⟩,⟨Z1447,(R (R Z5516 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u112 Z2279 112),(R Z6378 u104 104),(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨Z175,Z3422,Z7225,Z175⟩,⟨(R u4 Z982 4),(R (R Z4908 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1700 65),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6713,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z396 1),Z3632,(R Z7358 u110 110),(R u1 Z396 1)⟩,⟨Z1128,Z5052,Z1128,Z1128⟩,⟨(R u117 Z1903 117),(R Z5793 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z6843,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z599,Z3794,(R Z7518 u110 110),Z599⟩,⟨Z1325,(R (R Z5342 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u121 Z2117 121),Z6126,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2926 57),Z6957,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3206 u128 128),(R Z7122 u104 104),(R u65 Z29 65)⟩,⟨(R u1 Z819 1),(R (R Z4446 u32 32) u96 96),(R (R Z7804 u104 104) u110 110),(R u1 Z819 1)⟩,⟨Z1475,Z5557,Z1475,Z1475⟩,⟨Z2365,(R Z6470 u104 104),Z2365,Z2365⟩⟩,⟨⟨(R Z249 u14 14),Z3481,Z7248,(R Z249 u14 14)⟩,⟨Z1018,Z4957,Z1018,Z1018⟩,⟨Z1749,Z5668,Z1749,Z1749⟩,⟨Z2668,Z6740,Z2668,Z2668⟩⟩,⟨⟨Z456,Z3682,(R Z7405 u104 104),Z456⟩,⟨(R u87 Z1178 87),Z5101,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1943,Z5862,Z1943,Z1943⟩,⟨(R u53 Z2762 53),Z6884,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z651,Z3840,Z7586,Z651⟩,⟨Z1347,Z5374,Z1347,Z1347⟩,⟨Z2151,Z6194,Z2151,Z2151⟩,⟨(R u121 Z2942 121),(R Z6995 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u64 (R (R Z3288 u32 32) u48 48) 64),(R (R Z7159 u104 104) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z888,(R (R Z4466 u32 32) u96 96),Z888,Z888⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z5602 u32 32) u96 96),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u111 Z2453 111),Z6541,(R u111 Z2453 111),(R u111 Z2453 111)⟩⟩,⟨⟨Z303,Z3546,Z7270,Z303⟩,⟨Z1082,(R (R Z4982 u32 32) u96 96),Z1082,Z1082⟩,⟨Z1803,Z5700,Z1803,Z1803⟩,⟨Z2693,(R Z6760 u110 110),Z2693,Z2693⟩⟩,⟨⟨Z515,Z3718,(R Z7438 u104 104),Z515⟩,⟨Z1224,Z5128,Z1224,Z1224⟩,⟨(R Z1998 u47 47),Z5990,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2817 53),Z6905,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z705,Z3880,(R Z7673 u104 104),Z705⟩,⟨Z1375,(R (R Z5431 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2186,Z6253,Z2186,Z2186⟩,⟨(R u121 Z2978 121),Z7038,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3373,Z7191,(R u4 Z158 4)⟩,⟨(R Z938 u23 23),Z4598,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R Z1574 u23 23) u32 32),(R (R Z5621 u32 32) u96 96),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2585,(R Z6606 u104 104),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z346 4),Z3585,Z7320,(R u4 Z346 4)⟩,⟨Z1108,Z5004,Z1108,Z1108⟩,⟨(R u4 Z1836 4),Z5742,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),(R Z6802 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3741,(R Z7464 u110 110),(R u4 Z557 4)⟩,⟨Z1288,Z5186,Z1288,Z1288⟩,⟨(R Z2052 u48 48),Z6058,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u64 Z2877 64),Z6925,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u111 Z735 111),(R (R Z4139 u32 32) u96 96),Z7707,(R u111 Z735 111)⟩,⟨Z1396,(R Z5478 u124 124),Z1396,Z1396⟩,⟨Z2224,Z6313,Z2224,Z2224⟩,⟨(R u121 Z3036 121),Z7066,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u53 Z3123 53) 57),(R Z7103 u110 110),(R u1 Z15 1)⟩,⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z4376,Z7761,(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1452,(R (R Z5520 u32 32) u96 96),Z1452,Z1452⟩,⟨Z2302,Z6402,Z2302,Z2302⟩⟩,⟨⟨(R u1 Z186 1),Z3428,Z7230,(R u1 Z186 1)⟩,⟨(R u4 Z989 4),Z4912,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1720,(R (R Z5648 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2645,Z6719,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z415 65),Z3639,Z7372,(R u65 Z415 65)⟩,⟨(R u87 Z1160 87),Z5056,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u117 Z1911 117),(R Z5815 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2750 117),Z6854,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z619,Z3800,(R Z7540 u104 104),Z619⟩,⟨Z1329,(R (R Z5347 u32 32) u96 96),Z1329,Z1329⟩,⟨(R u121 Z2125 121),Z6142,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z6969,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3211,Z7128,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z4454 u32 32) u96 96),(R Z7818 u104 104),(R u65 Z845 65)⟩,⟨Z1485,(R (R Z5587 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u112 (R u111 Z2430 111) 112),Z6494,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩⟩,⟨⟨(R Z254 u14 14),Z3493,Z7252,(R Z254 u14 14)⟩,⟨(R u53 Z1041 53),Z4964,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1761,Z5676,Z1761,Z1761⟩,⟨Z2672,Z6746,Z2672,Z2672⟩⟩,⟨⟨(R Z465 u14 14),Z3689,(R Z7417 u104 104),(R Z465 u14 14)⟩,⟨Z1182,Z5114,Z1182,Z1182⟩,⟨Z1949,(R Z5867 u124 124),Z1949,Z1949⟩,⟨(R u117 Z2782 117),Z6889,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z683 78),Z3859,(R Z7601 u110 110),(R u78 Z683 78)⟩,⟨Z1358,Z5381,Z1358,Z1358⟩,⟨Z2161,Z6206,Z2161,Z2161⟩,⟨Z2946,Z7007,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3323,Z7173,(R u68 (R u65 Z116 65) 68)⟩,⟨Z899,Z4480,Z899,Z899⟩,⟨Z1533,(R (R Z5607 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6549,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u87 Z310 87),Z3563,(R Z7281 u104 104),(R u87 Z310 87)⟩,⟨Z1090,(R (R Z4987 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1814,Z5704,Z1814,Z1814⟩,⟨Z2704,Z6771,Z2704,Z2704⟩⟩,⟨⟨Z535,Z3724,Z7444,Z535⟩,⟨(R u57 Z1242 57),Z5143,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2018 111),Z6002,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2834 117),Z6909,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z710,Z3884,Z7688,Z710⟩,⟨Z1379,(R (R Z5435 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2198,(R Z6270 u104 104),Z2198,Z2198⟩,⟨(R u121 Z2982 121),Z7044,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3380,(R Z7196 u104 104),(R u68 Z163 68)⟩,⟨(R Z943 u23 23),Z4608,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1592,(R (R Z5626 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2601,Z6622,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z353 4),Z3591,(R Z7337 u104 104),(R u4 Z353 4)⟩,⟨Z1116,Z5012,Z1116,Z1116⟩,⟨(R u68 Z1853 68),Z5752,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),(R Z6823 u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3763,(R (R Z7475 u104 104) u110 110),(R u4 Z564 4)⟩,⟨Z1299,Z5192,Z1299,Z1299⟩,⟨(R Z2056 u48 48),Z6074,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2898,Z6930,Z2898,Z2898⟩⟩,⟨⟨Z739,(R (R Z4262 u32 32) u96 96),(R Z7714 u110 110),Z739⟩,⟨(R Z1415 u32 32),(R Z5500 u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 Z2233 111),(R Z6326 u104 104),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z3040 121),Z7071,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u117 Z3149 117) 121),Z7110,(R u65 Z21 65)⟩,⟨(R u78 Z785 78),(R (R Z4421 u32 32) u96 96),(R (R Z7783 u104 104) u110 110),(R u78 Z785 78)⟩,⟨Z1461,Z5534,Z1461,Z1461⟩,⟨Z2320,(R Z6426 u104 104),Z2320,Z2320⟩⟩,⟨⟨(R u65 Z208 65),Z3467,Z7236,(R u65 Z208 65)⟩,⟨(R u68 Z1004 68),(R (R Z4939 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1734,(R (R Z5652 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2649,(R Z6727 u110 110),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z424 65),Z3645,Z7381,(R u65 Z424 65)⟩,⟨(R u87 Z1164 87),Z5077,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1919,Z5837,Z1919,Z1919⟩,⟨(R u53 Z2754 53),(R Z6859 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z628 78),Z3806,(R Z7555 u104 104),(R u78 Z628 78)⟩,⟨Z1336,(R (R Z5351 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2136,Z6162,Z2136,Z2136⟩,⟨(R u121 Z2934 121),Z6980,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u111 Z3254 111),(R Z7133 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z864,(R (R (R Z4458 u32 32) u96 96) u124 124),Z7825,Z864⟩,⟨Z1497,(R (R Z5592 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u112 (R u111 Z2434 111) 112),Z6514,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩⟩,⟨⟨Z264,Z3500,(R Z7259 u104 104),Z264⟩,⟨(R u117 Z1058 117),Z4969,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1765,Z5685,Z1765,Z1765⟩,⟨Z2679,Z6752,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z478 78),Z3694,Z7425,(R u78 Z478 78)⟩,⟨(R (R Z1206 u23 23) u32 32),(R (R Z5118 u32 32) u96 96),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5872 u124 124),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u117 Z2786 117),Z6893,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3866,Z7641,(R u78 Z690 78)⟩,⟨Z1365,Z5407,Z1365,Z1365⟩,⟨Z2171,Z6225,Z2171,Z2171⟩,⟨(R u57 Z2950 57),(R Z7012 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3341,Z7179,(R u4 Z146 4)⟩,⟨Z908,Z4510,Z908,Z908⟩,⟨(R u78 Z1545 78),(R (R Z5612 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6561,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u87 Z327 87),Z3570,Z7296,(R u87 Z327 87)⟩,⟨Z1099,Z4991,Z1099,Z1099⟩,⟨Z1818,Z5712,Z1818,Z1818⟩,⟨Z2715,Z6781,Z2715,Z2715⟩⟩,⟨⟨Z543,Z3729,(R Z7449 u110 110),Z543⟩,⟨(R u121 Z1270 121),Z5161,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2026 u104 104),Z6022,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2844 117),(R Z6913 u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z717,Z4066,Z7692,Z717⟩,⟨Z1387,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1387,Z1387⟩,⟨(R Z2215 u47 47),Z6286,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3002 57),(R Z7049 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3386,Z7205,(R u68 Z167 68)⟩,⟨Z958,Z4680,Z958,Z958⟩,⟨(R u87 Z1597 87),(R (R Z5630 u32 32) u96 96),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2607,Z6646,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z371 68),Z3596,Z7343,(R u68 Z371 68)⟩,⟨Z1120,Z5019,Z1120,Z1120⟩,⟨(R u68 Z1864 68),Z5774,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z6829,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3780,Z7499,(R u68 Z580 68)⟩,⟨Z1310,Z5328,Z1310,Z1310⟩,⟨(R u57 Z2093 57),Z6094,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2909 u104 104) u128 128),Z6937,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u111 Z744 111),Z4276,(R Z7723 u110 110),(R u111 Z744 111)⟩,⟨Z1422,(R Z5507 u124 124),Z1422,Z1422⟩,⟨Z2245,Z6341,Z2245,Z2245⟩,⟨(R u64 Z3058 64),(R Z7076 u104 104),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3173 64),(R Z7114 u110 110),(R u65 Z25 65)⟩,⟨(R u112 (R u78 Z799 78) 112),(R (R Z4432 u32 32) u96 96),Z7798,(R u112 (R u78 Z799 78) 112)⟩,⟨Z1471,Z5542,Z1471,Z1471⟩,⟨(R Z2346 u110 110),Z6453,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨(R u65 Z218 65),Z3472,(R Z7242 u104 104),(R u65 Z218 65)⟩,⟨(R u68 Z1012 68),Z4948,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1741,Z5662,Z1741,Z1741⟩,⟨Z2662,Z6733,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z431 65),Z3671,Z7398,(R u65 Z431 65)⟩,⟨(R u87 Z1172 87),(R (R Z5089 u32 32) u96 96),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1937,Z5856,Z1937,Z1937⟩,⟨(R u53 Z2758 53),(R Z6869 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3833,Z7576,(R u78 Z634 78)⟩,⟨Z1340,Z5368,Z1340,Z1340⟩,⟨Z2147,Z6178,Z2147,Z2147⟩,⟨(R u121 Z2938 121),Z6987,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 Z3265 64),(R Z7146 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨Z879,(R (R Z4462 u32 32) u96 96),(R (R Z7838 u104 104) u110 110),Z879⟩,⟨Z1505,(R (R Z5597 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u111 Z2438 111),Z6528,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨Z277,Z3527,Z7265,Z277⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4977,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1788,(R Z5695 u124 124),Z1788,Z1788⟩,⟨Z2684,Z6756,Z2684,Z2684⟩⟩,⟨⟨Z493,Z3710,Z7432,Z493⟩,⟨(R u87 Z1212 87),(R (R Z5123 u32 32) u96 96),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5966,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2805,Z6901,Z2805,Z2805⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z3875,(R Z7663 u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1370,Z5417,Z1370,Z1370⟩,⟨Z2182,Z6238,Z2182,Z2182⟩,⟨(R u57 Z2954 57),(R Z7027 u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3355,Z7186,(R u4 Z154 4)⟩,⟨Z915,Z4548,Z915,Z915⟩,⟨Z1565,(R (R Z5616 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2573,(R Z6588 u110 110),Z2573,Z2573⟩⟩,⟨⟨(R u4 Z339 4),Z3579,(R Z7301 u104 104),(R u4 Z339 4)⟩,⟨Z1103,(R Z4999 u124 124),Z1103,Z1103⟩,⟨(R u4 Z1828 4),Z5727,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),(R Z6789 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3735,(R Z7457 u110 110),(R u4 Z548 4)⟩,⟨(R u121 Z1277 121),Z5179,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2040,Z6042,Z2040,Z2040⟩,⟨Z2859,Z6921,Z2859,Z2859⟩⟩,⟨⟨(R Z729 u47 47),Z4092,Z7700,(R Z729 u47 47)⟩,⟨Z1391,Z5453,Z1391,Z1391⟩,⟨(R u111 Z2220 111),Z6305,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3012 57),Z7057,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3415,Z7217,(R u68 Z171 68)⟩,⟨(R u4 Z973 4),Z4696,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1689 65),(R (R (R Z5640 u32 32) u96 96) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,(R Z6674 u110 110),Z2611,Z2611⟩⟩,⟨⟨Z387,Z3603,Z7348,Z387⟩,⟨Z1124,Z5042,Z1124,Z1124⟩,⟨(R u53 Z1879 53),(R Z5780 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2741 117),(R Z6835 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3787,Z7510,(R u68 Z587 68)⟩,⟨Z1316,Z5334,Z1316,Z1316⟩,⟨(R u57 Z2100 57),Z6114,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2918 57),Z6944,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z748,Z4310,(R Z7742 u104 104),Z748⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5511 u32 32) u96 96),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2268 u48 48),Z6361,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u64 Z3069 64),Z7084,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38289 ok38289)
