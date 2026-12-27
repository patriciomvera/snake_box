import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s33460 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1026919677798285340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 1022424877485293588) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282128667113555558440) (lf 1153029266679037972) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1646737) (lf 94566925828124) (lf 1646737) (lf 1646737)) (node (lf 1417261) (lf 8486340030305348829214) (lf 1417261) (lf 1417261)) (node (lf 130855844044942) (lf 124807187660848) (lf 130855844044942) (lf 130855844044942)) (node (lf 974947) (lf 846773498109362214) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 1026916381478387758) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 1008905279020384308) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 124809334472796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1108019664322756792) (lf 140751985410136) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12550660251) (lf 1035945568885194757) (lf 12550660251) (lf 12550660251)) (node (lf 102816351084699) (lf 9298167936022699835476) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232641437727) (lf 7010456380421731205134) (lf 52232641437727) (lf 52232641437727)) (lf 3293461))) (node (node (node (lf 1597573) (lf 3342681) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 1008908577555300380) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466154191170060422) (lf 1022425977131155478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 7674584207470803320854) (lf 893003) (lf 893003))) (node (node (lf 1155085) (lf 123154362794012) (lf 1155085) (lf 1155085)) (node (lf 846773498580123788) (lf 8264925065921484406828) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712329) (lf 124806918553656) (lf 1712329) (lf 1712329)) (node (lf 1108019663920054450) (lf 855787295105073200) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 810731505810817156) (lf 1135006071070359604) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 1008908577555300406) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 5682272791614206427148) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104597278908) (lf 1153035867104346182) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 2080595991) (lf 1135032459349426276) (lf 2080595991) (lf 2080595991)) (node (lf 4228341815) (lf 9371981942711529554020) (lf 4228341815) (lf 4228341815)) (node (lf 123709890961617) (lf 990895281644732430) (lf 123709890961617) (lf 123709890961617)) (lf 3326241))) (node (node (node (lf 1220741) (lf 3539303) (lf 1220741) (lf 1220741)) (node (lf 7046766631) (lf 1026938369496236060) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 1022435873004388378) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 936831192174034966) (lf 7449927727) (lf 7449927727))) (node (node (lf 96217938911371) (lf 86870478733342) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524477583) (lf 8412724198492798189612) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 15235252318) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 140749300285488) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 954865384510095418) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638441930775) (lf 1035953265466703926) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564368585) (lf 7010555458514021908492) (lf 14564368585) (lf 14564368585)) (lf 17249067233)) (node (node (lf 105014032031895) (lf 1008893184392282140) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216672815) (lf 1022425976460066828) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859747) (lf 7010438369321756573716) (lf 1859747) (lf 1859747)) (lf 3522863))) (node (node (node (lf 335889) (lf 3375485) (lf 335889) (lf 335889)) (node (lf 15637881001) (lf 8412490003615593103390) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 140752723410980) (lf 1695823) (lf 1695823)) (node (lf 16040927409) (lf 1153035864151556122) (lf 16040927409) (lf 16040927409))) (node (node (lf 663569) (lf 810742499852582956) (lf 663569) (lf 663569)) (node (lf 8781505959783715618958) (lf 9297996778346138517550) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307415701) (lf 140752723673156) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577798361) (lf 972881985733853246) (lf 16577798361) (lf 16577798361))) (node (node (lf 12416393367) (lf 1135020364721520718) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 9371954898024021098554) (lf 101716906541208) (lf 101716906541208)) (node (lf 1567320846489067548) (lf 140746884366348) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3293449)) (node (node (lf 794653) (lf 95661135872028) (lf 794653) (lf 794653)) (node (lf 4765294659) (lf 1022425976594284558) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 7305658332095684329492) (lf 1892455) (lf 1892455)) (lf 3522875)))) (node (node (node (node (lf 155655) (lf 3260753) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 102258474139676) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 1022438071625023508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257893) (lf 972858889681436692) (lf 15638257893) (lf 15638257893))) (node (node (lf 7379454317793767374980) (lf 98964972404764) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 8412643126002923978782) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 1022431476434206768) (lf 53331750412361) (lf 53331750412361)) (node (lf 679987) (lf 7231952430489609371686) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 1144009971790233646) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 8486430114392524308532) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 17181728862) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 17181409374) (lf 1040507) (lf 1040507))) (node (node (lf 1946378261) (lf 1144031962157006934) (lf 1946378261) (lf 1946378261)) (node (lf 846779546229620890) (lf 9372081013107238862932) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913288357932668928030) (lf 846767998940528654) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3227927))) (node (node (node (lf 1335435) (lf 3277151) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 1144016568389681180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 124804636852246) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 1153018271696814102) (lf 811051) (lf 811051))) (node (node (lf 9887652997286160605188) (lf 126452763508764) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 34637904994343) (lf 1008900880973873196) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206673) (lf 124807321976894) (lf 15101206673) (lf 15101206673)) (node (lf 8389566517) (lf 8117423173124600873008) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087250813060) (lf 102263507337270) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702591025317) (lf 954876376337989686) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691792317210438565912) (lf 8117243009348296425484) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 14093884496544902398014) (lf 972891875030270032) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2080563215) (lf 1135033558256893957) (lf 2080563215) (lf 2080563215)) (node (lf 4228309039) (lf 1022395190134030348) (lf 4228309039) (lf 4228309039)) (node (lf 140752589652184) (lf 855762000834707470) (lf 140752589652184) (lf 140752589652184)) (lf 3309861))) (node (node (node (lf 122887) (lf 3309929) (lf 122887) (lf 122887)) (node (lf 3825606697) (lf 1026943867054456860) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 1022408385884373028) (lf 15638012101) (lf 15638012101)) (node (lf 1958119) (lf 1044917583902130198) (lf 1958119) (lf 1958119))) (node (node (lf 7600770206283894702214) (lf 954849991481524254) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403519221903) (lf 9298185928430976794668) (lf 131403519221903) (lf 131403519221903)) (node (lf 51133264076869) (lf 17181728956) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800631) (lf 1044938479991849016) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253401) (lf 1035930177802911802) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 7822347331036307374138) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832787611) (lf 1153022669072302092) (lf 14832787611) (lf 14832787611)) (lf 2105569)) (node (node (lf 87421510402190) (lf 1144001175226662940) (lf 87421510402190) (lf 87421510402190)) (node (lf 140200551866543) (lf 124803965763596) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139018789) (lf 6493947549655459119124) (lf 57731139018789) (lf 57731139018789)) (lf 3473717))) (node (node (node (lf 79791760605869320014184452) (lf 3473789) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 8264925058224903012382) (lf 3959791659) (lf 3959791659)) (node (lf 61029271347279) (lf 124807187578918) (lf 61029271347279) (lf 61029271347279)) (node (lf 17248886993) (lf 6789149506826970382372) (lf 17248886993) (lf 17248886993))) (node (node (lf 14026940559) (lf 1026915281966759980) (lf 14026940559) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 9298086850338686091310) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8117540287063797563540) (lf 124807858077766) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248985305) (lf 140750240579646) (lf 17248985305) (lf 17248985305))) (node (node (lf 14564139161) (lf 1008922873689800788) (lf 14564139161) (lf 14564139161)) (node (lf 11585104751532957909018) (lf 9372080998813587701818) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810645) (lf 5682272792713718054926) (lf 1810645) (lf 1810645)) (lf 3244301)) (node (node (lf 1335331) (lf 963865983540641820) (lf 1335331) (lf 1335331)) (node (lf 1017928977795809475) (lf 124804099981326) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 108203214782563297027211302) (lf 1153018271562596372) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522881)))) (node (node (node (node (lf 548875) (lf 3424597) (lf 548875) (lf 548875)) (node (lf 125906229502117) (lf 123151745204252) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 1022401787874983958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908965) (lf 6125012669280108625942) (lf 1908965) (lf 1908965))) (node (node (lf 1812062219) (lf 9060139036) (lf 1812062219) (lf 1812062219)) (node (lf 95119232770189) (lf 8265105202209998159902) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513262256791027728) (lf 140752723509296) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2007251) (lf 140750106181670) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 927840488210939956) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741530148) (lf 8412724202890844700724) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135804116066455) (lf 639588119208902668) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065756268) (lf 936853182406590526) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 51129237069845) (lf 1035951068658057312) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100906021037) (lf 9371954913417183887446) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338141) (lf 7010555459613533536270) (lf 6510338141) (lf 6510338141)) (lf 3195163))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1135020364117164060) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 1022413882771505178) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 990895282181603350) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 139646903238684) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 8412553061706957799468) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1745107) (lf 124807858847814) (lf 1745107) (lf 1745107)) (node (lf 2072821) (lf 891809489551409200) (lf 2072821) (lf 2072821))) (node (node (lf 84022336846697872777953286) (lf 126452763508790) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 1144030862041055286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509781) (lf 7010456379322219577356) (lf 123709622509781) (lf 123709622509781)) (node (lf 140754603131118) (lf 140751447769168) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 6375596047) (lf 1144052852743716988) (lf 6375596047) (lf 6375596047)) (node (lf 8523341871) (lf 1022407284762116108) (lf 8523341871) (lf 8523341871)) (node (lf 1859683) (lf 972855591146553358) (lf 1859683) (lf 1859683)) (lf 3309863))) (node (node (node (lf 1171591) (lf 3359091) (lf 1171591) (lf 1171591)) (node (lf 11879653543) (lf 1035953265466703900) (lf 11879653543) (lf 11879653543)) (node (lf 14832771269) (lf 124807187562532) (lf 14832771269) (lf 14832771269)) (node (lf 17114718439) (lf 1153018271965249562) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 1026907585385365534) (lf 1187857) (lf 1187857)) (node (lf 105015105872015) (lf 8264952088618760306734) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 1044959920871243838) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089207) (lf 1153025970560024632) (lf 2089207) (lf 2089207))) (node (node (lf 5972893719) (lf 954876379626373198) (lf 5972893719) (lf 5972893719)) (node (lf 3825655861) (lf 8265096210403906191418) (lf 3825655861) (lf 3825655861)) (node (lf 14765670554) (lf 990895281510514700) (lf 14765670554) (lf 14765670554)) (lf 3416479)) (node (node (lf 855771350710796430) (lf 837764092583575580) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139650796044462) (lf 1022399588314824718) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076771388835266596) (lf 693635712783958036) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473719))) (node (node (node (lf 1384583) (lf 3383707) (lf 1384583) (lf 1384583)) (node (lf 12550774955) (lf 8264952079822667284510) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644899552838074382) (lf 1022431475763118118) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753462165712) (lf 1153018272636338212) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 936845489248256140) (lf 1035922481355735084) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11879702673) (lf 9371909855430677545006) (lf 11879702673) (lf 11879702673)) (node (lf 9003002018649834291348) (lf 1022438075651555408) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443449529) (lf 140750643232836) (lf 16443449529) (lf 16443449529))) (node (node (lf 85231410240267290920763402) (lf 1035944469373550597) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559987) (lf 9298122896727891165262) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980353237) (lf 7010438366023221690382) (lf 16980353237) (lf 16980353237)) (lf 3211535)) (node (node (lf 12013838499) (lf 1135002771930857500) (lf 12013838499) (lf 12013838499)) (node (lf 11953868501719538221060) (lf 1022401787740766228) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608413863) (lf 882808890990297108) (lf 128108608413863) (lf 128108608413863)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 139646432886812) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 103364160151574) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908905) (lf 7674539171474529533974) (lf 1908905) (lf 1908905))) (node (node (lf 10403045515) (lf 113258757996572) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511117) (lf 9371954882630858309662) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448521) (lf 1022424879901212728) (lf 14027448521) (lf 14027448521)) (node (lf 2023603) (lf 8117396151526836600880) (lf 2023603) (lf 2023603))) (node (node (lf 83418980840614172431630340) (lf 1026919677798285319) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 9371972909123995729972) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 7010429357724455305228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585663037532) (lf 140750239809598) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 6241361933) (lf 1144037459580928096) (lf 6241361933) (lf 6241361933)) (node (lf 138551150198964) (lf 9371972933313251541088) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510321753) (lf 828740403070435342) (lf 6510321753) (lf 6510321753)) (lf 3178785))) (node (node (node (lf 172037) (lf 3457381) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 1026937269984591900) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 1022421579353014298) (lf 7047094345) (lf 7047094345)) (node (lf 8389500973) (lf 855766398881218582) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370723245044590043142) (lf 783713205506916382) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524510375) (lf 8412670155297269645356) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134467) (lf 124809066807384) (lf 14430134467) (lf 14430134467)) (node (lf 16980549861) (lf 1153035865627951152) (lf 16980549861) (lf 16980549861))) (node (node (lf 118207768879251) (lf 139646903238710) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 1026943867054456886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384969) (lf 6494001588452941152268) (lf 14564384969) (lf 14564384969)) (lf 140204243271870)) (node (node (lf 52231030431771) (lf 810734797835190300) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216705591) (lf 103363489062924) (lf 69823216705591) (lf 69823216705591)) (node (lf 811043) (lf 140747018584078) (lf 811043) (lf 811043)) (lf 3522861))) (node (node (node (lf 139271) (lf 3252619) (lf 139271) (lf 139271)) (node (lf 12416524453) (lf 1144040757645852700) (lf 12416524453) (lf 12416524453)) (node (lf 14765654212) (lf 1022431475628900388) (lf 14765654212) (lf 14765654212)) (node (lf 17114718383) (lf 990895282450038810) (lf 17114718383) (lf 17114718383))) (node (node (lf 139277) (lf 1134993976442454046) (lf 139277) (lf 139277)) (node (lf 7010555477762724118670) (lf 1135002771930923054) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311307530389) (lf 1022435875822960708) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783959) (lf 1153049060304551992) (lf 17114783959) (lf 17114783959))) (node (node (lf 466969) (lf 1008919575154917454) (lf 466969) (lf 466969)) (node (lf 3825639465) (lf 8486466146488078221370) (lf 3825639465) (lf 3825639465)) (node (lf 53332555767837) (lf 855760901323079692) (lf 53332555767837) (lf 53332555767837)) (lf 3178761)) (node (node (lf 794655) (lf 1026915279751708700) (lf 794655) (lf 794655)) (node (lf 516153) (lf 1022418280012775438) (lf 516153) (lf 516153)) (node (lf 1099005867797004452) (lf 8117306064141126238228) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3359035))) (node (node (node (lf 1384581) (lf 3506559) (lf 1384581) (lf 1384581)) (node (lf 11745452171) (lf 1008893184392478750) (lf 11745452171) (lf 11745452171)) (node (lf 131405532684431) (lf 1044959919260631078) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753059315888) (lf 140750106165284) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 5570207763) (lf 95666437537838) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 9371954891426951331886) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1022438076188426328) (lf 48934106488855) (lf 48934106488855)) (node (lf 15638143161) (lf 114361826525264) (lf 15638143161) (lf 15638143161))) (node (node (lf 102815008776339) (lf 1144030862645379156) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399648923) (lf 9371954909019137376334) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701903) (lf 675618015739559950) (lf 69825498701903) (lf 69825498701903)) (lf 3178773)) (node (node (lf 8338730055520019054755) (lf 927840484519739420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295802051) (lf 1022418280415428628) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266394278) (lf 103364025892884) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1035926877187244060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1022425976996937748) (lf 1630279) (lf 1630279)) (node (lf 1621353597059530792) (lf 7969930269934786052116) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1384601) (lf 94567060045852) (lf 1384601) (lf 1384601)) (node (lf 26941055082509) (lf 9371783745845017919518) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071971074416623758) (lf 1022421580829409328) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 974931) (lf 8560081975002093977638) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 1035923578652311557) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 1144013269854765108) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038389123694614) (lf 1044959922884509788) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153056760108089528) (lf 120958896291932) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 12550627475) (lf 1035945570965700694) (lf 12550627475) (lf 12550627475)) (node (lf 855787295844221098) (lf 9371954912317672259668) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825364418591) (lf 8117261024846317568014) (lf 69825364418591) (lf 69825364418591)) (lf 3326229))) (node (node (node (lf 1138823) (lf 3342685) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 1026922976333217820) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489772093574) (lf 1022431474689376278) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 846767999477399574) (lf 892971) (lf 892971))) (node (node (lf 80999653353768227677749252) (lf 125353251864604) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846771849111306380) (lf 8412499018511429255212) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843409) (lf 1044959920468590648) (lf 1843409) (lf 1843409)) (node (lf 2007157) (lf 936852088397889584) (lf 2007157) (lf 2007157))) (node (node (lf 954846693886673028) (lf 1144013270325116980) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916265447589) (lf 1035930175722176566) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287332377) (lf 846759202713157644) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089087) (lf 1153042464174211142) (lf 2089087) (lf 2089087))) (node (node (lf 2080595983) (lf 1144039658604183652) (lf 2080595983) (lf 2080595983)) (node (lf 4228341807) (lf 9372081021903331885156) (lf 4228341807) (lf 4228341807)) (node (lf 141302345474265) (lf 103363623239694) (lf 141302345474265) (lf 141302345474265)) (lf 3178789))) (node (node (node (lf 1351813) (lf 3178857) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 1035945568885194780) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 1022438072027676698) (lf 15638012103) (lf 15638012103)) (node (lf 8523735119) (lf 972859989193064470) (lf 8523735119) (lf 8523735119))) (node (node (lf 113810124955787) (lf 837756401169678366) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403519221927) (lf 9298167914032467279916) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933972369477) (lf 127555966140515) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443416757) (lf 1153049059767681072) (lf 16443416757) (lf 16443416757))) (node (node (lf 963853893275631750) (lf 1008908580038639674) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772698647) (lf 1144039658134208566) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368537) (lf 7674638245168773726220) (lf 14564368537) (lf 14564368537)) (lf 17249067233)) (node (node (lf 105014032031887) (lf 1026907583170199580) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216672799) (lf 1022431474018287628) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 7969669061156398088212) (lf 1876069) (lf 1876069)) (lf 3309873))) (node (node (node (lf 598033) (lf 3391869) (lf 598033) (lf 598033)) (node (lf 8560118009301034123428) (lf 9371720695450234617886) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232238784587) (lf 1022413883576811558) (lf 52232238784587) (lf 52232238784587)) (node (lf 17248936145) (lf 990876586725834778) (lf 17248936145) (lf 17248936145))) (node (node (lf 5436219409) (lf 94566925910060) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 9371783754641110941742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771093) (lf 1022431477910601798) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577798329) (lf 990896384243367998) (lf 16577798329) (lf 16577798329))) (node (node (lf 14563877015) (lf 1144027564110495822) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 9371972912422530613306) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 5534689832924518449166) (lf 15101305045) (lf 15101305045)) (lf 3326217)) (node (node (lf 794649) (lf 837765192095219740) (lf 794649) (lf 794649)) (node (lf 13356277955) (lf 1022431474152505358) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 1153012774004375572) (lf 57731273252903) (lf 57731273252903)) (lf 3350935)))) (node (node (node (node (lf 548871) (lf 3293521) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 113254932594716) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 124804502634516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908967) (lf 990873288190951444) (lf 1908967) (lf 1908967))) (node (node (lf 1138699) (lf 98959536390151) (lf 1138699) (lf 1138699)) (node (lf 103915728511147) (lf 8486430102297896402974) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644407632502259728) (lf 1022438073504071728) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 111830139851395718072385586) (lf 8560118003799113007142) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 1144009971924451374) (lf 12013756563) (lf 12013756563)) (node (lf 837768498751226002) (lf 8265096207105371308084) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441649815) (lf 140753059471464) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 140753059151976) (lf 1007675) (lf 1007675))) (node (node (lf 1946378253) (lf 1026943869269082208) (lf 1946378253) (lf 1946378253)) (node (lf 855786745484361882) (lf 8412724221582542372950) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105785658228184424395685918) (lf 7305658328797149446158) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277079))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 963883575726948380) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416071) (lf 1044959918186889238) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 846777895082197014) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11610988683) (lf 126452897726492) (lf 11610988683) (lf 11610988683)) (node (lf 26941189316623) (lf 1026915279751790636) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 107764756799556) (lf 1728595) (lf 1728595)) (node (lf 7852564565) (lf 855780692532379696) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 113258623778870) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 1008919572671742006) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691760790363645214744) (lf 675616916227932172) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093884496544365527102) (lf 1153040265822011472) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 4228112407) (lf 1135033558861054054) (lf 4228112407) (lf 4228112407)) (node (lf 4228309023) (lf 1022398488668962828) (lf 4228309023) (lf 4228309023)) (node (lf 140752589652176) (lf 1153029266276384782) (lf 140752589652176) (lf 140752589652176)) (lf 3162407))) (node (node (node (lf 188423) (lf 3359083) (lf 188423) (lf 188423)) (node (lf 7046832169) (lf 1035951066443415580) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 1022413883442593828) (lf 14564335817) (lf 14564335817)) (node (lf 2089199) (lf 140747555454998) (lf 2089199) (lf 2089199))) (node (node (lf 7600842263877932630150) (lf 963857190736281630) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105904807) (lf 9371972904725949218860) (lf 105015105904807) (lf 105015105904807)) (node (lf 51133264076821) (lf 17181409403) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986798679) (lf 140750106329144) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910037) (lf 1135009369605242938) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 8265069188806141919290) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1802450) (lf 855787292689154060) (lf 1802450) (lf 1802450)) (lf 3162371)) (node (node (lf 104464276209814) (lf 783720896249823260) (lf 104464276209814) (lf 104464276209814)) (node (lf 140200551866527) (lf 1044959917515800588) (lf 140200551866527) (lf 140200551866527)) (node (lf 64328208785445) (lf 846761402273316884) (lf 64328208785445) (lf 64328208785445)) (lf 3506485))) (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 3959808043) (lf 8412499010814847860766) (lf 3959808043) (lf 3959808043)) (node (lf 52232238784527) (lf 1022421580158320678) (lf 52232238784527) (lf 52232238784527)) (node (lf 17248886961) (lf 7010510435711887654948) (lf 17248886961) (lf 17248886961))) (node (node (lf 11879456909) (lf 1026915282100977708) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526761) (lf 8265096203806836424750) (lf 97318524526761) (lf 97318524526761)) (node (lf 9003002018649834406036) (lf 1044959921408114758) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248985273) (lf 936856487249707076) (lf 17248985273) (lf 17248985273))) (node (node (lf 972878684850667668) (lf 1008922873824018516) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11585104751532957843482) (lf 8265096221399022469198) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353237) (lf 6493929531958414721038) (lf 16980353237) (lf 16980353237)) (lf 3260685)) (node (node (lf 2617548835) (lf 1008901980485435420) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1044959917650018318) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 846777894947979284) (lf 131407277777095) (lf 131407277777095)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3490133) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 125351036895260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118210990497987) (lf 1022407285433204758) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638241481) (lf 6493947550754970746902) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722763) (lf 102263507337244) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 8412724190796216795166) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206735) (lf 103366441852984) (lf 15101206735) (lf 15101206735)) (node (lf 2007219) (lf 7231979452087373643814) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 954862085975212084) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716797751741530132) (lf 8486511179185817124916) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1108004270019068102) (lf 6051198665889813790732) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1711436586065756252) (lf 1153035866567475262) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 51129237069837) (lf 1135030260326170720) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971885) (lf 9371981935014948159574) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690018385) (lf 7674638246268285353998) (lf 53332690018385) (lf 53332690018385)) (lf 3244315))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 1144027563506122780) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 1022418280818081818) (lf 5973286981) (lf 5973286981)) (node (lf 15973761194) (lf 103364160110614) (lf 15973761194) (lf 15973761194))) (node (node (lf 43433863667727) (lf 139647037456412) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122169870) (lf 9371783753541599313964) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916739) (lf 114361826566224) (lf 14295916739) (lf 14295916739)) (node (lf 2007269) (lf 1153030368069730352) (lf 2007269) (lf 2007269))) (node (node (lf 84023517438318590189256710) (lf 126452897726518) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 1008923970718318646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384981) (lf 7674539165976971395084) (lf 14564384981) (lf 14564384981)) (node (lf 1153061708850118846) (lf 990910671586295896) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 6375858207) (lf 1144052852877934716) (lf 6375858207) (lf 6375858207)) (node (lf 8523341855) (lf 1022408384273760268) (lf 8523341855) (lf 8523341855)) (node (lf 827491) (lf 1153040261392826382) (lf 827491) (lf 827491)) (lf 3326247))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (node (lf 12416524455) (lf 1135032458745249820) (lf 12416524455) (lf 12416524455)) (node (lf 14027366541) (lf 1022421580024102948) (lf 14027366541) (lf 14027366541)) (node (lf 16040911055) (lf 1153022670011826202) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973581) (lf 1026907585519583262) (lf 1140973581) (lf 1140973581)) (node (lf 131404458746023) (lf 9371756733043346669614) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400632900) (lf 140752723623998) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023655) (lf 1153029269094957112) (lf 2023655) (lf 2023655))) (node (node (lf 204821) (lf 963883575726948357) (lf 204821) (lf 204821)) (node (lf 31339772813353) (lf 8486457139288823463994) (lf 31339772813353) (lf 31339772813353)) (node (lf 1720474) (lf 103363489021964) (lf 1720474) (lf 1720474)) (lf 3514795)) (node (node (lf 253981) (lf 954857684640038940) (lf 253981) (lf 253981)) (node (lf 139650796044446) (lf 1022401787338113038) (lf 139650796044446) (lf 139650796044446)) (node (lf 134705812644005) (lf 6789140490831622602772) (lf 134705812644005) (lf 134705812644005)) (lf 3522871))) (node (node (node (lf 1646727) (lf 3408255) (lf 1646727) (lf 1646727)) (node (lf 11611234443) (lf 8412526032412612132894) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967751) (lf 1022435873809694758) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753462165680) (lf 7231952429390097743908) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 1204243) (lf 1135001673023848492) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 8412724199592309817390) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 124808529166416) (lf 1761367) (lf 1761367)) (node (lf 17248887001) (lf 990900782289879110) (lf 17248887001) (lf 17248887001))) (node (node (lf 10404098780955983101962) (lf 1035944471454072916) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105016045559979) (lf 9371909873022863589454) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690001999) (lf 7305586271203111387150) (lf 53332690001999) (lf 53332690001999)) (lf 3244303)) (node (node (lf 11476983971) (lf 1144009971319816220) (lf 11476983971) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 1022407285298987028) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 936852086518841364) (lf 131407143297191) (lf 131407143297191)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855876) (lf 927843783054671900) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023109831) (lf 124807187447830) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 8117261029244364079126) (lf 909421) (lf 909421))) (node (node (lf 11476787339) (lf 117656670355484) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 8486529181489698734110) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206735) (lf 1022425979412856888) (lf 15101206735) (lf 15101206735)) (node (lf 1859795) (lf 828759094768107568) (lf 1859795) (lf 1859795))) (node (node (lf 83418980840616371656237060) (lf 1026919680147488820) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973740181) (lf 9371981916323250487348) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270018969750) (lf 7674512144379207122956) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224522429) (lf 1153049060707205182) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129237020685) (lf 1144037459715145824) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551150198956) (lf 9298194964217533874272) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510321745) (lf 1153022669206519822) (lf 6510321745) (lf 6510321745)) (lf 3211553))) (node (node (node (lf 303109) (lf 3408231) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 1035944469373550620) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 1022424877887946778) (lf 7047159881) (lf 7047159881)) (node (lf 1957999) (lf 7674737329858134196246) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365067) (lf 783713205641134110) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015240155307) (lf 9371900847131911159852) (lf 105015240155307) (lf 105015240155307)) (node (lf 14430134419) (lf 120958896332892) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 972874282844225584) (lf 16980549845) (lf 16980549845))) (node (node (lf 118208171548823) (lf 139646432886791) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772796967) (lf 1035951066443415606) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384921) (lf 846767998806310924) (lf 14564384921) (lf 14564384921)) (lf 17249067261)) (node (node (lf 52228882882575) (lf 86865042718748) (lf 52228882882575) (lf 52228882882575)) (node (lf 34638576082975) (lf 124807187365900) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876195) (lf 1153049057485979662) (lf 1876195) (lf 1876195)) (lf 3359023))) (node (node (node (lf 204807) (lf 3449251) (lf 204807) (lf 204807)) (node (lf 15637749925) (lf 1144052852273938460) (lf 15637749925) (lf 15637749925)) (node (lf 13960249484) (lf 1022435873675477028) (lf 13960249484) (lf 13960249484)) (node (lf 16040714415) (lf 103364428546074) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473613) (lf 1134993976576671774) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 1144009971319881774) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330785941) (lf 1022438074846249028) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 882809993186279486) (lf 16577781975) (lf 16577781975))) (node (node (lf 729113) (lf 1008919575289135182) (lf 729113) (lf 729113)) (node (lf 11511025036863824265240) (lf 8412724206189379584058) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725987057693) (lf 1153025967607234572) (lf 68725987057693) (lf 68725987057693)) (lf 3211529)) (node (node (lf 237593) (lf 1135001672419213340) (lf 237593) (lf 237593)) (node (lf 516145) (lf 103363623280654) (lf 516145) (lf 516145)) (node (lf 1044961022799544484) (lf 1153011674492731412) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3391803))) (node (node (node (lf 1646725) (lf 3539327) (lf 1646725) (lf 1646725)) (node (lf 12550758563) (lf 1026907583170396190) (lf 12550758563) (lf 12550758563)) (node (lf 130855844044998) (lf 140752723427366) (lf 130855844044998) (lf 130855844044998)) (node (lf 974965) (lf 1153025969217847332) (lf 974965) (lf 974965))) (node (node (lf 1812127763) (lf 837765197128482862) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 8486529190285791756334) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 124809066037336) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153056760913527000) (lf 140751448539216) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10671579283) (lf 1008923973201428566) (lf 10671579283) (lf 10671579283)) (node (lf 103916399583387) (lf 8265105231896812109908) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332689936415) (lf 8559964868217642598414) (lf 53332689936415) (lf 53332689936415)) (lf 3195157)) (node (node (lf 1351717) (lf 954862082686615580) (lf 1351717) (lf 1351717)) (node (lf 15369543875) (lf 103364025933844) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 1044938477575929876) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211591))))) (node (node (node (node (node (lf 548869) (lf 3457359) (lf 548869) (lf 548869)) (node (lf 88255274414894044227608580) (lf 1135006070465789980) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 56630687899719) (lf 1022431474555158548) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621353596925313064) (lf 936830092662407188) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1646745) (lf 95666437472284) (lf 1646745) (lf 1646745)) (node (lf 11068532859376786292772) (lf 7896134291938117009438) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130855776862350) (lf 1022424879364341808) (lf 130855776862350) (lf 130855776862350)) (node (lf 974899) (lf 1153018272770555942) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 1035923580733145134) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 8264979113515059462196) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 140752723869788) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153055660596461752) (lf 140752253845596) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12550627467) (lf 1135024762768031830) (lf 12550627467) (lf 12550627467)) (node (lf 855787295844221082) (lf 9371972926716181774420) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364353055) (lf 693632414249074702) (lf 69825364353055) (lf 69825364353055)) (lf 3162391))) (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1035930175722176540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 1022435872735952918) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909411) (lf 747680007824130070) (lf 909411) (lf 909411))) (node (node (lf 9887580933094851559428) (lf 125353386082332) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846773498580074636) (lf 9371729710346070769708) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15101206673) (lf 140752723574840) (lf 15101206673) (lf 15101206673)) (node (lf 8389566565) (lf 103365904941104) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230218758660702340) (lf 1144013269854748679) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 1135009369000722486) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691792317210438565960) (lf 7010438364923710062604) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 14093884496544902529118) (lf 140750776680518) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4228112411) (lf 1144039658134208519) (lf 4228112411) (lf 4228112411)) (node (lf 4228341791) (lf 9372081023002843512934) (lf 4228341791) (lf 4228341791)) (node (lf 141302345474257) (lf 140750105985038) (lf 141302345474257) (lf 141302345474257)) (lf 3195173))) (node (node (node (lf 1613957) (lf 3211625) (lf 1613957) (lf 1613957)) (node (lf 3825541157) (lf 1135024762163740700) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 1044959918455324698) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 990874387702579222) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198828687) (lf 927828393717252126) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015240155279) (lf 9371954890327439704108) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132995624981) (lf 127558584074344) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523800679) (lf 855787295641944120) (lf 8523800679) (lf 8523800679))) (node (node (lf 963857191877664902) (lf 1008908580172857402) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638307680279) (lf 1144040757645852726) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272217) (lf 1153018271025725452) (lf 15101272217) (lf 15101272217)) (lf 2105597)) (node (node (lf 105014031999119) (lf 1035914782559158300) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216607263) (lf 1022435872064864268) (lf 69823216607263) (lf 69823216607263)) (node (lf 64328477483077) (lf 8117243013746342936596) (lf 64328477483077) (lf 64328477483077)) (lf 3375413))) (node (node (node (lf 598041) (lf 3416479) (lf 598041) (lf 598041)) (node (lf 1400875) (lf 6641611579735509680158) (lf 1400875) (lf 1400875)) (node (lf 52232238784583) (lf 1022418281623388198) (lf 52232238784583) (lf 52232238784583)) (node (lf 17248936113) (lf 1044919782925385754) (lf 17248936113) (lf 17248936113))) (node (node (lf 9731956877) (lf 837764097616855084) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 8265069182209072152622) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 1022435875957178438) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577667257) (lf 104466221875262) (lf 16577667257) (lf 16577667257))) (node (node (lf 12416393365) (lf 963886877416013908) (lf 12416393365) (lf 12416393365)) (node (lf 34638576050203) (lf 9298194943326812946490) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843421) (lf 666610816484802574) (lf 1843421) (lf 1843421)) (lf 3178765)) (node (node (lf 794641) (lf 927837185984806940) (lf 794641) (lf 794641)) (node (lf 14161584323) (lf 1022435872199081998) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 846773496901402644) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375425)))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 125906229436579) (lf 116553870131228) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 1044959918052671508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257833) (lf 1153042460818767892) (lf 15638257833) (lf 15638257833))) (node (node (lf 1006739467) (lf 98965106622492) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292621) (lf 8265096195010743402526) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513254010252492816) (lf 1044959919931719728) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023669) (lf 1153022670817132582) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 98964972421172) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 8412670159695316156468) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 6493893502061884063756) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 1153029269497610302) (lf 2072701) (lf 2072701))) (node (node (lf 6241361947) (lf 1026943869403299936) (lf 6241361947) (lf 6241361947)) (node (lf 103916399665325) (lf 8486511197877514797142) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843297) (lf 1153012773601722382) (lf 1843297) (lf 1843297)) (lf 3326231))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 1008919572671741980) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 1022407285701640218) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 828744801116946454) (lf 1958115) (lf 1958115))) (node (node (lf 11611021453) (lf 138547391594524) (lf 11611021453) (lf 11611021453)) (node (lf 34637904994319) (lf 1144008871808253996) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839167571) (lf 124807724630084) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 1153025970023153712) (lf 7852564533) (lf 7852564533))) (node (node (lf 30238650327059) (lf 116557158711350) (lf 30238650327059) (lf 30238650327059)) (node (lf 103915996881045) (lf 1135020364117164086) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210438467608) (lf 6493947545257412608012) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 115457101795695841518534718) (lf 990906273539784784) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6375596055) (lf 1144040758115811430) (lf 6375596055) (lf 6375596055)) (node (lf 8523341879) (lf 1022399588180606988) (lf 8523341879) (lf 8523341879)) (node (lf 140752589619408) (lf 1153030365788028942) (lf 140752589619408) (lf 140752589619408)) (lf 3211559))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 7046897705) (lf 1135030259721961500) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 1022418281489170468) (lf 15638077641) (lf 15638077641)) (node (lf 1958095) (lf 7305658335394219212826) (lf 1958095) (lf 1958095))) (node (node (lf 7600842271574581174406) (lf 1008893186875850782) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 96218744414351) (lf 9371981911925203976236) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 1022424880303865918) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 8117423177522647384120) (lf 7986798647) (lf 7986798647))) (node (node (lf 204823) (lf 1144016568860000314) (lf 204823) (lf 204823)) (node (lf 93696104730989123407855638) (lf 8486430117691059191866) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14765670554) (lf 936852085981970444) (lf 14765670554) (lf 14765670554)) (lf 3195139)) (node (node (lf 104464276209806) (lf 810742494416699420) (lf 104464276209806) (lf 104464276209806)) (node (lf 140200551768223) (lf 140752723214348) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076773038304280644) (lf 7010456383720266088468) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522869))) (node (node (node (lf 1187975) (lf 3539325) (lf 1187975) (lf 1187975)) (node (lf 11745468587) (lf 9297942726354516951070) (lf 11745468587) (lf 11745468587)) (node (lf 52232104501263) (lf 1022424878693253158) (lf 52232104501263) (lf 52232104501263)) (node (lf 15638077617) (lf 8560036937906308562980) (lf 15638077617) (lf 15638077617))) (node (node (lf 14026940557) (lf 1035922479140667397) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 9371900848231422787630) (lf 11879702701) (lf 11879702701)) (node (lf 9002984002601856041108) (lf 140752723689542) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443580633) (lf 972885284268736580) (lf 16443580633) (lf 16443580633))) (node (node (lf 1269787) (lf 1026937272199315540) (lf 1269787) (lf 1269787)) (node (lf 11585104749883086422042) (lf 9298113889528636407886) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2072797) (lf 6789077437138304417806) (lf 2072797) (lf 2072797)) (lf 3326221)) (node (node (lf 11208532131) (lf 1026916379263352860) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021443) (lf 140752723230734) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777063) (lf 1153022669609173012) (lf 131407277777063) (lf 131407277777063)) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3424599) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 126450682740764) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393151171) (lf 1022408384944848918) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638241449) (lf 846761402407534614) (lf 15638241449) (lf 15638241449))) (node (node (lf 10403029131) (lf 102263641554972) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511141) (lf 8486511167091189219358) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712335) (lf 124807187726392) (lf 1712335) (lf 1712335)) (node (lf 2023651) (lf 1153025969352065062) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 954862082686615559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716796102272647188) (lf 9298167918430513791028) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 972895731106496662) (lf 6493920523659648335884) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1711436586065690716) (lf 972881979425620030) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1946329101) (lf 1135030260460388448) (lf 1946329101) (lf 1946329101)) (node (lf 103916332548268) (lf 8486529217773582450784) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510338137) (lf 792711606051405838) (lf 6510338137) (lf 6510338137)) (lf 3277083))) (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (node (lf 1035923583082487942) (lf 963886874261880860) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 103364428587034) (lf 7047028805) (lf 7047028805)) (node (lf 8389501029) (lf 140750106050582) (lf 8389501029) (lf 8389501029))) (node (node (lf 81604190059559036492267526) (lf 774706006252159006) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122137102) (lf 8412643133699505373228) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916691) (lf 124808529936464) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 7969930285327948841008) (lf 2007253) (lf 2007253))) (node (node (lf 84023517546404981246148614) (lf 138547391594550) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 1035945568885194806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 693631314737446924) (lf 123709622509769) (lf 123709622509769)) (node (lf 140754603131070) (lf 140751984640088) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 17044242358287) (lf 774706000279355420) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576148527) (lf 1022413881831981068) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 990869989656068110) (lf 843875) (lf 843875)) (lf 3375405))) (node (node (node (lf 1368199) (lf 3424627) (lf 1368199) (lf 1368199)) (node (lf 15637749927) (lf 1144039658134208540) (lf 15637749927) (lf 15637749927)) (node (lf 14832771213) (lf 1022424878559035428) (lf 14832771213) (lf 14832771213)) (node (lf 16040911023) (lf 855787293628678170) (lf 16040911023) (lf 16040911023))) (node (node (lf 139279) (lf 1035914784640122910) (lf 139279) (lf 139279)) (node (lf 131403384938639) (lf 837765192095285294) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726246480931749908) (lf 1022425980218163268) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023639) (lf 891813887597920312) (lf 2023639) (lf 2023639))) (node (node (lf 3825410069) (lf 963883578881130574) (lf 3825410069) (lf 3825410069)) (node (lf 3825655849) (lf 9371900854828492554298) (lf 3825655849) (lf 3825655849)) (node (lf 1810525) (lf 1044938477039058956) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 6509813789) (lf 963864884028997660) (lf 6509813789) (lf 6509813789)) (node (lf 139650795946142) (lf 1022407284896333838) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108474179749) (lf 846766899831537684) (lf 128108474179749) (lf 128108474179749)) (lf 3178809))) (node (node (node (lf 1187973) (lf 3441023) (lf 1187973) (lf 1187973)) (node (lf 11745452195) (lf 9371756724247253647390) (lf 11745452195) (lf 11745452195)) (node (lf 114912858267791) (lf 1022438072832983078) (lf 114912858267791) (lf 114912858267791)) (node (lf 130857454665904) (lf 1153022670682914852) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1543675923) (lf 1144008872278605868) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 8486511175887282241582) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 1044959922079203408) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248886969) (lf 140750777450566) (lf 17248886969) (lf 17248886969))) (node (node (lf 10404224882845128286226) (lf 1135023663256404052) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105016045559963) (lf 8486511193479468286030) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 7969669057857863204878) (lf 69825498701911) (lf 69825498701911)) (lf 3260687)) (node (node (lf 12013854883) (lf 98959670804508) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115941660810297348) (lf 1022408384810631188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 972880883537870868) (lf 135805189808295) (lf 135805189808295)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 954865381221548060) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1022421579084578838) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893027) (lf 693636812295585814) (lf 893027) (lf 893027))) (node (node (lf 11476885643) (lf 123154228576284) (lf 11476885643) (lf 11476885643)) (node (lf 846773498580123812) (lf 9371972897029367824414) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448465) (lf 1022435875017654328) (lf 14027448465) (lf 14027448465)) (node (lf 1859763) (lf 8560118009296671146032) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283283) (lf 1035926877187244037) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995749) (lf 9372080995515052818484) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108003719927611542) (lf 666609716973174796) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754468896988) (lf 8560181070686570725444) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 10478164980977407000588) (lf 1035953265466703877) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138551150149804) (lf 9371981940512506298464) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510288977) (lf 855787292823371790) (lf 6510288977) (lf 6510288977)) (lf 3244321))) (node (node (node (lf 565253) (lf 3424615) (lf 565253) (lf 565253)) (node (lf 3288670247) (lf 1144030862041055260) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1022425977399590938) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 7969885235038023893014) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938927759) (lf 810734803405406238) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510351) (lf 8265105209906579554348) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728707) (lf 124809335242844) (lf 1728707) (lf 1728707)) (node (lf 16980549813) (lf 1153040263674527792) (lf 16980549813) (lf 16980549813))) (node (node (lf 118208171532435) (lf 139647037456438) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772796951) (lf 1135030259721961526) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622493385) (lf 1153012773467504652) (lf 123709622493385) (lf 123709622493385)) (lf 17249067261)) (node (node (lf 52231030431767) (lf 837756396002066460) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823216705583) (lf 1022421578413490188) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 6789077440436839301140) (lf 1892579) (lf 1892579)) (lf 3440943))) (node (node (node (lf 598023) (lf 3187075) (lf 598023) (lf 598023)) (node (lf 12416589993) (lf 6420241643651337650206) (lf 12416589993) (lf 12416589993)) (node (lf 14765654156) (lf 1022438072698765348) (lf 14765654156) (lf 14765654156)) (node (lf 17248936169) (lf 140750106083354) (lf 17248936169) (lf 17248936169))) (node (node (lf 5435957261) (lf 1144001175697211422) (lf 5435957261) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 8264979110216524578862) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510599237829) (lf 124807723860036) (lf 121510599237829) (lf 121510599237829)) (node (lf 17249001689) (lf 891817192441036862) (lf 17249001689) (lf 17249001689))) (node (node (lf 5973155865) (lf 1026933973664432206) (lf 5973155865) (lf 5973155865)) (node (lf 12416622761) (lf 8486511182484352008250) (lf 12416622761) (lf 12416622761)) (node (lf 68725718556701) (lf 990868890144440332) (lf 68725718556701) (lf 68725718556701)) (lf 3227913)) (node (node (lf 6509797401) (lf 1144008871808172060) (lf 6509797401) (lf 6509797401)) (node (lf 466993) (lf 124807187382286) (lf 466993) (lf 466993)) (node (lf 9003056068993060733092) (lf 6494001592850987663380) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440955))) (node (node (node (lf 1253521) (lf 86870344319004) (lf 1253521) (lf 1253521)) (node (lf 12550758539) (lf 1144001175226859550) (lf 12550758539) (lf 12550758539)) (node (lf 114363102445710) (lf 1022418282294476848) (lf 114363102445710) (lf 114363102445710)) (node (lf 958547) (lf 140748494979108) (lf 958547) (lf 958547))) (node (node (lf 10134659219) (lf 927837189676056622) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 9371972905825460846638) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1044959922616074328) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153056760913526968) (lf 990910677894529112) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 102815008776331) (lf 1008923973335646294) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015911276715) (lf 8412724220483030745172) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701855) (lf 1153003977508569102) (lf 69825498701855) (lf 69825498701855)) (lf 3227925)) (node (node (lf 55528894341157) (lf 963869282075574300) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 124807187431444) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 140750106034196) (lf 1908841) (lf 1908841)) (lf 3227975))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 90119) (lf 90119)) (node (lf 99517145063587) (lf 1144013269854748700) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630687948871) (lf 1022435872601735188) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257893) (lf 8560226080294565445652) (lf 15638257893) (lf 15638257893))) (node (node (lf 1646761) (lf 95666571690012) (lf 1646761) (lf 1646761)) (node (lf 11068532859376786292748) (lf 8265069173412979130398) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 1022425978875985968) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 846777896155938854) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 1135002772535476270) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 9371783757939645825076) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 127558583386206) (lf 119311441748119) (lf 119311441748119)) (node (lf 1024123) (lf 127555966140510) (lf 1024123) (lf 1024123))) (node (node (lf 837756402512576650) (lf 1144031962022789206) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855787295844155546) (lf 9371981933915436531796) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913153249393488019486) (lf 1153011674090078222) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211543))) (node (node (node (lf 1204363) (lf 3244383) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1135009369000722460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1022438071759241238) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 792716004097916950) (lf 909355) (lf 909355))) (node (node (lf 9887652990688889487364) (lf 126450682527749) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 9371756731943835041836) (lf 1433647) (lf 1433647)) (node (lf 1712273) (lf 104466221916222) (lf 1712273) (lf 1712273)) (node (lf 8389566549) (lf 140750106263600) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087049461892) (lf 1144013270459334708) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 1144016568389681206) (lf 101716973625493) (lf 101716973625493)) (node (lf 103971162662587912732344344) (lf 7674521151578461880332) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544902529086) (lf 8117540284307098763344) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375596059) (lf 1144039658738401380) (lf 6375596059) (lf 6375596059)) (node (lf 8523341883) (lf 124809066274904) (lf 8523341883) (lf 8523341883)) (node (lf 123709823844560) (lf 8117423154432903200782) (lf 123709823844560) (lf 123709823844560)) (lf 3227941))) (node (node (node (lf 1105927) (lf 3260777) (lf 1105927) (lf 1105927)) (node (lf 7046766629) (lf 1144031961552699420) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 140752723329050) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 1153042460952985622) (lf 7449731119) (lf 7449731119))) (node (node (lf 6420178585566483398790) (lf 954849991347306526) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458762415) (lf 8486529189186280128556) (lf 131404458762415) (lf 131404458762415)) (node (lf 46734814781461) (lf 17181409379) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800663) (lf 936852088934760504) (lf 8523800663) (lf 8523800663))) (node (node (lf 963857191810515078) (lf 1026922978548154426) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 30239992635415) (lf 1144052852273938486) (lf 30239992635415) (lf 30239992635415)) (node (lf 8265118743802991411352) (lf 846777894411108364) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 17249050849)) (node (node (lf 855771350710796430) (lf 1134993975837704220) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015911243935) (lf 1022438071088152588) (lf 105015911243935) (lf 105015911243935)) (node (lf 64328477483045) (lf 675621314274443284) (lf 64328477483045) (lf 64328477483045)) (lf 3424565))) (node (node (node (lf 598057) (lf 3441021) (lf 598057) (lf 598057)) (node (lf 3154485291) (lf 7600842271570151194654) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 103365233893414) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040730801) (lf 140747823890458) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879456911) (lf 954857687928700972) (lf 11879456911) (lf 11879456911)) (node (lf 3288719405) (lf 8486430111093989425198) (lf 3288719405) (lf 3288719405)) (node (lf 9003002018649834406084) (lf 1022438074980466758) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248985321) (lf 1044939579771912254) (lf 17248985321) (lf 17248985321))) (node (node (lf 14563877013) (lf 963886877550231636) (lf 14563877013) (lf 14563877013)) (node (lf 11585104751532957909034) (lf 9371981919621785370682) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16980386013) (lf 1153002877996924942) (lf 16980386013) (lf 16980386013)) (lf 3195149)) (node (node (lf 10625756948515482959888) (lf 954858784151683100) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 14161600707) (lf 1022438071222370318) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 7010555462912068419604) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408193)))) (node (node (node (node (lf 286731) (lf 3375445) (lf 286731) (lf 286731)) (node (lf 99517413531813) (lf 117653515976732) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768226848774) (lf 140752723279892) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257833) (lf 140747421237268) (lf 15638257833) (lf 15638257833))) (node (node (lf 1812045835) (lf 8925921308) (lf 1812045835) (lf 1812045835)) (node (lf 103915460059301) (lf 9371900839435329765406) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502259728) (lf 140749300326448) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007267) (lf 855787294433984550) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 98965106638900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 9371900851529957670964) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 7674485122781442850828) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347548) (lf 7969930293024530235454) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15944730714125) (lf 1035951066443415557) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021045) (lf 9298167937122211463254) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051161) (lf 846773496498749454) (lf 53332690051161) (lf 53332690051161)) (lf 3162395))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 783718705347707014) (lf 1035941170838618140) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028807) (lf 1022408385213284378) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 855787293360242710) (lf 1958059) (lf 1958059))) (node (node (lf 774698310208405636) (lf 138547525812252) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770711055) (lf 8264979109117012951084) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 108864268427334) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 1153029268558086192) (lf 7852433461) (lf 7852433461))) (node (node (lf 47832447049751) (lf 125353251864630) (lf 47832447049751) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 1008922871206674486) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792317210304249880) (lf 846761401736445964) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 141304358887615) (lf 1153042464845299792) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4228112399) (lf 1144040758250029158) (lf 4228112399) (lf 4228112399)) (node (lf 4228243487) (lf 1022401787203895308) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214430691536) (lf 1153035863346249742) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3227943))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 11342766245) (lf 1144037459110920220) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 103365099675684) (lf 15638143177) (lf 15638143177)) (node (lf 1958063) (lf 792718203121172506) (lf 1958063) (lf 1958063))) (node (node (lf 7600842271574514024582) (lf 1008893187010068510) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105904783) (lf 9372080991117006307372) (lf 105015105904783) (lf 105015105904783)) (node (lf 51132995510293) (lf 1022435875420307518) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 855785090578890808) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410071) (lf 1144016568994218042) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 9298086856935755857978) (lf 1515577) (lf 1515577)) (node (lf 1802394) (lf 972880883000999948) (lf 1802394) (lf 1802394)) (lf 3260675)) (node (node (lf 104464276177038) (lf 94561624227868) (lf 104464276177038) (lf 104464276177038)) (node (lf 105015844126878) (lf 1022398488803180558) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304280612) (lf 7674539170375017906196) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424567))) (node (node (node (lf 1253511) (lf 3359103) (lf 1253511) (lf 1253511)) (node (lf 11611234467) (lf 9371729702649489375262) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929432590) (lf 1022425978204897318) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248690353) (lf 1153012775078117412) (lf 17248690353) (lf 17248690353))) (node (node (lf 14027202705) (lf 1035922481221517356) (lf 14027202705) (lf 14027202705)) (node (lf 11879702697) (lf 8265105211006091182126) (lf 11879702697) (lf 11879702697)) (node (lf 9003002017000365523092) (lf 1022435876628267088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443580601) (lf 990899682778251332) (lf 16443580601) (lf 16443580601))) (node (node (lf 32437673631771) (lf 1026937269984591879) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124557991190806554) (lf 8265105228598277226574) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305045) (lf 846759202847375374) (lf 15101305045) (lf 15101305045)) (lf 3162383)) (node (node (lf 11476967587) (lf 1035923578652311580) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 1022399588717477908) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288167) (lf 855787293226024980) (lf 135805324288167) (lf 135805324288167)) (lf 3195205)))) (node (node (node (node (lf 548899) (lf 3178841) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 138546787041308) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 1022418280549646358) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908937) (lf 7010456384819777716246) (lf 1908937) (lf 1908937))) (node (node (lf 11476770955) (lf 113258623778844) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 9298167906335885885470) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448465) (lf 1022421581366280248) (lf 14027448465) (lf 14027448465)) (node (lf 2023635) (lf 1153029267886997542) (lf 2023635) (lf 2023635))) (node (node (lf 83418980732527781374738436) (lf 1026919680013271092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447603) (lf 9371954894725486215220) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108004270019068054) (lf 846758103201513484) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020088513050675347548) (lf 1153040264614051902) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6241361941) (lf 1144037459110920197) (lf 6241361941) (lf 6241361941)) (node (lf 1135011022429913260) (lf 9298185957018279116896) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510338129) (lf 1153018271159943182) (lf 6510338129) (lf 6510338129)) (lf 3490077))) (node (node (node (lf 106501) (lf 3424613) (lf 106501) (lf 106501)) (node (lf 1035923583015338118) (lf 1008922871206674460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 124807187480602) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 8117423158830949711894) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370651179753903570950) (lf 774706006386376734) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943849737030778894) (lf 8265096202707324796972) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761491) (lf 118759873077336) (lf 1761491) (lf 1761491)) (node (lf 2007221) (lf 936845485825196080) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546408279848181766) (lf 139646432886789) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857884217955877012) (lf 1144031961552699446) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272279) (lf 1153011673955860492) (lf 15101272279) (lf 15101272279)) (node (lf 140754603065534) (lf 140752253075548) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 52228882915351) (lf 783713199668314140) (lf 52228882915351) (lf 52228882915351)) (node (lf 34638576148511) (lf 1022418279878557708) (lf 34638576148511) (lf 34638576148511)) (node (lf 811075) (lf 1044913185855619086) (lf 811075) (lf 811075)) (lf 3457325))) (node (node (node (lf 1630343) (lf 3539315) (lf 1630343) (lf 1630343)) (node (lf 11879653541) (lf 1135033558256893980) (lf 11879653541) (lf 11879653541)) (node (lf 14832672909) (lf 1022425978070679588) (lf 14832672909) (lf 14832672909)) (node (lf 17114718415) (lf 936852086921494554) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957263) (lf 1035914784774340638) (lf 5435957263) (lf 5435957263)) (node (lf 131404458745999) (lf 1008901980485500974) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311307530437) (lf 1022431477776384068) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783975) (lf 140749837156408) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893717) (lf 963883579015348302) (lf 5972893717) (lf 5972893717)) (node (lf 3825655833) (lf 8265105217603160948794) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057749) (lf 140750105968652) (lf 68725987057749) (lf 68725987057749)) (lf 3383707)) (node (node (lf 253969) (lf 1008900880973791260) (lf 253969) (lf 253969)) (node (lf 4228325425) (lf 1022408384407977998) (lf 4228325425) (lf 4228325425)) (node (lf 1099005867797004484) (lf 7231862348601457147924) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3277113))) (node (node (node (lf 1253509) (lf 3473791) (lf 1253509) (lf 1253509)) (node (lf 12550791339) (lf 837756396002263070) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967695) (lf 124805710594086) (lf 131405666967695) (lf 131405666967695)) (node (lf 140753461969072) (lf 855787294299766820) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1812111379) (lf 1144008872412823596) (lf 1812111379) (lf 1812111379)) (node (lf 797232803100295312) (lf 9298167915131978907694) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775720983) (lf 140752723771472) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248755897) (lf 972891881338503248) (lf 17248755897) (lf 17248755897))) (node (node (lf 10404224882845128286218) (lf 1144030862511161428) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 103916399648939) (lf 9298167932724164952142) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690001951) (lf 8117243010447808053262) (lf 53332690001951) (lf 53332690001951)) (lf 3326223)) (node (node (lf 12013887651) (lf 837768490630152220) (lf 12013887651) (lf 12013887651)) (node (lf 11953940565910847266820) (lf 1022413882368851988) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9076870068535266394310) (lf 990895282047385620) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 963872580610506780) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 1022424877619511318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007725) (lf 8559982887014198624278) (lf 1007725) (lf 1007725))) (node (node (lf 765696608578928779) (lf 123151744991239) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 792728653582860428) (lf 9371981904228622581790) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206729) (lf 1022438074040942648) (lf 15101206729) (lf 15101206729)) (node (lf 1728691) (lf 1153022671488221232) (lf 1728691) (lf 1728691))) (node (node (lf 117110136316053) (lf 1035926879268028468) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996995733) (lf 954865381221548086) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 1153002877862707212) (lf 1777753) (lf 1777753)) (node (lf 140754468896956) (lf 7969930297422576746566) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1302559) (lf 1035953267547095140) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 9372081019704308629600) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 972880883135217678) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277089))) (node (node (node (lf 1155205) (lf 3457383) (lf 1155205) (lf 1155205)) (node (lf 3825541159) (lf 1008923970718318620) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 1022431474957811738) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 891795195900248086) (lf 7449927759) (lf 7449927759))) (node (node (lf 113810124972175) (lf 86870344515614) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015240155303) (lf 8412679162496524402732) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728659) (lf 12617277534) (lf 1728659) (lf 1728659)) (node (lf 16443547861) (lf 1153042462697816112) (lf 16443547861) (lf 16443547861))) (node (node (lf 711652314142883974) (lf 927843786745823290) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638441930791) (lf 1144037459110920246) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272277) (lf 846773496364531724) (lf 15101272277) (lf 15101272277)) (lf 2105599)) (node (node (lf 87421577519247) (lf 954849988058529820) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705567) (lf 1022424876948422668) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859779) (lf 846759203250028564) (lf 1859779) (lf 1859779)) (lf 3457327))) (node (node (node (lf 204817) (lf 3219847) (lf 204817) (lf 204817)) (node (lf 15637815465) (lf 8264916051025648255006) (lf 15637815465) (lf 15637815465)) (node (lf 14765555852) (lf 1044959919126413348) (lf 14765555852) (lf 14765555852)) (node (lf 16040927441) (lf 855768597904474138) (lf 16040927441) (lf 16040927441))) (node (node (lf 401425) (lf 1144001175831429150) (lf 401425) (lf 401425)) (node (lf 8781505959783715651726) (lf 8486340039101441851438) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510599237781) (lf 1044959921273897028) (lf 121510599237781) (lf 121510599237781)) (node (lf 17249001657) (lf 936853188714823742) (lf 17249001657) (lf 17249001657))) (node (node (lf 10268893333) (lf 1035941172919189582) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 9298167921729048674362) (lf 12416622745) (lf 12416622745)) (node (lf 1567305453124878364) (lf 1153042460281896972) (lf 1567305453124878364) (lf 1567305453124878364)) (lf 3260681)) (node (node (lf 237585) (lf 810743593928343580) (lf 237585) (lf 237585)) (node (lf 175926021652528) (lf 1022424877082640398) (lf 175926021652528) (lf 175926021652528)) (node (lf 1099004218327990436) (lf 846767999343181844) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3473723))) (node (node (node (lf 1384593) (lf 86870478536732) (lf 1384593) (lf 1384593)) (node (lf 6862972516324592599178) (lf 8264979101420431556638) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071971074416623758) (lf 103365904982064) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 958515) (lf 6789194543922755797030) (lf 958515) (lf 958515))) (node (node (lf 10403094675) (lf 954858787440328750) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 9372080992216517935150) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 140752723837016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153056760913395896) (lf 118759873036376) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10671579275) (lf 1026938371710943318) (lf 10671579275) (lf 10671579275)) (node (lf 105015911211163) (lf 8486511196778003169364) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364418639) (lf 6493947546356924235790) (lf 69825364418639) (lf 69825364418639)) (lf 3277077)) (node (node (lf 88253503491431971867082756) (lf 1008905279020367900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369674949) (lf 1022421578950361108) (lf 15369674949) (lf 15369674949)) (node (lf 57731273498665) (lf 1153025968144105492) (lf 57731273498665) (lf 57731273498665)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p33460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17a44b08e978c9a12543384e6f8b66010c0228e6f0bce172474b481584ce0ac22f4c5e90af215fc4c989850daa14dc37d45e9a15e264c3218709008a42c44d085b32172192432789ab120e1b141d8872d10ee21d4427885b107e20542f486fb0a6e42cc85b45e9a16a24d411185e8a17342bc4c984a30ce142de28f85370a7e26144ba86c71fd542d636986d5135642ce2038984a16316ec35986110bad42be0f088aca15b14cc28950ab909e20e23aec8590eba01a23d0c80d03ce1f8c3d050a9891e41ae8358068a0ef01a483b81fea14f1a9431a85b3066a07ec2e78711106f20dc42d8866a14b427429650a382c20222850c2bf0461427e28581cea13b205c3c2c85d0f09214e43288530d1542160f390850f11426684c8117213720643bdc85f0ef54266219852ea12f01a40519095a0fe1d6a840c0f502653f5e2038b9c96d3058c09f47679fae1d9a570c42109092b6656c8b6907622b8256ccad921022bfa849c34d10ea1f3e42d87cea1231ab4847c85b10aa1a2a846c7731037216440d508b8f321dbe42e876ea113079c843c81b210b21643ce4b25874e0eb45925083a0921f7a840c3b5168d41fe42f8766a0fb088c59e4ad987720ef456c507b88961bea83cc04b0f0e04ca4c6c98b131a022283bc7a50eb541d6297875f80d21d7c40e507382b61674838c069092241ae835875ca0df10dc0ad859d0a5e1244836c81b20d72164403506985ea0222833c05105c51e9e42c87a6a0cb268c4d38088a0c703a40444f459e8a0f7a830c1690111417e25b83e7083913c612181fe89d313a434884f0a0bb09cc82dc26f0065416631c8714879319641e450578e160ee44184fe58ad63f9282ac85b1029414e225905182d20974827c0ef011141363f587e0a0971f44824c84f107d3fb638583b91fd9411e17382b2a08b106c2fb504390de1f64820c7090e4e1a141b3503f9efe218281ec5530d2e1ce281dc70b07423fb281ccffd0c653fbe2da8feea06f1b1431e8724a06b1a6c2a845e5880e1792819c693060e139c1fc8032a063125423f502f889202227a0c4b10ad215421a3c3471e8140b63cc878f90ba1e3a79ec75f00d10d1e13d827d1e790ade1a382b6a057192c39850298d22152a725c12f1c95409e36c8730a04b1c1c3638728a0473df41c55021897a00ca80fc4b10a951d463a88862a03b1a943abc75710c21c4280dc2770c65406606284808e571c24395501784fa06141c450158c861caa809c64b0e6d404643188650fcd403e3268fc090631b2439447538ea620c2806c105028d40060c083888a03148428044b58c72400439244b3896612d4019500b87961ce228dc0bf05ed145628d86970a29402632287090d920f0439350078c9a18ca387c7090e1e40163e090038e121b1431e87268e331a9c38c50018f821c521e4c3c90e653ffe12a824f0bb1212e2de85c1046118ae315886110e2212a7f8cff110e93ff62df85c100653fee363857f0e493fe60bc817d00653fde38487269feb09dc7f44ff38b763f023e0cfe310dd1d563aa87c09fc31c241338fe09fe3216c41e4fef880e17a27f0c3b105ce1cb47f082b09fdb0bfc1b34feb895a13fa7f4c18107153ce62588f388e4b1c243924fe78aaa152a7f2c6bb0e393f8e43888608f7f213c3df4fe18f7e213c43b4fdf845e19541194fdd80d21f5c3afc84d0ebd17b61f1841e858701542f682c304610ce6021824f03da085a197c32f0d260ce27edc05504a20afc11740af807e0a640574fd98ef63f5e42f879a82ef12dc2a6417582ee00340ba4103820604043504fd586020e0a7e9c64f015e09e43194fd180821ad435b81289f9f01040b280889f9b17c42218fae9f9716f42f986329f9307b410a4fc78d6e0cca7e2c251049e0a727e1c43d087e11627e0c2710c653efe0b4844f1f753ef632986329f5f01547d74fbb80aa094c0444fb981fe04827dbc3cf0cb20f4a7dac0ff02ca04827d9cf9f1f6309b43194faf846600c42104fad80ae110c0444fab807e3e927d4c29b1f3d3e9e35b83369f4b03fc19381209f470a747cf4fa186ea061a7cfc03f015d1e9642f87a49f3b093c02a81ed04653e6e0088007000201a420487590ff321743fc449f893e02227ccc44d01113e5e7c987171f2b21843ab87d910a20d9c314868a9f271874311868b06ce3e4642a885b0fb93e3e2b1853f0b513e3607e81269f1712c42b1854a9ed71c241df8f6b1eae1cb27c4c07d0a8d3e1e256852109fd3e1632d84849f071b5429c85129f0305ec0bf80329eff21c43ec436f8e120bfc364836f1eae1c9a7bec69f0aa53dee13d827d1e773cec2a94f798ada1c727bbc301066d3dd6290859e9ee716ec2eb4f718f1221643b94f6f83f60b941424f6d8aaa153a7b5c709077e05bc7b4c26906d51fa63aa87e89ecf111c37d4f658d621c827b1c3fb00653d861088f5f8b760ffc2ef4f5d8d5218e43884f5b896215427acc7091eb13d4e3848f530eae21847a787db0ea221cc7acc7290e5619ec30d87109e9f0da433f8f4e9eaf21cc7aac8650fb53d4e38487d910de0da434287289ea30bf41b34f4f86d6188c3884f4d83023d2e25b85529e930f8c21e86b30d6a10027a3c2e70c8a0ec41ef87271e8b1f947a1c87110dd3d062a8869f07113cfe25b854a9e7b154479dc4bd097e00ca79cc56b0a95) (ReplayFast.packedGroup 6 0x1c9c03587db0792011485886350d4a218c3ab83ad074e24a23abc7070c6a1a94388886110e21f6402180450bd239ec3ab860b10a9218e3ed87070e22218443887d9008a42c41cf85e90eae16f43698e688eaf420c477883d12911c9e261806b0fb60f248598707008a42c44a689a311ea24e431a86a50eae20f21e4cd3900d61f6c26180452162010402183c91cea21bc35b8301066a0d3c46887270e0e010401f8043125e23a445183ad1cf637fc6ad828303360f7c80890588e4f1f6c39383ad1fea0ecc45f47278e0e1a9431a871110c621943f3803f0086011473d8d5b0bd20f7c42a82830e4d234602183010d6e010419a834f008a42c41cf83c711aa23440e988a291ab1c1c31a86a50e2217a443188650fce0f7c1728f0d11a921be261806b1a720f2473a80452162245c31a86a510de1b4c48f90c9121921be261806b1a720f2473a82770e0e011485889170d4a18d4388886110e221bc3ed8e93218601dc03c8693121a0d841d686fd2006182c48f4e93873e400c48f85bd1cd139d632789231cea09dc45889391d2623741d590c50c653a4e13b83011fd139d645883c71cd7074c46e43c98da20f22427c3b30bd11ede42787b69a7301ac03b830d00f20d843ed839d1a7139a6327860b0bf20afc7864d398082010c41fce791bfa0c3c76548358a7e13a2393c60b11dd01ae02290b10e4e01ac34a85bd107e39d4735883519a520fe34a902b07a101ae39386950b7a130c02290b11cd220fc69c8e75079601ac45c81d3110901ae2de883f1a720f2c0358079109616f46ee8c7b0446235646a81d3115139a639385bd0986011485890430d2a16f402290b1205639a2737c40719d11c9e26180452162426474990c70e4601ac00f8079106a08bc1e88fe31d2a39bc322870721061b241118727133e21bc31a901ca18f3a4c02290b100d6007c03c822f1fc620fe41f83ad076223e241fc06b00f2007c117883f1cdf24044828de38c6a1a942f4483f8e0e0104021883f123e24c435b83011a7a1b2419a838d069e3d1c4774d3d8082010c35b8f76907f400c43b884f107e1b143228041007e420c1118de31a7a39bc0ca88a2a10724bc35290c69d2743340358079003e08bc7f18045216242cc735c06b00f2007c1178043008a24e448489a3135a0f444a683a90b66190436682231d2639ac13585c92076420c2f350cd80d601e400f822f1fc642cc69c4ddd917e074c4474d3980d601e400f822f00ea010401f80431272242449189ad0d6e0c041118337071a0bdc47a88b105ce34e40ca8ddca133130c02290b100d6007c03c822f1fc6410c84c44838c9a126c241504380ee0c3403c836100d601e400f822f0d52410c48088f9120a432e31a90c9875a17a2821c6a9008200fc1d890c706a237b46a48e8d032a410a863c92f126218d42f4509980d601e400f822f1fc6011485890b31cd301dc186807906c201ac00f822f127224244d187d3935a0ea417d83510b66190436682231cd20d2c2fe87d30bce1fac4205043844622a2802c26b20751c4e38387129ea309ac7a84fe38c161b4c7694f1b851618ca786c60b1a5f192433948fb8e2223667f190428fd31fa477348559e3617247864805909e201241ac3b1074e23ea3f4c5c91db51ef60c481951a5d1d5e3ab87d88e6721b43f483de8bd31c1c80287108b9f133484c45058a0a1a82261c5cf0d2a18b434d869d0d1e17a430589ab0bfa011485889a10082010c3de87db11e624d436687330f92248419a86f909da25d4261894b11b2431445644c38d5618dc2d9870b107a0bfc3ec87dd10e2216c41a88550b9a1a2c26384c3180d23661e388ad03a623623e4c1fd0f914316020803f17fe06545de50bd86161a82744c87b200520e682590c08b9f011485889a10bd217f43de87db11e642f449a87c91242431431b864f0b660104021901b129620f43ec8871106a173c355897510720e6c19748398df23a223e4c6370b661ab417d83510b9e0c4441c884f0f91431631b85b30d461adc2e7892110720bec1a8884f0f920c42861c39d070542f63de87db11e6193c2f4860b1356011485889a10082010c0fe89210d6e24d485e83350d320c04399894b107a1f843f5887b2056400c4d850bd91e607f449086b7126a17f437c86e30d9a23cc0fe89210c6e010480d894b0e160bfc41e87d90fba21c442d883510aa42f47448974a17b16cc35585cd0d1612ac26384c30d420c5c6fa4e898082010c02284ed0d3e0e6c19b4733873e0eb439989b0907b09a481d47db807e010c176826d053d1ef62f4860b1356241c32085fd008a42c44d085b31d1224d436682230bce20ec41e883f10ca216c42787db0f7a1f448608921218642f4479881585ce2052861c90700ea00fc021807905ca0bdc158826504d60a8c1c6894aa1830bec1a8834aa17f18bc33b4f919f221a2a744c3b11d121b444d847bb90e21eea85ec03f00860a7c1328271129640ec49a50bb83fa314285cc23b18f1425684a8068a16f0af4162838aa16b01a484a80a89db3193424d86709d130e7c1d889b11ceb192c3994dd58082010c089839d1ba917a649a85e9008a42c473a89a09cd3010c0228e691d1617247444ed38c9217e273ac6b7124201dc021804500f20d441b08ed91cea172476945e98bd226c4859c6d1205542be7bf87e48bd3)) (q (ReplayFast.packedGroup 6 0x94c11a5039830a060c1bf9038a2671ad4275513185ce0f7a897c16f06d1445618083329c87161488a4db19c8606a46d8512d8ef61d62895c37507a53e4e2588f410ad206147c9512986021a82246d06b0919449e31a86a50e2d44961388fd4a24709ec890c27d0965447e04b8f9ea23b082414e511b8aca153a88cc4930aca16aa88bc41b08f5430e30490c2a22b0ecc80a51138c121bea888c6d70ca21cc2887c63909854436433840309fd20be3f58806905b20bc41687511e86442e38b861b0e49442625884e6a20f1f042614813902621aa882c3e30839440e2619101a07e0da287fc4af09cd43f612a822ea1f741642a950f987e21fdc03445d78c26175a87bc85310e543d604c80c6a1e71ac4840844f0dfd43c608290ef82c204fa876c25d06c143ae3ad87b1044943a616f82e104ea08ca873c1650241439604c80ce9d133a2476050e384220cc2870c6390e2d437e258856907fe139a86ec74d0ee1436e35c8f72a1b3159c38e50d78132032286ac105030d434e28f8702a1a315a480f50cf8d7e430e1ff8f72a16b1ac47bc50a781d20332850c5710e393dd62ab8f74a1031ac437e506f896e431a82cc105027d40ce31a87169fc31b447cb44ffa0aa13fa7e9c0e701993e961f184209f2f195c3984f93861240ca7b4c03721693d4638390a69bab0c346ea44b58e0e12d27a7c7071f2d3d1e02890c29d2716ec7494ae180462b82438c03f1fa5187e30f8f9290bf1c1c7a7485d8e123d1a2ebc5bb0bad216e070906e8bcb1b2c2f248598c8a3f821b7c3b906dd215e3858f5090a3012c840484d80aa4282424c70b1ed113c601d84f0908f1c1c82c483382c20d82418c709106120ae0b28fa4904702547d0436b8e160daa2e6c5b30b99045601c8114840300ec10042038076080a0ffc03b03fd0fce01e83f287e300f41f843f5807a0fd2053c037014d028e01b80a2814b00dc05240a9806e02a209ac04b026904ce0258132826f012c09b4131809604c208cc039023102d602480b4816f012405b40b9809202e2113c04d044d08a60268228844b0134112411b8072046a1fbc03d07ed081601d8204822f00e408b440b809e102a206c04f0819102602784088823013c208440f809e103a394c7090e511d8643887608033213400c47f3909a1fca3b5c84d0ed5202642688468eeb21343ba47ff909a20223fec84d0ffd1fc642c87f08f5f21643d7478990b21e223bec8590ef91fae42c87fc8f9b1fac3e647b98fd61ee2409c83310251e5e41987968f8f216c3e3481190b620423f1c7e310451fde3f187f690431f8c410480d8fc62032401c7e31005209641588488f8720ac3e147b190561ec23d4c82b0f511d3642f874c8fdf217c3f7479190be1e423a5c85d0e951eae42e88248ec721743d5468b90ae1a2a3b0c8510d1501a63b180688eb71d8403447598eb601a23a7c75900d100663a780188e9b1d3400c50158e1240521b3c70b06cd0da6385836886db1c2c1b647178e0e1c5a38ac7070e291cb6384872c8ba316cc2e84d5d8b7e35725b4c05316d13b4e2de8ed2a19b12544a4505f80ae417a161c25105853f7e02a8fde815f03ac0574fff8b763ffa2f6c0570bd94036029900c9ff7190c7fd4fc9849e3f227dac0411f693f3612a8fcc9f7301047dc4fab82ca3eaa864c0951f5108be02a822e84630154118423380aa08ca11bc055046d108602b8420884b015c212441f80ae107a20ec0570839108e02b8422846b015411a4215808608520fcc5c103f10fa62df83e8824f010409341238082048a090c0410241032e02880ca819f014406745fb8b7a17ea7c6c0411f19050602981408287014c0a1414780a6051a0a2c0530289033602880cc818f014406340c980a20322092c041024904fe029813e8253010409445d98b7617622eec5bb0bb917e62de85f88bef16f42fb42138086084a10dc0430435085e02182168433010c10c4401808a10027aec7071eb9176e2dd85da8bbf16ec2ef484b80aa212a7a4c0451e91431e2b2854a8e971d2c00c50c58da21cc2861c0c7013618ca84cc069022a1dec3ad43e7884216fc1f386a0a10718c413e827b0d42411625c84bb0065410e31890428b9f055c01e85cea087027c7fe501d9d960f747534ff58d1e1a5437d4fe980a2015416e4fe38d66184437d4f678c6e07f41424e958daa19342de860b20891c1638280570a293a4e2e08631042e0a7a744c3dd1dad2dc674485790aea2dc2744cb770afe2e3a2ebc6b31ece175a73dce5307ba39d6728818b1a89394e6f681891ca539a636a85170d221bfa6ffc6d50d6a14cc37f4ae180562b82382c6d50a2a145c1f3841e8e071c0c34687049abb110422383e89ab7058c0b086fe9a731bec37e816906c125263268480923f1ad425886a091f723ec0cb81991a3923ee70581951ab9235646a81d303b2293246aca9703c2271a468c64d092a19da437c64d093a19da432c64d0c2e1264338486384d20ee47f687e18fc21fac74445e78b6a190436685e690ab223c2ae892c906b1a9413587d9877a1f622f3c2230bcd1f6632287578e0e23ea393c041008a20d2388c6a50c6a130e3838710879316f47f1406b80d61f6c327804521620f2439384c3128e23a413483a7125e3fb43f087eb10f6400c4cf85bd0c161b4c2fc8f0d0bee0ae47e544c38986) (ReplayFast.packedGroup 6 0x16d42f2528b936e4a260ec89eaa50f0bec3678760a50b1cec7bc52838e821cc2883d1071fed497e104925ea4b349643925281a0de27a293fd1070e4949f63a884c28e4315b4390527b8aea27a42be8f4d136d3ef62de8fbca4f3413443d8ff69ebf1afc7af52778302154a861c34f0c261ac43a289eb21021c7c36a89e913c215d41a8903713be21cc1c783931eaa430a93ac3ad1fed49ce12b82f6a2cf184c4f851179fee400c394863b0c8627bc2ba89e513d2445c3349166a22f400c39489ef0aea445c4f446138d62184a938c0ef05ed49be7fb862706cd49a60fd81fd0bb227b289bc64b204d1d1e8df82fb226d15c612d821a87ff1a8c2b889eb07fe27b435289f10c271d1c86c43ff8ae227ac3518885110e49a44f886a70d52279c4ef853f0ade0ffc30984e8a4d315c44f586a321b215c43a389eaa4cf182438045718d46499c4f886a70d4a279c9348571216627ca936c73b0e61499e2b889f30da2496e39d902aa187430c4f150afa15e0f7a861c83d1395428613483668ae31a8c2b88873214227c435386a513ce27b486189ef206e15d44f4853324b542863a286a31ef115c63518f5524da279c93389f1214215c44ef86ad24d327b492d86f3219d15c62b89268a4db3d5435386af13e2277c2b692698d461c84934838f0726278c935c269139549a633f86a30e420e3c4f183a706cd499e35289ed24cb0ffc8585263875a2782890c69f246e44841c452618d320cc292fc30124bd184e08f8612a4bf3ddc1988165024549767a18ff68c27116422f8f7301da18543098088a4b7437c4f652598d92278292bc6970e0149560c083d4a4a706047a0525182da3d02927c4b70d411c662ab8718a49b1bb45b451e18c3201ac04450458c16108a376c10702121bb48f04139805a009c09c9044a4970abc112524988423ef420e524782c21bc437292458286490e08481070d41490604980e51f3e4724063923f8cb63ec291ec4092477200c3bb5239899a03d408c47a181c21e842455237860e09ec1c45235a42a0fc2919c5e3044d48c6070879d100e079c245819f08c24722917c0d9006e054c08d877f0ed63cf400380a48f67178c113840f10061eca916c03701ba1d3a915c0d9006e012c07a87590ef648a2054c195015148a60ca8116a44f03dc0c48116a44b0c9c09252238d82177a910c8030f19487e027804b1c7d1f0e328873885d31d6c3e182e8a3fb0ec41d183a9164d3cd62ce8f348f4747f43d1521d87e21fdc3b6521b889a112c043808506c21adc37d52198026089290bc44308451cde32c83cd0e6d48563fb8782a42712dc2895211820a2da2907c4df241b462409186b70205482e76085971d714826217875ca40f1aa426152058d7a1c82901c5470d6a1b4c35051f9829603d40dd811723f202da900c0eb08b947fe23a80caa3fb1d8c11351fb89be13642a551f98efa1dca8fbc547092610728fac5d5080147ce08586a0a3e303d408b51ef83e2085a8f6c5a10a8d174e2e98216a3d7093c11751e989c2048a8f3c115001a028a8f2c50b0285478e35985d8a3c31b8435051df89e6151a8eec0ff0245476e29b814290531dd441447818f521e028ecc34303d608a28ebc3e31f4a182420051d5811a02dc0528771a0fe1dc28e9c115230604ca8e8c4df0245473e2b48546a39b03ec0b981330f121e4a8e5c1730f1e1d928e4c09301ca0322820cf431efe4102340c6810d0e471e7fb91c59eae0d9a8e1c257042d470612c8214a37f0bec8dec351062146ee35385570e2540be022902ea37310dc2ce80e121510cde24a864d066e46de37a8674a36b211c81f883c9def3bfc2cb8ef6a3671b0c25984eca3633e4442b51af8d0a0d9a8c7c2ff16710cde326849509020cdc12e918f1f820b1439f83d0a35b03ec09851ab812202da8d4c7890261469e16883d4866f1bd434a85bd0d1e12543268675219a0b1423d873f066d469621b8cf49017209440551a399ca31cc2f18cfca343132c08b519f8f521d6a8cec75b104a18128cdc4b70a2d466631c86a7098541168228516a32f1a6434f8516a32b043c0194fa5887a3e928c9c1eb03fd464614b8214a31f0b1407382f6a31b1a94387518b808a00fc22d433784ba015c1e883d5066e462c3198fc106fa0dcc1bf82f707ce01d48a9518b8b7e1a6c2108481038a145a19bc25d00ae01ec0408085087a0bdc1b0845b1f8209c41c6830101560a5c7fe833701fe0e2215fc2bf226946260b38128a30f1f043895185822a460e3bd8786a3031f1c189517f8d7a0e3c38f517d8d5e45ee1a882fb22f3044c189412f875604ba8bbc2471e7945d635390e0a2e71dac3bf517185fa0da2295cf3d0a5504be09786cf069914ae40e852aa2df0e4438f516d820a05021a6c35105f60d32159c3af04ce0aca8b5c6c30d4145a632991678db6106c2fb5165878620c28b1c6450e5545863538712a2bf1af438f515d84da0a828adc40708e145661088336a2af0de435050e38d82438a8aac7170f821ca28a9d0830711454636d86a0a22f194c88b514f8d823dca8a6c6a921c1452e0af813ea2930c041c45147842217628a2c2230561412e825834aa28716d4366908e9ec31afc7b051418d521c4a159c0b30c8e0aca89fc76110c144f63ae87728a0312b4280513b85fe0da289cc163028944de3e6868aa26b))) (q (q (ReplayFast.packedGroup 6 0x4ca95dc04f0096308295cc3dd19094ade34a869b0a2d4ad605f8480a56716ec2e0825b042d4ac667084cd19fd250e2dd85bf1fca1002446cd8d0e36250c1c8839311194abe2dd85bf09ba1002956c7ef07e54aae412875a911b078444651e585560ba2446c88d0bfa479417692ab0d2a18b495789e107424ab2957c3a30d2a18b4956ccd30e620f42955c5bd13c627dc5128a0910731b341d485e7044620e28f2c5bb0b82186410b91e4911b1a54316868f0dfa4a9c69c4889911222340444885910a221c04452a999fe167467b52a785e609843394d9b8082366a952cc5f181a0c3c65152a382ca04a21fbc0690fee0fda6b3c45309cd1f861de87e110ad250e6b3894325431c6c6c6529fa53e2f1c0ca8c08a53f065c0cc8baa9f5f0e9c7d7529d99460f74646528f989a172464c4d7d993e0f746454943928635f49475295844631aa947c3a719a54a3630b8670a0f71a54347844d20f5462e2bf8a86a0a705fc8c549918b0a2dba3f9c6950c5a1a6c2de805300a2015c4c8851d090a25f43f9895a9afb0e4c2dd85c11afa414c91ac259042d414e829868f0e3a4796316863123ca0a7a8c5c17b1ff9414e1c89052a19f054c120922aa0a71c8c8694d7d8d1e1c74391839107261a5431885bb0b8242046be8217246a00fc14f866d231535f634a928d2101250e347871d0e460e441c98695128635f453f90cf20a6420491a928d84be49b665283dd192148d631690d31d26479622a8676a1a70bb41e85053928a250c34a862d0d1e434c37d867120a619ca869c9450d2a1a6c34e85bd0d1e185c37c82611066145c5ab83e721a6451e6748cfb09f230a2869cb570c5a1a6c2bf8b4b0aa6070c24250cf8722334c7d7c3ad164136ee17686729afb074c5104d6787221a543168d6724da2d826b3cd7d1ace293a6becd7d1b6705b46d5c69b0aa535f634a862d24da35f46c64d9b81fe02547fe4d8d8d36152a6bec71b188e1c6c1c98b1705fa35f48b883db07b2324465282991f6a2f340ca8c0e9afb16ec5cc8b170d5a1a5434787dd0f8e35f4189834f0dfe303c6c3c4df231135f60898fe51705359e34a862d24d92fb60b685508fe715fc737475f8d82451a005c04b001635f22fac75f0a4d002e5f6804f009a36b46c687f30be217d400586fb0dfa142c923491983ea0c2a3f9c04d1b1a013c6d68bed0fe608cc01681f500164a6c7d7814280171ad4005491582c647923f9c04f1b5a021c04187f31b66142c210802f02851fce0268d8d04a60954869405d81fa048202dc6c325360c6c6ff400ba51a013c6d6800b1e9236aa005d0cf1ace013c6d689190a1636cc6dc84f3251a01346c684cd001624542ca87f30b860ce46c385c9061e36ec3778d9a80171334005800900b6017418692350231433e94686b71f1925be1f184008fe7002c02d805d0a4e0fd43f9881c92334a340268d8d009e36b47e68dbb123236cc8678085010e050c01680fd12de08ca867c9191b66013c6d6804d1b1a3f346dd90cf251e050a867d28d009e36b4017802d01fa10844b7cd67009e36b40268d8d0be61a3435b8f490d66433c6d58d87099a17244b74919809e36b40268d8d1f9a36ec9468163028603f435b8f490de21acc6b38dab1b360ce46c3830f0b922462946c04d1b1a013c6d68bed251a058c2858441028600bc92185f508414a360278dad17da4a5494d928d009e36b4026927b1b194a6e28785110d414a560268d8d252a013c6d681f524f608ca94ac25104a6365c1ee8d9aa5231e6c3bd8114a51b01346c6804f251a36b27d7c08501063eba946cfcd251a4a3e0b08702a51b050c7e6802d0e064a2e1298232a51303f40af8142a4f717c42fa86faa4d307b4109525981d63e7a740c2af1d01433e10b833904b617e2805c30704f60e0a533c1671f7127b607580ef08b5272e36f86eb0d411cf633386328ae315c42c2857914d115c6533857d15c90746029805103a1140e0c08f7d222d11c62b889b708e227c4309928888e30ffc80589f30ae226dc1d9873d13d21b1c2c1872910e61d4488789cb10ea415443b9049100a4a3430d86210c6a27b42dd8fc10c9219344f789e5080e179423885fd219e279c25681a90a0544de7bd83888ae315c4861c181223515c680589f313d649ec861857124c63c6288bc1811ef60e2a2b8d00b13e627ac861927b0e7a27a4363839f0e52278443a88730f8e1d4494883750ae24a3c4f8457187fe0e3c1c886b113be15c44e59269237d430e39e89e90d8e2214443874513e206047bd8f7d07160e7c94787c1222d402e32590c325161b4480550c38e8642ca39ec4b70e7a431c4f54ed78d923fda39ece7d13e649ec76b90c313ce12bc39e89f11fce4a52861c73d13e246ec73e89f324f63b5e4308f43206e27bc74a89e50c86496273ec73f226d1cf673e89f30e7a44da73ec61313d649ec36a87450d6245bc38e871f0aaa0e3c93889ef206e21d440887c70ae21bec86185331dae279a2b8c9df139618442b889ed03fa39f276bc9df13960ffc76b929b216218447f183eb24d2147c269868906214a6e4ef89cb13da07f473e825904354a660168216a4e30f24786929704a249c28b7c6b122dd4a5e324860b0ce14a561ff8712a2d712bc8b55291a52227c4949c6b10e3d4a460c0928fa3763d044f3528d90e61d441ff84c28bcb) (ReplayFast.packedGroup 6 0x6a40d68d98a4b70c149ef4deb832a37aa8afcf3f16f5426e0ab909aa2bb0bb48ae4f6d8da24f623f2cf7f06cd1d7ea05875f1706192c7b6915f0fca2e028afd15f0ebe2e0c346925aa2bf1d7c9428b829fe70e4c8af47e58c6a2df42dd8fb115d61f945974f6da8161d7c5c1864b281a2e0431a8ff316f91d7e3af8b51280e0e9ca04475fa81628dc30d940d170218d45be86110ebe2c2c3548ff30c9e19245758b7f07621b147fb88730ea21c4c7b6818103a62a32a06d40b22df1d148b752058ada4812a05cab70c722e043a28ab70c6e2df431c8b810d723de2a04ced70d922cbaa03c2ff165d3b5e30d8623238d1f965a8826b074640ec826887b0fca2e0c3228ed68fcb2d4439f826b20763dfc3f2904d10da1f7c82483a30e222df4a0383df05ca192c9b85407869e1b4435986fd0bfa18242f38b7ea0c30974830540584ae084a15fc6d3057d0cae286814286530594094832b065114a62ec84008a4b14940328528a8071afc2ee5401901220729ffc1bf21ad4ff627a84650811453e109914f04294fee04380810c9e0bda9fcc2410b9207ac10042d585aa18ca8d0c0f702ae06448d0539d89ea4e729fbc15d0a5d4fd607593c8a7e70c3c08d53f18a7641129f7c4cf26154fb61678632a7d7068c98353e98c5e0a729f3c6d50a394f9607480ca9f33097c7cc53e3813a18ca9f0c5eb08e6107a9efc30300654f763cd81e6a3d707b48f553db9e76060c01953d98e7e40aa9ebc2c901ce3d1a9eac6910d2e1bfa9e9c5bf0b7a1a6c34a851327a310fc20f53cf81aa1dcc1d880b88d8713a427386c31f713dc699680fb1ee10b863b78785016e003409842d985c218bc16c53cd90d242ac2e853cb8b7e16ec20053c9812a3e7a9e3c3b91421445e34f9116a78b09ac1b753c396e22e7a9e0cf431ff54efe0b9878f0ef14bde07a92f6a77b10c41f0846526c547c60a591f0a7773e943298480a7731e540b947b38192031c23082a70f654cf620e933d084147ce08691f2a76f023406980a4a76b0a443194017802e08029bdc3e126f54ece232937aa76300f42188f3c8ecf1d9c05253af888202229d6c091265d4eae0c5808f006e03840a681a100961d3c3c78172a7531b943788102a74f10fc23a841ca74b3cf49d1c81d0a594e8640180688bef1b4c2fb539f811a02929cec5930a594e6e79e879f03cd4e6637486dd24854e5e0c481a103cd4e5626091dea727037484a9380a367009c012801d005a46ca9c8c6e30d414e3e910840c9ee33dc40985323881a4c8c1fa538d8be208ca948d29103cd4e2e0c7937ea71311242005387888610829c2cf73042d4e0e2238546a7030374052537f811e02929bec153035a4d9a32bc6d90cad4dee2158408a6f305340d0908502654bde0a5930d25ed4dde1298360a6eb02349b9c0d3016d4dc63088672a6df490c0a0536d82d23eea9b5c73f20254da6220841ca6cf03d49855365820a050a9b1c4fd08114d868e483c725994d7e12d8faca6bb03f448a535b91be23740445359812a3e8a9abc0ff23a14d560279208a6a700740128088a6a307c4185534f8036008c0444fd19fa2048a194c10302450c6619483190d414d3621584650915479e83f91e6a43b0054006921d01494d2e00680a4a69304847e8cfd102054d1e36a86d3084143e602783e121f14d1618c8216a687049418d832b0d414d060d692bca67f0f8c7d2841d267b194c2fc533b8a121b4c7d25339864a439a913c153244d4cde1928fb4a66b025c319533388d606c405b51f5889247d2998c2af016949a61279268a65f119c05b532d836a46aa979c03925e54cae1f085e308154ca60e190f4a3d303fc8f4516d82c645b2993c0e51f3d4c9623b8632a6471fbc3fd46578cae1ce2990c3a310ad4c7e1d3826920814c7636483ad06a23d147fb52058726481298dc4790c650b2615e82c90c654c6627c8132a62f03dc1878114814f0a0c053508783ce421c293531580760544025843b22ed4c4e0a680fb03424214098509b822e426c29351d182ce47427c4c0811f114c4611d81eb04054c3e25785330d6a13b2986d183022d00163fe8f3d000a1022985c1971fb3079c7ec81169f3303bc7cc5309807a10cc79e5307812202d2982c3d919514c0e27c8c2a81530364054488d8d1e2234390530181323ff2971d2e319294bfe06a8be2a5fb137c97352fb8ff2102a584c5e316114be60a592f781ea04c296fc5c918a14b6e96d8cdf086233d285cd2df2172317a97ac15b02a6301a979cf3d0efe045a978c0e50126031a977cc3703162eea976c043007e0a8a975c0d9011e028a974cc9507ba32028e1c5bb0b82470a973c15f01fa048a972c3cd0e714b8e5fe830f18a14b8665a859d19714b7e1238241189108168cf8204a5bb00f401d8c54a5b710e421a8cd6a0ef07ac83b4cb18bc632c296ccbfd031230da96bc0d901c22f0a8f3c77b23cd4b5601c803d18014b4e5dd819517f94b4619392c0a59f01345ebc04917ad4b3604980caa5974b2c646823d18f14b2e125824118c533ee67d8cef0b2a33ca67dc59d0b2e33ea964c78b02654b0e0c48c3aa543036404792c2911b223434792a121b14b1e099909d0a4d41ae0ad906aa58b034c79e405d82be0172961c0a30ecf1d9c0f352c18b76170491a52bf9efe1f12616cc33185a0c3c5f852bd829a)) (q (ReplayFast.packedGroup 6 0x530e1348feca54f09649f492a6a983088c3ee87cf069502f603f80bd21d152fe0b08142a07f09a48cc903f06cd507e24a941ea97b15b479f52bfa57e0c528e3c3bd0c8a09ac8e354bba7c6061aa5cc1b11b3945d6a489174a96f03140e747d984d218e43ec54b585fa51a289fc2fd227e481aa59c3bb10ad52c634785bb1f920cc2813ca4f03a62a627a9c3a71ea53ede36c8fb7204d524681f8848a4df52449378b60863b0c74350514584ce0b9c8a254af8c8a522a898c4b70a2e07047a55011a02244c2a56c16d1e9550460af9410a9570eb450854a9875a0ec456b54a78762462a159c2e7056552960c0941aa94712ac2a554a18c9a125433a46818e121a02a4fced728111a1e3858f550d0d527606290cca31719147fb49919322160c8c5499193222a42572c64515c9497692e8860a93715743895499949a449c524526fa9220ecc53f468b8fba49ba340c6810d16423c826926f90ea49ba340c6290d01525e1d88adca92b073c0e5809901952b963218ae4a92706c46d25491874e0e9454c51878c8a0ec48c38ff6a037193c80d548f9e02523677884cd1bf9522e31c9106a913193c7d8548788861452a25c3a315f112ee28b85150d3612ec25c80572895521617e8b00a90706140c18ffc8e6b0c041e546d98db21cd2a0cc6591f6140f67848da5037638d21e5c3cb030240f2429c49528311a1e3438852a9030e941b3547f895a187aa25d44b0c6551f6022803f08bd51ee24a845aa8f319bc22d518581ea052c8c25477911a3ec283cc74d029641e2a3ac6d925c951ce02280430bbd4b9632c92e4a8e301b4019529183124a42a37c56508b942be0b281249edf18e488782e704ce42bc43445d98cea3dbc2ec546d8e261f363e6886ca2630ea48984f958c9e0f5230fc70707420bfc367861f1f2a130a7a7c2ff0d4e3d3aa35c43b274951a63538707095a511a343c6290d0e0d9a7a7c4ad1e9d519e36a919a870f0e2c1c3830107393a667548e98a8cb17241f951db8a8a476a92bc69124ad518e21c875ca2f745ec49c54618872122aa2fc4932031517613b83c7070d516e180941a856b013402482b4a8b31a4c34c8700a8af40fc8874fdd9fba0d6a7a7c6cf1e9d17ee02a80570bf551560438230a8a7037c1744ea987b23aa2a28c0b72116079a3b3c08f01b2062c3b3544f81ee04528c2d18502614a4607b81532521135601c803d09a9513640387f107e5511e2da9446a17b00bc01890bca89709e413a80329f231c2c17f883d0d9e3e421b5c3a304d60daaa24c3a1227542be3db8286a14342bc85054478d96423aa06c303281951163ae9230a81b09bca065443808600fc152515983623642360c6c122b13b4e36d8ed28f971f2c3cb819ca883020c03e82f69aa337dc0ca8d509c5b097417b4d6f9c5a38cc0d88d6e9c5b06b40d48da29b3308748604d6d9b3238b40d88d6ca87f05948ee543d84e20c041c68388a24b0e3489254399ef650e27b1c6c11ec540f61c5862f207950ee34b8552a8733df41c454378daa145aa1ad1bf143150ce22384008bf31b4c2fc4da19b4206a47184f639ee63d8c2ec5431878e5052304c6b30c121762a17c057083200caa16c0ed279105060b18140a857014c02881cea8531a7c1bc8550a0430e2c35091f3030a4082a13cfff0461509618081810709508e041825302460cd2811cf7b20453d8e1068f62a8430ecc2c19024a83f1934866847b264e50764b7845aa033196c80c541b84ee0f1c1c55419a19a4c9c22e47d186960ac43df87d0a4c31a34930511d84de4472a0bc16102812c7e58f83a707422cc258fcb55075a2c7aa0ac2771fa9504e05f847ca26f060489b541181fa050281dc6c91e863dfc7fb862720751a1638888611efe3d0c352863522060dac34286271fed503e25e854aa81b08240fc44a5a18e1a6c319449f894a127a7b3c2e704ce3d9aa05c26b0e2240fc81d5409898621847bf83a70d9240ec3139106a80f193c13682ed05b60ce414e47e590c2189c3f24857a40e40fc42b512f85fa44ba850c2fd21414ee600c93b8a3c3185c8f052038b7a480a9f7c15327dd4fc622593f0a79f06bc9e74fd982a63f629b3c14d26cd43e621490f8a68705949a14005809e0012985c153261547de21f91f6a08b10fc822522f832a48ba923c5bd248d46e60ad91b887cf015c1f34fed8d923fb29cec42d27393dc60da8f70a6f303ec9bc53ab81f64eaa9bec59126f94e5e0a69396a543062c950413980ee04e2915c14d2455452e07e914a8d031894340528585fe4a129fec42d27f94fde21d93f6a7e705549f94f658ada3d9298bc155262d4eb606b93ac814f036c053532f81ae4cba999c0d726654cae21a932aa67f10f499f531982a24c62914c1532451475606991d4a473054491c5233848248ca8ebc44923ad4f862be91648657058c19553df88864f822e9c25b0ba546ce08e91b2a6c303949b0534584b24d128f4c16723d14e3612a938ca32708ec8c952eb83164baa912c1652449179631f85e4a7b315748ba519184ae464286fc6bf21bd21460a58850909b0944426482b808220aa4f1c47113c54c9e049932680170124005496f887a25ba966c0e525994abe22392ae8f871b5c3e15105887a44122f6c43d0bd93f260218fc8a4f3196c06282e29fdb0ee493c8feca50b09a41dc83669b33) (q (ReplayFast.packedGroup 6 0x1704aa6555b8c5a19d464685bb0b8201fc07682152ab555f64598fceaaf718b433a86f50ced4ac69588c0ea8e317042df807528e155e610a8323054130c661883dd186555de0d48bd284630954118557580f201d417b55738cd63322567c5bb163a2b3c628557198fa55c46264d678d361a3c22a8d66aae30a0c5db556f98a6325c1878bfeaadb1a5434787010cd21bfa36dc6db173955ae63285e3193555a602186310542083c0768088aacf312c2e48c84aacb339c2cd8ce2a0d316ec2e0804304ae41a410a55638b7a16fc2858420aac331242e48c6caabf16ec2ad8a54aabb1384aa947338e661c42aadcc5f05062f2a567cba303fa2b3aaacc0c30901555e5e5932705b955566308c9105062f32a2fc5bd0b7e517aaa9c4472795554607e9042aa9f16ec2e082952a9b095c10a554b8d2a1a3c37e5095977e30ec06c8153212955260069228a60304149804c83992e0f74641554783b207844e455458ad23d0422c942d08bd418e31786729e6f112c8314f2f9e5e165c79b4ddb822607f46ed4d37808200fc0218ddb032a34daaa1d1810e2d550629986faa5070c941b04f258da24a0a790c6170c3202226d7cdaf08da3c826dccf311e4a119c6dc53e780ae014c818c4b727cd1b5e326805700a240c2328c6510dae17ea28dd0190a3554fe220844b08f554f680c94c129e554eea078f810a9d54e630585f6a6bf010c9af553788822454285802f0839411e1339046a1831b241d690c0850f18e41d8918b05ce099c43b88730f6e1d4414381990e29526e32282e72639461e02980570a3945e63539186a1bb1b5492747cd8d5245e43e6949a9f2f437405b47418da21d047cb525f9ffa1adc35084bd0962497c01943cb83023df41e55451832a0234a28553587b63ba2a99c34304514ebe02b93aeaa6315b42a7552f83824842777ceef1bee133477e552d84d20ef4a95c6450ead54a63579178aa4f06546a55523834636a2a60c43f084119fe33f84c28c7f1b2c31f4681895a1b1c34054098d9a5302315c5b30c6a18ac38851c58d4a50228c6c3a70eaf1d5c8c6867f238946367fb867b0ead44be1d2912ea1c70e9c3134fef84b6085231fc63f1fdd1b061c6943d06021b048718f61287d1a2604a80328d0718d48c6467d8d121a0c33e9477874e1f9676b94770fca130a95ac6b70086010419a4497892e4ad2a11c24f28453c3e2cb8f0ea0bb18cc82e941eaa3737d42678eeca93f013483b416f82de28daa48c37f1ef5517e221841ea55707bc13f505b8946159422c50119d5e172473846db83c2296220dc65308361b6c0df8484813b40442a9851d0c66507c04e817b082a416a8d7c3ad1061458e1d89162a1ab18d438c46278e561ca431391aea05713346f747438d1a1d0c8155051a7d219da3f4c7e91ced40462a981bf21991a161d386849c97148475e4b678d92527a5b2d011221d2d76327863296b30604a1e4b53a92246625a6c64504d60ef446cc8d929fd2c8e29f86b50dfd2b7e95586029503546c5ae8a250c262d92512cadf150228940ec8b5c944b1d248378b5915be2a045918b670b0643445a985651e6e15745124b23a0de2d6456f8a81164616045a690c70d2e3e5a591d06f16b22b7c54090c7097e051c7258b22a02b026486a501388f63f8e22084209fc302640c34f8f8daa1c022ebc61126e23f8c2eb867120a21bf27bcc58520293c8e352910e95bf546c5ae861315bd391e35887451ef12b7e5b2945f15be2d9c3a08adf16ce548c5ac90131fc23e3c5a9911b218e159451281c1097a157472384251e6e13f47914adf9f162d4c353952316b21b1c2b28a250aba1d2479b857f230e2b7aa92c1f70615548e837945faa362d7256fd45f15bd54863e094a6aa3f1b2493a545fa8be2d32a8ec4af0a66145a7c2c0c51f0210547c2551b83c22892a8cc25103e60ae411755178da21ce283bc23b20ed545604680b4aa270a649fa55118a921a82a87c145027e1b54921550d888e011402880e720c1542e75e8de9099a3abaa84c3ab14e93b461ed8ed0a993199499a40f981f21314985514da29a07f4a648866aa0f158c7ad5095a12a4baa963d2c7000617d2a82c0f525e5540e576940b1709515ea2b883caa030a0417452a785e64a9a3d1c23b0f4552c634e94b0a9ff1a9ca4d5465886a519209cc06f02711cb6363872ca68b07c49a247b384821ecaa7ed49501ce073aa60c2ff29824012935c26b24d553ee2518676a9f3125423d54f784b60cba35ec6bd0e3953d60f982368c0f181c2ed54f3818a3e120dac0910369474e07a91d2a9af09ac1b35101a2021c4a36dc6db29ad53c617682dca9df1f3c34554ed8bfa121c33a54eb84de08baa74c2ed0ce936ee3278dba836b06d48e654e78c9a11fa963c151258d53963d28844a9c712ac2a954e187a20732a6fc3eb09dd537621d875ca9b709b432782ed05b51e8e0f587a3040553662b58f5aa9af106c28e472d8c8615fc39654d18c8a5342a4fc2ff0772527aa67c565299d535613682dca9a70a2431954d18c862ba2a67c4a30b554f1632293c4883312dc36d91510832144aa66c0b30b0a36a2a65c27105ed1cc634b8730a8ef3b5c883465b8cb651da8a8c5bd22a140a6814871ca9931f1c18854c784ba3f3aa62c30903060e128c0d18110cd10661818f7d08323e028a8c4b722a1) (ReplayFast.packedGroup 6 0x33e438d8ba323761814433884522861e9417d86028a47148c55d4b0f951e300466c8157157707948ce4a8f886a10ec66c46038c062aec9888c73099a2fd2301cc55262231b22e5c9790b7a088456795610e3e172c4218a8f14de178c21786950d361a3c37b84ed170e1d245768b9d19b214843a28b930c06146418688329087059494146038b7a2e943528b45159e55843aa90b9069e2e1c37b860315da210c4228c550ec61e940f5822716ca464a2e5c35d04422b3cab08a8f14de178c2de87550c5a097433985cb170e2d141a78b1b0e8a0bec5d287cd14b1172e2de8b450eaa18b412e86730e3e0d3c34d868f0b963fe45d285550c6a1a9437b835d09da2c6c0888d66959f16f42e0928a951f25e43a489790e8a16f42df8a8f087e125420f4a8f8eaa2a3c38f834f0c5a18c434e867508b60b9414c9513073638b4a0d838b11aa0e7c3994a8f8c5a129c4f686748ab3156451e8a5b0aae293a2acc559170615745cf45598ab615645c44a6f99aa172462b49798e3e1d5431686732a9e19c4077825d0d2a486c2dd8ff502d22cdc832471f8eaa1a54347871f0df60884318869d0b761d144bc816525a22a3c1b0823904ba094c7da829d07122b3c6568c5114de1aa42e48b431596515c5b14a8f92f24b4411087550b7a1704186835d046642e4537ccad18a231a421a85c92622539430249798e3e088434d868f09da25e45378a8e95db172455dcc5b099a2fca547c5bb170a4b7c65649798b7617044bc866f2322116a4bcc71f0b8216ec12c821525820d7c021869b0d1e13b43aa862d0c6219d415080ed14de25e425080888e3f1d5431686f70e3e112c338471f82d208843aa862d0b7a17042df868f0dee19c4339871f04ba03bc1199353269e01ac01993af135e20e663d85e319d908863aa8d0b0dee08822e5c71b1ff108863aa8d0b19be00f434d869d0b7616f42e0868f19fa10cc58782332366088463c807300f602141b0874920664a0c1918c0d09da317c0ab84cd170a2cc441c8b831712172c57681d9151e41dc55d945716aa514e0be941aa0ef0c8c62f830d009a0a04176907701be3232587c755198a1d541298c7904ba323412c8c5f19be33f4685862d0c6216f458794531ab630342668abb10720a0caab8aeca8a71a6c34784ed09ce0c9494ac71b07392c3e316875504ba19d412c8cfd19be1a6c318868f053e2c3c22a84e6961f1d545878d5b18192c3e140875504a631e4026825d191a08e4219803d0b7a055c266883928a508863aa8cdf19fa10cc01e85bd0b8208cc63c804d23662c3c140929528e240cc110836125060c341918c0d18be055c266907712ee03440444221809a10cc01e8755069e16ec2de814902ca05846068c2b099a2e145c38b31171220e4110834928a61ccaa38c62d0c6216f402894f122fd4aa631892ed0c5a022417a86752ad20a7294ac7550d361a3c94a84ec961f1d54587929582ca4a0c6624b0f8eaa17042dd821518be16f41198c7919fa337c34d868f181a13b42668b8512f225dc55d883903fa2bb4587835f01120bc4aad51b38eaa1d14685517f927a26bc111890a9a731a543478d38996332c463450338eaa33127fcc69b0d1e1bdc2734d6785f6550a6adc3252545333e2668c0c966f342c67085c918c105f60bc817d1ff929be65c8cad099a2ff23e4c3a112991d5637a87c90cda1d5437c85ac90732e1c1118b308f931d5437a862d29f51d5637a85bd0b82098411985fd0c5a18c42dd8755107226644cd8b99167e29bc5788f2106be4acc58b87c9158a2234176829d053e0b741cc88d126c12bc6316863105e20b74074867694df185c31687550c6216f42e0826104660b6c17180e710722cfc2dd8b99133626642fe808929b60d7c56287c9162d21060e1855290731bd437c8cff0b2a34223aac7550b7a170413082331ab61bd437c85bd0b8209841198841107220ec9548c7b055219b4648483b95b60eac5374839908220ec3aa886f107247f2437c6310d3a17042df890915b6242c1d08ae31ff20e2a420c6f519a61d5641d85bd0b82098411985fd073e0f441ea8755107318c413086f90dea20e41b0869b0d3a1a3c954866d108213b48d99283064e0a741c48d6702fa51c4ac148418dea1be4954844d04c21a6c3478451094e13ac0f0957c90731a6c3478165255213ac22884ec8eab16f45ce8af9167e20e432085e7044621043aa881518d20e34562483b966e20ec4858aed15f2242437a86f910de40cc5784b378dea1be459f893d12722cc44379033166d20ee66785bf0b764e2437a86f90b7a170413082330bfa0f4441d8c7b044626bc4d68b8710de2e4c819c52119fd21be37a86f925524adc0b0866d1e4221bc9e9483b8b7616f45ce8b99170620e42f382230d5645fc41d8c6d18e62e7c3a884c92065333e2de85c104c208cc6678d5b973a2be459f83a92529333e667835f0dea1be4130958725521134ac4893d1272356aac4c3a919a5561e667835f0dea1be4954890b121209842268d5b894e0222667c5bf0b764e2437a86f90b7a170413082330bfa1a5434783611ab6059441c92b718f6561c66792b115d9561e37c86f50b7e16ec9c492b11661333e2de8223170e2e4c1d48521199d20e658b8b9d15f220e459f5585a69e3e7aac1d55511ea23dc7905581832a062c5f8557f8b76))))) (q (q (q (ReplayFast.packedGroup 6 0x334462985c919991d56176839a872f0b941cb82ed15fa2bfc56983510e650796316869b0c622a9c0f28abb0eaa0f4c58d884105b92c6e11085c725391d562468aa703ca1d5455d49a5a64e55c20f2c221091a07946d583751905250e34e945286af0f1c102d547204d079619d848d0b962a9c4a1869d044224941cc8b0f168a08140f28357192e2c6c1e942058bfa088434a868f163a4b720f2c69d044224941cc8b45161e17f44d986950b761a3c1028c7d049a1c04aae9567190a10d44d28749233a07945cc4b1daaba1c02492d2b5124508161ee80df049608841028bf9163a326421a8b45124a54041cb4b4584421a743478b0f06692c7634a85fd0d1e1c0434e85bd088e554c95784c10a6635f41f381971936046c027842f2259081634a85fd04421a3c380955d0442326421a85bb07320e6c5878281189a4a3c4d28204963708840ad814d02a6076c64e8c1717f203f40e2891519422f64a798c9b08da28ca587c6310c5a3fa434d869d0b7a17042df8f9d065a0b7416d83d3018207140e19194928736cc18686310c5a2a9c7f482210b7a1704587805d12860b7411980831f720d446194943963230e41688942963301042e085bf013203fc0194b0f861a2a9c2e5848d0c5a18c42de8b0f1f3a0b6c110839906ea30c2587c30d0b961234110956f185a2b361ba8398957718b431882db0b8e3342553c33b13e608849368aa583c21d2457c471d954a16ec57e82210b8208644bc8ad28b971d1424685cb071e223411086950d3a16ec2e0868f0e3a1bf487986ff0c323fbc2e3833502ce47449a98af1153f0f4466949b38442552a4d6c1c5021d172e2e589a784421d1465245cb8b961d1466945cb8676172c1a88ad3140e0f1c0e98a748b97123444683948b8f16f42e0825504651236347833b19521c841108c950b8e0d44110848d0d3a18c41c48c950b9618b44919038891b1a743188389192a172c2de868f256a0cc4199817d1f3a12322e3c9a70b8e306c1108c950b9616ec2de85c107a6067c0e081c5186e4ba45ee8091109a035463480b50ee61e9c4d68b19163a2c1c8e186a518a2515c8c949ad8d3a16ec2e0868f256a0cc419991912aa1171e4d38221192a18c434e85bb0b7a1704347834318d208cc7ce82551f8a0cc46288cc5154e2c6458e8b070b8e515a4d3c22106a232522e5c05300aa172a4cbcc151856178c6104943985e30441a18c32891b452c2e5433b8b7a1704153823712860f4463582230442325c1a88b1b091a09ac2dd8ba10686307419d869d0d1e535c3ef87b7132e2e944468acd05ce18dc14281fb066a1d147f292e6932f16f42e082a7046e250c1e88c6b0b76088c5d0940b091925e61a881fd1899250e6d585bd0b820a9c11b894318d60dd46344943854e16f48bf8223135a05f454f81d314b11d561ba8daa8db7366c03693c88b97306c1a18c68891b2a041118ae284431d54110848d0db6172c29f8ff49073021404383608db71d2424645cbaaa63fd2246c48d04421d5434a868f0b96111c3a286fa8b9712341108745128512362468b9f0a47078452d44d188c217b2246c7550c5a123426886f70ce11346110848d088e148c02287550c5a129c83086f70ce512363aa8ff50a462b3c3aa84d12172088431685bb0b7a172c21e85ed12de118426084950cea0974301848d0db6139422b885b18b231c45e18c05009a03640ca815b245e29540fe8f688db7097434d868f08ba13ac0758fce891b011462d8c7319de00ec02680e1091a052497a808909ca4802301c603087610e46774603a34a33f22e5c5cb0b7a1b6a2e5c52309a2088456787550d3618c434791a30b9610b430188390e3e19bc22293cb09d6114c253829f1f9e0d740ad89791f6a0e749774979809e42e44cb85e31796317c4bc8c8c932f31246318bb312f3037c1418f68907310b40278acf0eaa134485c815b0b3a03844cb90708c072b3c3aa822108a2180c38fccf50bc631c2301c59d0aaa10b40278acf0eaa134485c822107d616ec5cc86350d4a449c43490ab0b9a178c4cb84571766037483584908b972b3c3aa84d1217208846758c6f18ae10ec026803b0b964f2c2228ce30c06115c5e080dd20e5180e2ac8ce68b97134462b82210eaa0d3c316869b0c6216ec34785cb04ba0d7433a8c8708a2114c275829f178204441418acb154e2ab435282fb23021c422e5c4d118ae00ec3aa8ceb0876148c56790b9044213045678c6f009a172c2228ce302b6167407090748b971a6c34785691e8213ac6cd8fcf094e1172291cacf0eaa1a5434d85bd00a6015c4d7899b0a461bdc28c86d71312258c2b98e6e8a4720e468544d189a24b041918cc889a31d2412c86f70b8216ec10a888d25820c8c96881fb04420fac56787550c5a16f41af84d10a46172c4d98ba5168e2e7c9548445087a19d48d182ed15fe088c638859318ed172e31a86a5279a449a291c88d0d361a3c2aa84eb0ab113462e085bb04b20854960832304422b3c3aa85bd134e2e84954843d19623312110c71f04420c8c96042218e3e1d541a7862d0b76172c5a1822102220c944218b1904ba0bec33987450e922e8c5cc955f0d5251b4189422192f21bdc4bc85bb0b962d0c2de8ba1134a2b3c3aa90b925ba1c7c110869b0d1e13b45c2874917322a3c5878523174e301c26884cf098e) (ReplayFast.packedGroup 6 0xf9c37c8cdf085e335420f842108ea13cc66e8bdf037621421f3c4270d2a1a742de868f19b210b495b83e691bf237c66b48dd91ba307c0a580f50f0e23dc0d68cdc91ef04cc2e68cdc91bf10dc96d86f919b123766708c6d11ba321411e804d00721bd466f886f02a6037c3ac48dd99c231b402680390dea237466f86f7048233640ab875901c219bc66b484181c2079a2e6c4f30b7a16fc27b84fd19b23f8c66a4225809a09043ac409f98022104636869d0b7a1a3c1a7809f0666088c62a8335061e280a04fc1590b9a027c47b823f009a16ec2e082252322470c5df830d006e3f72112c04d18aa4b740f590ea813f23dc1128041047e013431885bb0b820d0c19f8c1f199a014c07e914b1ffa067c0e281c1013e2f7c61d919102b2237c98392dd227923de670866b0cde4b6a46fc0d501b22f7c5df81c5058a024c06880c6844b0d3c19982250686307c6008c5503d61a3c0aa92d5047e013434a85cd19c223743a78763044e19ac66f85e319aa237c220870091bf16f42df84212ac613cc66c8cdd0b2a4e9246ec86f0cd6337a437c427151e10bc41dd56319a90cce34e868f2a9e0ccc8e142259802055411f8c5503d60c3c11287630faa0d6a3aac0f52131173606f85cd19091c7614d93268b9b035406c8405995a2f7c5df8383812602ba171d2d125823004186819505bf054c08a422997be034c0508049033e004c16f83830382307c66e80f5029a30041ab87730f5e08a41718c6c86af02342de85bf26664dcc66b846108da4f4466a4229806e08a41ab8c9884531e2434a869d0b7a1a3c11f834304521d7409b842709e610141f3c3e719a90e0e0798c3b01ee03ec6008c1f0082014c8214357a66e32b2171cacf10824ae464c42df8c5a18c41ab82e310820b7a1abcbdf199a0d5c04680d3033e0e0c3b987af002616f42e0823718da173460f80fb01ea0d2461d8c01044a08fc11d8c99105631522e6cbdf199a0d5c07980a100a6173461d904301ee010460045cd80a6333434a862d0e7207942e683ad11f117360be83a70b970eb456a43578b7a170415382af06ad0e0e2de85c1016a4cc41538357846e31b219dd305192908860d081a317a1079619d81e506ae08842e389b30e920eacaa38a98844307941cf862d0c6217341ab883b05c60e0c2e5833b04421a741d5848d11ba29d41c583512602305c1a48c64870718b4318805100aa0b8a1abc1e506760e0c2e5835704420e845838351073232521c1c5cd03ca0e7c43785cb06ae18c434e8383072e1f6c1ce45cd86760ea40f245cb867607941d485cb03ca0e7c437883a8b9707941cf862d0c6216f42e58f9d05b60bb4abf45cb84421a7419d81e5073e18b4318868f066a172c89283a1129e0bb416f8b191b55172e110869d0d1e0cd4198835703ca0e7c31686310b96015442082df16320e2c1cd45cb84421a74347833506620d5c0f2839f0c5a18c416d82e300a21d52246c3ab07422a0a1abc357067607944d3833f07ae31ec4208c9086af223419d81e5073e088434e85bb0b7a0d5c24685cb256a0e3c5408b6315660eac1d48a8315c6173438e954f161d1c7631885bd0e3a21043359279194655ac2f6928e8e3b18b431889a505bd172e44685cb067607941d4871c8b970d5c19d81e504421a742e58925160e0e5ca8445cb8b8222342dd821906ae172c318869d03ca0e7c1c5833b04420eac46f897911ee298c47a817c91bf16ec4d183971539172e19d82210b762d8c4bc8ab2891b0cec0f2839f044218c434e85bb0b820e0c5b18ab307522b8c246821912f22c1a246c62d0c621a7434794b1066255fc16d435783ca0e8419dc5cb03ca0e7c3168631091a21041ab8adb05c624f411082ed155a55fc46f85bb1686088434e868f06620cea46fd57f0d3a1a3c552869d0eab2c6485b839a8b97123411085cb0cd632942e6c3d903c9172e2e5848d111a55fc55681e5073e18b4318884106ae2b6c171893d0b762d0c110869d0d1e317c0fe8d0b198a2c0c38d83351a0628649938b191796064c62245cb84421a5434785fd0e8a1bf2246c22103ca12341ec8c7c891b0f6c0f24357927224f40f2839f0c621a748fe83af071605f453e41e584420d5c9368357199207942e58b4703ca17342468b3e8b9b0d5c34790d88b970d5c11086950d1e1bf41ab866d0bfa16ec0f28b430d4a18d4aa78841126e24ec1108cd3194a318463d871119ee09140f5886921561734218815901c21d6c3d88225054e0f441ba8a19188e062c7b78bcd05322ab2246c1e114310d5e0f28a1903c207943a48b3e867742ec58141e583ca0d5c19d8a9e83cb12342e5833b0eaa079219dc35703ca12342e5833b1286237c57c81e113e5237e0358397154e266c0ec88de954f0bb44208af10d2a1a3c11086fd0dfe553c34e91e102ce2a9619a839c928707941ab848d04421a542dd85bf0d1e1bf437f8b230cda097c30b85452712249e4f6845b269e02ba1abc74906ad21062de85c104a208ca1cbc94300aa2a921abc33b03ca0e5c42082210d3a16f42e082ef04662a9c1ab8351124e24944a1820486af0cec1cb884104420d5c64b4aa784421a7495a8205154b18b431883c720ce250a420caa513e50e5e24681e52a9e172c19d82210d2a1a742dd868f0cd61c041cb83352aba1d5424681e52a9e0cec2dd8afd07a2)) (q (ReplayFast.packedGroup 6 0xec5f949a799fa4c0c67549a5985610bc61049538d361a3c2b484ea929f09847e7494388ea17b249ec3b903c924de0a591d2924b18b424048df8d2a1a3c38048dd82965412445c4fd239921be058862d0b7a12042f6483b8d36002422b854a86af0ef40f2409f813e33cc2338ce885d3451c17484f509ee3082174cce509fa3092114c053020a1a2210fc69b1fcd027e235846d19c5002634d80090a95004e3b880a2801308a40048c010b7a16fc6d98c3b26ae33640098427086e10b466b8cd50936107a009c229002620ec66b4013801230046d98c3b26ae33642e68bdf01fe0ba4114858d090e337404f8013043e307c02992e71b3613045df8527211a0d5a10fc009180217345ef8cdd08d6004c31684870902336407f809f01aa1a5434d85bd0b7e04ac28b842512a633549ce80490b7a170440b881d0ede1e1479e8137026608e40068233016a087c636483b8b4a3382174c00905d23002414c6950d36014c02b85188faf0a7c1ce45c781fa3ff2278c4df1ab508a634d82290a950f9e2c88199029a079a114ccdd001230041148dab26ae165466c422999ba08a41f38cd90b8e0024600869b0aa611545df85cd09e22f7a2e6c0511631171e27984f5080a3352278ccdd0b7a16fc27893d316de10942368cd489e3337423081b106ae20a42c344058b7a16fca6043e780123004171c69b07cd08a634d8553080a335c66e80091802010407f935719b2056c04f82e3102e1dbc3c2822900a64c047fe8bdf01164cca114ccdd0026002460080ff0d2a1a6c60f851704524af2202ccd719ba0024600869b0b2633641f3d3570aa508a64be8a910d122c641148bbe85d305340ad8c1f25fa3362171ccd719ba002460084370a5a173404f80fd183d027e66e80091802010431685bd0b7e13cc2e684f5183e33540299411084a55647fe40138012300402081ad0362307c5ef8053260100261718c992572004c004809f032a2efa04fc013001224f4961401385c632640888249048a32141998c5480130ba41718c9902aa002460f80f5013e2efc1f38115080a004a1f3c2e3193216ec2e0830d061e3154656829b0431027e0048c1f01ea012c1748cd705c632640aa85bb0b8203740098115061a0c3c62a92b304324b6c1408f68802703d40258cd705c632640aa80390b7a16fc3bc877f0f0a3cf421392db0856335421084f3026a0d0c2e38c6c80130ba466b82e319320554088803900a613c441d87d70efe03840048bdf00921d643d283e718aa0c3c98b8115187603cc00981ff0d122efc1418c85013e0d6a344c5c10b7e00fc34443e785d2335c070803909e20b8c64c815500122f7c024875920fe20ec3bf8053022218b42dd85c10b7e010c19983e7061a0454079800d01ee00cc61d8095177e028c1408fef0ce90f9e1718111066632140248c9902aa00e42dd85c106720864636828123c900261748cd701c220ec3bf84f100a60b8c64c8155007216ec2e0886f190a002462a8043260230ec07b8115061a0ce49598219195a31b466f8281053608945df907f07cd002641d877f10de32141748cd701c213c402982e31932055401c830f262e045461d800900264c043ac803f0f4a2efc14181fe90df014c1718c9902aa04441998c55061e4c5c08a8c3b01e62494980483b85d2101441d484b84a20b04425483b80720ba466b84f105c632640aa8f3d009a31b41718c990b7620ec19c8c55061e222a41dc1110d3a16f43478f9d066913c62138437085620ec66c43e7811e036c05142e985c632641ee88de85c7237483f82e910de32144a180df129e054c1f387a50ef60f6c6668cad06ea0b8c9e490c90502223462a8399061a13c4009811485c70f9c4378c85195a0f6c666837501be250c0a988dd0ef641fc3188bbf126e028c8f3800d061a0b8c14f839492f3092c9aa494f81da03a45df8bdf126e0234051494385d206540cb8bbf08aa336a49ed5131959249603b81bf027d23de162932890df21bc17443e798760f9c5df82e911ba41fc975893711bf3214437c66f19c10f9e61d80f7124a0ba446e877b2586054c08a830d258231541f388df0486091c642866d19bd0f9e17485bd0b7e109c03183e70df2337c437842f183e23dc66a878b083e1dd42308475265a2f7a1f3c0ed007e336454783e7085a337c0b08cd504c23eb2492c04d1249237e1748c3b01ee23743bd92c302a6045418688df190a0974336866f1a7124965678c6c91bf00e40a980df0eba1e7461d92c319ba069c0f3859512790ba608880390d361a742e085bf159e31b40268405124a321411e815307b6333417482a705562f7c028894311be00fc0728093006626b406348df92862b3c6368925190a08f402688df00722efc49b9094928724946428acf18da00e40268405047a054c66b83db199a0ba41558bdf054e070c8728461237224f666c86f719c10ba646f875d0ee60ba4140893719c232b45df932717be4fac61d837508b224ee38d839a926f16ec2e082810506470462a4925924a2f7c49b8bbf11ba41fc0ca93b6926f24945ef825d159e31b4202804d11be00e42dd85c1232203ac62a823b195a0a64a8982f718760a9c048815303461d743b980b485bf03dc16f4925924a116a202ccd701c6035c06e8405190924961c18cac91bb2b3c46e48f7983e16f42df842711be) (q (ReplayFast.packedGroup 6 0x554c2608447008a10bc23f88dd0eb24bcc3bd800d023602941868bad2386014c5d8906127e62eda23fc009000a4abc087845d01de111c022824d048e090423f8bb726da2eca23fc009000a4abc087845d0cda2a9c9db80a9050255fc85c884b17a90cee0048005255e5574087845d0cda2a9caa984c118122f1c681877702a60364673804f085e0cec9db80a501522f9c006828110964bccabf90b88677002400292af2aba043c22e866d1a061ddc673842f178e0364604815300721da483f9355044a09345788c9e8443043c0048005255e554c260822106762f1c06c877719ce157c23f8c428eef002400292af021e2f1c22e8aa7088e16f42f689432ac611845f38d01184e06ec8ea455f80120014957810f06762f1c06c845d0cda340c110815300722a9c217855f17ce4edc3b4907f26aa08941268c75159e327a2afc009000a4abc087845d0cda0cec6818bc70442554c260804500a2212c9808c75219e309a268c0d908ff489c8b98b1a867716440048005255e043c22e866f1a1108860048005255e557460485911815043e0878009000a4abc5a2800908a6043c58e8004821f0ceca89800908a62a9c00292af2aba554c260810f01c233c46028c3f244e1e0c3f1855e821f0ceca89800908a62a9c002955d044230145f8810f179e068c23f87770ede20343cc81e700ca122c4378467180511fe0d18009000a55742de8a9d23561344601410f8b8216ec8c88009000a55741108bf308a6301419d9513135a2a9c22380450d361a740288093109654347fe8bf517f2043c026823b02b2558c601842b2889088619d951301d600242298aa7000a554c26084472aba0114316869b0d3a088402880931ffa03cc0878fd92ac6067c23d80c884430ceca8980eb0b8216ec8c8800908a62a9c00295530982111c02289b320c2088457e8aff182217042dd919100120014aae80eb008a111c830833b2a2630b42298c3f0d3a1a3c19a862d0b7a058cab1808908fe097c1288c2f187a31142338b0895ff03dc0d18fd895fb054c00480052aa613042238bd917a62f8c5ea8bd1048a558c5f0804f08562bfa110c009000a554c260812b044126ce0a98009000a554c260805300ae2d1c4d9822181ea3f641109576936730845e88c11085626ca19dc0eb0b8216ec8c8800908a62a9c0028447008a2bf419d950d20c2298c0298b23183600240029553098203d47ec81a917b92d1e5318009000a554c26092af19e22f8c61181a926cd2c8e02b8055008e014c5318009000a4abcab28cb500120014aa984c1255e166c2158c5d184e31d411d88dc8677002400292af06762c8c5a2c59b0b2e34025a1c42b1e792c8e00480050676114c58ed2af19e216446794a03885e3cf219dc00908a60cec0708cb486770024002955309822bf455381530b8216ec8c8955d25c6046c3bd877d08a616f419d884d196a55cc6628009000a55744d68439044a280c9188bd695fb0024002955d17f92a9e0048005255e557494f8aa72a262ff40048005255e065c65e4aa780120014957955d154d00160048d8d0b7616fc0028569271115be2dd85c12596464485c4005800a15bc1208afd11bd2c6631885bb0b82312cabc92c095fb2b3c9658af1959e42e4aa78c688adf001446f856f25820c8c6624ab381ce23da301cacf259515be56790b8800b237c0048d8d08a2180c0028cef0ade139422b8165178a477462093ab25ce30922b7c0050ade339446f8aad15e200246c6845119de038467e860325ea301c01c93550eb21e743b488070ef6115c2458bc508c22c722b7caf100123634228800519de038446f834f0c0616ec2de85ed12de1184272856f08ae4bd4603848b178a2acc0ca8807113e1d72002caf100091c7e3ac907f163500160048d8d08a21c7c6c6800908a2180c46f8b19000a2ab40ad834f16862d145598b230eb201a483f880d16362bf46018c3d09ca50fa57ec451168e13940b2849115f92d1e602846518152c8e556815b069e2acc034880d16452d1622b80089687363400484510c06237c58c800508c22ab40ad80390eb201a43ae907f0ef620343ce8b1d08ae2c8e004845117862f049a68bc8963b363400486950d1e065405481e7014a4edc140819f01160034914811509820c349e580810df6032494a8bdc800b2ab40ad834f00121144022800509824f2c039808508ae4b5c559875900d241fc406848b19c62f0c58d8afd187e065405293b71f362f8c27c930118452c6e0c5937e956700e401d803715662eaa556cacf14e900160ad800908a2001458d8aad0916201c40d852e955b00242288aad19c52bfe0c48afe96370024228871f88ae4b5a002c15b0a4e205c3fc800501c2037c5318ce31912103c425871e800b149c40e8a9f000a338a58cc0091b1a11442dd85bd0bda3e944b7846109e6130427284570ade2bc496b815b0a4e2a7c4108bc3180a00dc0ca889f00d12bfe07b92f295fb30148ee8c3e95e300246c6845119f52b561ee8bb6957709848174ab397624b445db4aad89ea33ca4d9c1a313652a9e5538c4303123022553c18d032e2fc2552cc37031a32f22e3c0530b8d2a7e21b848b20da149a54ec1a327592a3e06f80d917692a0e0ad814d184929d6027804d18dd298e07092fe940716f42e0875921720cec42692e89367119c3d049ad8072) (ReplayFast.packedGroup 6 0x11fe065802b0052026c7e59455083d0e2e0248d79009a389461482d5859a0b521abc03700924b1219dc4d909c61a8204ec6b50d660d5c50f838b14363db4514833b1442225444986910d1e1a343268e95150211fc2be809d13790d5e19d8a210b8e14841ab45c79eda28a4363833b144215d41c58a1b0c9a1ac435a86b308fe289c50e8a23150212b486a910d2a7111fe7b68a290676288435886b50d66289c50e8a23206e1f0486a438b867628847b68a290af2190c35886b50d66289c50e8a2321aa21847a1872507071b2450443578d6a287219dc6b70d620e641ab8a1b09361acc51186b1144e1d0c514871110c23d0c3a486b5143a3c2419d8a1f0b061b1c4de94a72032278a19dc6b70d221a3419d43578d66288c35b86b1144e1d0c514871110c23d0c3a486b5143a1a443468ffb143e0cee29b85130a2e3c047a4805d29190886012812083af00141f592b080c700141f585c92ac24a3c1a18c1280b300141f5845a800f018c00280d901aa001c11092d7175219b44258bcb17660cec5e083e10bc601645d681d7175e03ec0d08357081a488495e435786762f0427e8bc883af001419d8bc107c217345d58bc9035a13f49c7885080b30364110800725ae19b45e580d51752212c5d9833b1782178c0eb8051260201620ebc0050b7616f402181d7133d016611080d900b22eea0ebc5c91761016602c80410b8e088406c800701aa2ea44258bb325ae19b45e5833b1782178c00285bb0b7a553c5d885c906ae07140eb8a9a86af2ebc34a862d0c621a742dd85bd177a0e2c0d28a811536030439c835715f5016606c8221175e001c06a8ba910962ecc96b866d17960cec5e085e301a2001434a862d0c621a742dd85bd1776553c5d885c900b2043c5de838b15021ce449e8b4080b3088406c800701aa2ea44258bb3176207ac00292d7175603dc0c4833b17820f8402c803d004e022c1c18bbd034a4ee21c1c0050cda2f2c5d885c917561a742dd868f038a43bc5e48bb7066a069c1878a728443001c070822114c60e0c65a405f80c6018441286008013017c0318008867711d410b422188aa363210fc00507d629bc2f19560842f16f42df93d0821f071416280c68013002409940a987c21022004c78b0ffa1022003c0df01c22a3c644821f08aa322a002c009000e00145478453044100160038009000a4abc0548d7d0dee3412054c009000a5574957883b253e0cec0878153000e554c26085bb0b82164423f877704721dac05487690efa046c1868d09042e1bcc85c8acf25491dae11c824b049a091c58c8c7c88ff0024002955d255e20ec94f847f0f0e11740879553098216f443788f701ea47c40d4877f257a1dac27993b71f4a2f0247bc009000a111c674956318511dde19d859100120014aae92af10764a7c23f810f02a600e40278759085e34243798d0681530014087833b0eee164400385bb0b8202a41408d070de63fbcaaa4777979a1bcc5e5447f80120014aa984c1021e1dec913833b255e157c8f8847f08a61ddc1148c230b36309a3bbc33b001200149578c3f0b36310a23fc33b001200149578bc70b222f2219dc10f02a600e40038009000a4abcaae9553098211fc2298a8f253e1ddc19d88f70f361e742af8bb512f22f0247bc009000a5574957847f08a64a7c0038a8f021e054caa984c103ce067c4d2877b0abe045c8f888f701e643bc5d649a5821e054c004800508fe114c0038a8f06761ddc2fe8039134a2b3c9658aad0eb210bc37b8cec934b043c0a98009000a5574957847f08a64a7c0038a8f03ce067c3bb80392aa613042de88f709a214cc6188fa522da4aec4d2824d07ba1d642178c86934b043c0038009000a554c2608c7d1936305c125842f245523de0038ad517691dde00280070eee23dc4a1c6f324d923de3bb800725391dde00286f90dee342a2afd07f0ef65524052447f8c5a001c33a8007000a18b437986768443001c07080df1911043e00480052aba001c5fb83dd17f21bdc607400780120014957955d088e0114087845d01de19b40038c0d0676300c110824d04822fe49b68bf48443001c00480052aba08845fc8159021e2eac06c8037255e11743368c0d01de2a9c9aa876907b24edc58d8bff179e23dc5f84221821e0024002955d000e2eac06c8037088e4abc22e866d181a03bc55380452a1a41845e78053008e015c9db8bef18061da40a69208800f08840048005255e5574087845d0cda554c34e85bd0d1e001c06c80d517962ea44a1884b2a1a2f045d98333066a2edc2f18bb1061e14fc589400782a600240028447255e5574087845d0cda03bc55395530982011400387690efa046c8f8830d238611fc9528c2b00a6418223fcaa700120014aa984c1000e1da43be833b02a6046c18691c3255e00e4087845d0cde33b4630824726a90cee00480052aa616f42998fa4800f002400292af021e11742de87770abe001c5e084950bd9001e3bb855f08fe054c19d8009000a111c957810f08ba19b455395530982011426893b7014a022c003800d25e621bc9be89a500a6558c7fe8105187926962de89a512862f42437c00917d216f44a18ce88eef0cec0048005255e043c22e866d154e554c2608045179613449db8c4517d601449808d0726fa30aa2afc04f02a600e40048005255e043c22e80ef154e)))) (q (q (ReplayFast.packedGroup 6 0x1edc7b388e909c61d142f388a28bd3177c3228021127a23cc2f4826b1fda24d22f4c5df0c8a008401f8043129609c43b5829f12420b944bb45e780820f7469b830f1bd1177e1f88021127a241a2e3c3bd0c6d00862e386270d5a196401088f507e20ec447f402187e2010c02280210c3618d430385df11fe25b42ed85f30bfa25cc80188772092179c49645df8d5200fc022947b00ee01d403c807b0bbe1aec4ae898d0af21cac439875112d21c4a010c02111ea244a010c6a9004217a443987510e2e1554a3e4021807e0114a3d83f100821b1c3628021261e23fc4b988570b7a19247e089408043008403d841d13061ae632495388d5b189c2e38043008a488c386803f0cb21ab4a21947900d51ab635b838d0d5a188c30d8635128e3fb449746ad87e2227447f896d106a250232cc65911cd18de135952a8c4f171c31386370502196602295448c6f1adca39896d0d4a0fc447f82e707621f643998941069e0c0495a46278b8e0fc486888ff12261914173931d1259181e48985df122d17a61f8803f008a462c7fb864328f623f22e3c5c70d4e13041f888f9076201e400f822f008a42c41e4892f126218d442a870e8b8f171c2f445f38086011430345e98d4e0fc403c801f045e0f2448280452162432c48045c7a01221cc3a8947d0aaa45822b5c2232181131e702859d1c1112d6285854687e31f6c26384b507e2171c35586a70ad61f044ac88e88ad712d432c87770d6e0fc4260807700f6530c321863d11d215ac4ae899f0e8a182c3698e951db2151c37d45c7898e17a417c84b5060224f42e383f10cb224d44a58b2529861a04321863d130a258474a89aa8bd3196426385c7096a1adc2f483ad07e217cc45689591126530c17f863d0d0222a48a8889a8be7131c2e3893d00d61d240f089928bd324f449a45c7a21e21842e385e90be624a4a528ddc8be73dfc7a1865900ee00741d38849263e189c0b681a70c863d2c45f892b028603140e445e9896a0fc432c82f9060224a41d3903e8b8f18e425a86590d920eb4a2b948b0bd2190c2e385f30602289474a893e8be71adc01f804522a251ec4af45c78cb21b241d6910f10c23d0c39487230d72171a263c4b50cb2238c49e88f307e21a9c5b388e506022204a5281d3116912d626384b50fb624f447945c39e8a1caa25ad47d0aaa131c25a912710ce1f3c32c87db11c2238c1d690c11bc6087447744c7896a170c2f981fd07e21aac2d9807700f20d84263888e8be707f414083f10082010c6ed87451ba9131e1f886590e12010402180450d920d443a38dd3098e39ca2e1c5c3127a24822e1c4b50c6e0fc43558659007e011448686c9075a441c321947b122112d602284b52162245a25ac8dd096a15ac25a893d134115ae27188e8896b01148588965125d0fc61f886ad0b8615ac25a45c380863d7c49744b58d5a0114020930f07e21964391807700ea00fc03c807b0d92237447485c312fe51ec4ae85f300d6190c3a4898b096a25a62ad88a292cb19641d686391eba1aa443385e90f9e267c4aad0c112a308741e448e9808a42c44d048dd808a42c447448c780962372356c3f1008a42c44b643f1918e0fc435d861312d1106e369860b0df50fc647a8659125a0fc420d895087e324b4463887510e61f1c7aa86ad11ce0fc44b289408d5b1ab479189748d5b20f44aa81fd05f61ab48de43f187e225a6388897492cb20f43ed88e692a346bc32c48c78cb221847a1897921a224b48d7841b92d215e42ba857d12a2259446384b71e96060420d894112e60ee480149798d7621847a18659125a1b2493a86590c76190c31e895112e60f243058749093619e4160848091df0f244774955922625044aa8d3c91d31f6c4744977a63a24d249ec03f008a24f24aac913071e250249ec56d08bd1afe2bc864324fd177e02180450d7e177a393c5b321211aee2b187268cb323d432c456b8082011435d84b10ad613ba44ec0450082227247ac04500821ad444ec4b10ad213ba35ec1d903a6227232cc6590d792336353947e8cb3196479288cd0da2227497281d910f9233632c8f250da24b94437c1e103a6233235ec6bd1162184c3e4c1e113311af645886bd12ee26c42ae892322c2219c3e386af22f51af635e87491332078445846bd927225dc4aa86bd13621a9c2e189a30c6a24f447a876b129a1f2417f910310de010401f8e0d1abe063c458493d8d4e24e4a2b894d060224f24aac9550ada26c24acc38f1a7925562aa893912ee170c4d1912710c23dfc4aa8301129a1f24a248f4f02da3d2c4c3495592721adc0f2893d129a1f247a790dd130d24f6a5288f79cd622c2437c55d116120ee68b818b1b951f064a384e312951dde49784e312690fc61c883f08ed70e3469e47438e8a40a235cc03f008a51ec2ba857f20b625622f9d0650afe25722e3c987007e0114a3d89550af2416c4bd45c38d6651ca271c6b928e50fc613692ec824b021c04283f107e613042e1929902490e2e1f0806921f2200c26091df0811005e2e4801728c90b560248d79009a389461482d5009235e41c580e901ce01fc0268e25243e08d42f985f10ce90e2e0248d79009a389490f8c29071611fc98d81f3045e487c0268e2509c617c40248d79071611fc23c847504a219d2271d21f009a38941c580491af211fc61494f52635) (ReplayFast.packedGroup 6 0x1d0205cc46b0171240e12b833091db1acc37e45fb8d62182c78692970bf6420437d844b02d20112453c5951d7917be2f78f9c87fb0ff408e803290d700dc01d803d0072376468984571bad20de36e88f49027184433847978da21bfa360c095030d174612c836087830f04482419d833a26a42e88613131d17460f088a689ab1934a7c419d8ba223b431c88a7006e1b04261886b0f2e219c408803912fe06740b68f4112e2538c26a46c18d4e43444b845d1914e17440f0898e8ba320dc54085d1133a1b0448e86a9114e41bc868898112e253fc2ae84ad1026135241bc983120620dc48e85d1133a08461088042906f00ec01c86a926420bf495f45d18c6a1c4441b85d0930700f4002948892ff15544bf901f12e1174601d803d0d4a17424bfc55d114d25ee11a8237010e00c420f401b80362c3a4bcc01b1e6d0e5e00d839682fb006c0be497780363c824bac01b24bd25ce00d93ae92db006c8114969803654ea4b2c01b20b9258600d949092bf006c7c24419803610624aec01b2871256600d8f808977006c25d494d803650ba4a5c01b1ec5140e00d8502893f006c24f4947803640824a0c01b226d24fe00d925a927b006c9ed49398036418249ac01b222d24ce00d8f7a9263006c7cc492f8036414a496c01b224524ae00d91209253006c8a9492380363e4a490c01b2071245e00d90829227006c749434780360d1a259c01b0965244600d8ffc921b006c79d490980363eea483c01b1f7d00ce00d80328113006c0444905844623f2480cd57050639e2325c64b1f2923fe34d94df000923f631f8ff10e590f16153819f214e0f1247cc01b0896413a47bc14f0261226e027889a808310dc02045d78bae47aa007c243001d157e06c855e802f091c00b48f582ce48321f3c0d907cd23ce57680048c571c1c31548ef8076527a474c6a92299239e35b94228973557425c48e58c6a4712246c3ad091904560a58114909306cc424465981d21962054c42901510b7e0c482de803f110400f410f81ce043a471c0d32a29238635b911491bb1adc89443318d6e0cc216ac04b05a9174e35b85d2917f05940b387028f6710bc3d948b98d6e3d421e2c3c5299922d61ee8ea891630eb481d48ad807a43e2454c3e323ed228e999859721161aea08ac0f50229227614b93f4913703845a148978376052c07a84fd0e6a4b22020c5930081224e1ec8eca911f1d447aa82fd240e188c1b348858daa45aa440c6c728ed21f600d9483206921be81b9165126521760d18d7690af12bc29991328a3312dc02b80530a661b5428c48559c7e119c720484980a2014c0d781ab1af120d675883dd1da9175e00d864f1f3a1b4c3058dbb24d23f2435b85d68fb3059c26f87d90fb71b542a347d982ce483a3e9c39b073a0de419ac6b706691f260c493168f8302440d393be8f77422429647778dd61b7c921476b879216f478692972a321cf2306c60d1a5d032606680c901362d72053c4fd26f1003e14180a7001e080219dc1670676483230ac44712de0f8c9a3850b1e9218547ff933c8e3f00dc38f4741834204ca39ac7750ffa02dc00884088e5703d498c471787c210a41fa470f84b20c9c94c92248d7b10c401e80e102b21d6235dc1b103cd1ab6229845509d1196623a80c8897313840b384470a8e1bc437286f927524d0c91284b90a5118de08281c11045189e25786d52159181e06c8b1a8be710c421c8f1c89b3059c26c920c8bd3006ca41924e8bcf026457045df8daa1ad4aa044e384d252021f8cdfd032a355a1f7c3dd1da10ac607491fe815709cc055829e80f72a6453c83b914fd01e60e090f080ef00ec8bb407582a204ca035c01b0112418412f86fc808b006c0778f9920c21bf2021c61123c501060ab84f7037614b484e8850807f006c02990a28043035c23380b8803f142c48a802f084100761a092f880373db4010801f0d6e01dc03a807900f651cc8328045003600844a683f11212502c49c401b8042006c458801d21861f2200ec02111ee006e1e5801b003e1adc02080431eee0e341f8807700ea01e403d801d110a0b9c440401d8036007c35b804100863ddc1c681d307e222e417388b4803701ac1f787410036007c1f886b70082010c7bb838d2aea00fc0e988b9117e0ea400e8d151a820dd4158401d832a062c6f383751b91006e03b801d027e007c03a86b70082010c7bb801b07e2031c1c6957500f201ec442888f10fa225c1d480b31b2235ac1ba81a11afd0fbe035886f0d7a21f2035c735003d011649e80210089007e49e801f004201ac491404580d626c200fc045216200841f8807700ea007c03c807b045e0d841e483ef09c624e43e9906489c724f403543ef87e224f4010890900d71cfc03542b587425022158c195031234b208dc2230c7d00d617e91c6804300842ef84e3076217a4133864505ce179ca5388770f7e0ac42f982b5208e0a041f89575008200fc01a8043008a1d147388de91d5e351442e824501a602340aa8195014a1da43be87a70eba046c1f793108be708741e489ab044624d22f3c0210d9224d436286c90bd20a041f8874524e224c2271c5e90bbe0b9c1d886450042179c36285f309c60a041f8957500861d149388e7103fa267a2f9c9ab11d20f247b3821d0f6a1eec40a45e78bbe17a414083f12aea008442e94a710ee)) (q (ReplayFast.packedGroup 6 0x30de55c8e1a9867111c1f2852898630f6c7664c2f84de24325efcbdf035a06847274c2d83c2074c53f4c2b9aaa06546fd4baf975e18b42a983752a2d2ebe35083790aa52eaeac08bab03122eba612c25f1535308e69481951b893086196829e983f074c0f088ce854718c41514b7396e64d2260ec28d0c65304e6f981891cad30466a881970332345a603c2930c6530160b19244980711042114c01851e18ca5ffd365039d29f61ee83d91d5508660f7821894ef123453b83a714f907c60f8935112fd2fe67158ec506923a1a5fbc03309660fa25fac16326c92f5e9c291ef17ad2ece0278bb297e7013c0258e3a9797037c5e54bf1807200ec01b8d1297df2fbc0d081a71c912fbe70f81ad1cc923fe34788fe97d7107c5f3c5bf2179226e0d88d688b93172476345f381c2079c3ce879f0eba226c2f94bc181be2f025efce13034e389a5eec1a1035606b472f4bc582a62f125ecc0f71fb10f9e0d683e683e307c410c8bd78b821a822e4c3dd1d450fde01d85c9086a0fda5eac05504a20222539c5970b3a3aea4d8c9b114e52f4e04693329537014454d4bcf9ca2181c6a24b2380aa022258ecb1d164606bc0d58d68979b0d2497b435b86860d6a445c1b711152f2e06c80e11a852f1e06c80e101aa343a5e2c159029a36f2573c5e315cd2f0e02880e501112f0606a80e11b252efe06c80d51a192ef62cd8eb8976f0c0c182893f129a0fa25dac057087a02224c3cd271c42261c70c42838506159a5d9c0491ae529861418a608027004c9ba4bb181ea04d25d6c16126c92ea60d881a91c912e9e0d881a91b8d2e960d48d2a974705340ad8dc29407013c5014ba185a247aa35ec77b0d792e4e3598f72970f012c01c88c70e9e13043c2854709e621425c2c851230647c25b9c31f06752d960e0914a96c713849734b478d6e0c843504b45968a2d1c125823d1d152d1e5a28e7f04823a725a2c23f049a09247414b439d1a08f474f4b4183da3f6a38bd2150e2d2cd60b18972964b0934a31483b8582094411747bd8f7a20ea591ce170352360258ec1a5034606846b84b1b8316062468f4b19834606840d38d78912f11b444b4ab5956a399a587cb0f14e207844dc4b0f83b2074c4ff4b098856119444b4b079b2e119c7594a239b7211ac2328dac936f09141248e7092032404753495f866a0e521dbc301076e289c34f856d0a950ede18083b714421a7c86343b78d3e0c0418183ab14123db451483b710e61d447f38847224e27441088a22876f1b248c5883127c2278c2ba89bd076e287a1ddc2a7079d0edea3a8a29112a15e450d895f0aa50eae18083b714120eac34c83a9075a278c9728a28876f0eac34c83b725ca0e8e1d083a313c10ede1d083a714310ed61da83bb076e27821dac9b7076a26ea1d5c3ab074a0e844dd43ab860226f41d58a0896070fa4019467f86363ed22f2c2690c7219fc1b3446f880e1794a76846e8bf71b4c2fd475784d21d5a18ec6b706392bfe31c952c92f301444bc4afd88564d8a57dc1ef04252bc607d843713010556126803902aa4d52576c04b05c202dc000874e95c3056c8434ad589f24ff49109340889317549a286a1095e1122565c431289a122a564c8030ed90b0e0f682c30baa534c7e44ac7820a505a560c0f526812afe383913e91030bf435488808b071b1c2c18f6a846737340ca8d3083eb07d41194ab9834206a46c14ab58b2e3982558c18d155706247054aa785fa0bfc5814121805a0482551c6c90d8a1b1c59a4a9b81ce0222547c1f704fe009c1854a8580aa095404441f183e20862539cf351e6129be6a981951bf1298e1dc89f494c317242b349d98daa54724d9cb2b07722de24d4c6d5135126c62cb85951e5526a6a4386fa934b2694a258b60934b525c1de83b915ad268e364834a8aef15ec2bb8b72932326442be85790aea2a124d0c24d2755267e01780310615244670e81a91b0923ae04380830a8d188659382fb160d159e7b68acb13462ac42b3818114c22684560906f157e160c4758185030624444d4837f133e21dc40289a50c36188449090072036192455a89b3154526964d889a1158227644d28ac90aba3e2c55c49b193462ac42b3818114c23db456589a1158241bc55f8583133e21cc3a889a50e2a2b224cfcf6d133e2b2a2b3c9a1158226c456485670a9d26c653189b114c1298e4d08ac11346430c55849b193622ae44d4839f1eda2b2c4ec855d22c221847a18f4b157e289636385830e5126ce059915b158d26c64d095071581268e4d186131592434455c86a71eda2b2c5b38aaa935b549c6f749ab860608524d4cf6d15962aac1d689a91c8e27641ce8ee90e9226aa4d4c9a9134526ae0f08ac0935326a47b68acb075a1b244ec83010d6e3db456588eb0c261d245648cd31f162ae44ce863d0c8a2b1c55183c90da609dc116894693533db456583ad1562391c564899313b20e6c2ad8ee90e922b024d2c61313472b044d0c1e113b1267e8b28aaa89cf1a8427383eb0009267692e94fe933301f41b04179861205e41c24993875a1b2417f88b11dae218438a498f84d246324c6c3a71fee3d5c8b8498b8646084a4c3c28325d5112622483e50801261613694ea930700dc06d8f3c93030544296909d00e925fe2dd86b30d4125c601c815301be1d3a48ec16709c24e0a482c0fb09ee) (q (ReplayFast.packedGroup 6 0x5b42ae85711ea615fc51f4c2d821a25a4137900716da2e3c5cf8b77074e29343968873031a3d546164d0d93fe342e1088a48916b1d7c45a4c2da2762cf22f2c8731eaa1d442f2410d96da2354086854f02da081461689911ea530b66168a2099cf0d7c6734d0186be0d7466b4cf5a8b20cc2618cc310b2a165c7934cf184ea2aaa42dc59110b5335e25384a10111334e0f78257229d2db65b68efd0b2a3c0a62bc26f006530c6796859d1e652db62c88b6c821b153c326854b021a52ea42dc5990b363ca2297ceff02b6216c77c866f0cd23a9478383db049610ec812852f10e6207c3a888250e2218125c4c1fb00852dd642d8aab1df12db62cc8efe96ab28fc4ff8a211102293a555c6630c650fde00283f7115a315a47dc8fb27922aaa5a7d4ab149d2d2605684a708b52cc61258243047a39b2596cb2d1ba2062c68e4b2d832a062469a48b58b8e2baa064c0e90191213e45a8c311d3117a62f481ab0352369a2f4ce37035e35da1bbc44f089619e2055c005086a10a4675406b81561a6c2a5856d00d50da64978f4a80d702ac34d854b27ce14cc0558539279618b4318869d0d1e14ec36a806b0de60ddc1cd839906d219d422a84a7053e083c044406b8d1e17a44f6806a8bd318b43398677094e47821bbc6d527ce17a47a540ab815614ec36a884f165a1ac43a2838f249e43b41bb86fd0cc218ca596c84f015614ec36a8539096e23749f382f50739213ea5e884e94fb061c58e484f815614ec29c884e85df0bbc1788088909f4f9c1b4c39b05eb0bcc17a8088815739f472380ab096e29f429986d506d223745968b8317021d7c5468b0b0d52130c427886116fe3d0c74a8e4316d52cb60ec831c938b156c8a0431d83c226fa055ce47015612dc53e86d519da2cb41b488dd20360e745728fc10c920c741d988d50ae2390c439875129fe45843888555149250a44bf4571945a2dd4362899c863b2a5c54a89c114d21b142ae917881572cb453e86d519da076425b80ab11ba406c1ce8fc10c9223548dd88611e860c7481b81e113890c762ab85790ae22a2c3629178815712dc1cc839b0d6e0c740558cd2965b081453ecf4d14f92ca63548b0a95d3073c1ba81c894fb52f41b445238e121b1487b903686d314cc36a83691e960e641cd816d0d6e08449278f3f29120c5c2aa83d119da29f42918ae9165215e45a88993165d2ca65a4899316512ba666b857916d9148e5aa8b892a062cc21b4c6d51e960e641cd816d0d6e3cfca44924f0aaa0f4417c831719da148c53e8cf115d21a9c1b489a522022d2a574cb4f165a4f145744cf18c8615e44d28cd70d4e44045108b210d92267266bcb5f15ee4f1459e452385f2148c5cf8b61134a335a291c52306d346ec4308f7f03c20da2676c8d10de65282673c35d0111338e20a84d48fc31f8457b4cd599aa37b24d9c9b316951dc69db877111c533860c0839899bf165c70781951ac10b1e797859b0b223cc215dc2bb058e18ca654cca91c8a06a46da4cdd82c6141c87d4cdb8122228a66cc3e10852103266bc6a7220133560ca8d4898eb31d46f44b198b2e079a488c7f90819226e58c8911035a226a669cf4b23e6061c1bc924e8e6b214439a878a99a31e643cd878520fe4d2c0994cb5a0fe181a3a0c0fb0e8130ce84f847c86d30be41db83ab06d11f865cf8b5f162a1f845cd46bb81aa1aea451c0e111450f1623083c4954f054c65a44d789ae30ca2bbc57d0aed18865538620892f193424b40b981ae02e2482c15b1209175e02a85d68e8305343a0423b847647625d8c14b17612e8e0a98ba2931709644c544d98d2e1362666c151258d011622580448e3f036438f4cbd8d52550a65ac0d928a1106635b841883733ab472881b91d8132c63c28850995b28745108557144d32a60d681b11aed328e8ac8eaa89df4cd42774c9f86ea0f420f8cbe703e132760a58b8699373ab471483411d3d31b60e083ef87de31b4756497b8be225ea0bec37902fa1a8264cd24903e64cf2420c59b108113be6038f9e8967015c01984b307c613ba64bc29b1f5201fc10a4a7d94fa3a6c1ed8ece992b0fac00282d727d932362df85bd0c5a404a645c153022d315619581c895632ac462a8df6956331540c48e5895572aac55881971ba12aae5558e629913095c10d4c87a7ea304210dc9ab0435321607490f49447288c6d78db899070e6c1cc829b066931f678281971bf931ee06c80a498f34fb47a34c7786ea407206ec0db01ba3ae257ec46515f923b6a1991f511d92efe06f8bbe984723ec63b81ad184531de0d881ad032e358a629cc7718a6373a63bcc530316346a5b9c16716e50c86190825b23dd2f367568e291d0a2f346f44c75832a35120f8c1f10a5131ce0f9822e98e3062472e4c6b98d63b0a637d3351f3d31b61ec8e9e831f063c6ab4c6b9d0a178c7594c65858a3f4a631c0eb00d5317e2cd939a98b73afc6f484cf1d5d30de8088ec2957340b40b9485d986e2ae442e4c599bd206247284c55832e06346e54c3b98aa37925d4cba9187635ea62ac1951a7d2ebe39d8baf073507d67ce81f50669157e2af93dc98a706240ca8d3293573f1c4d5832e989b0dd41cd4c4b84de25a2622cbf5039d310e039806f0a8d31067e3832f0d3a4ed261fd40f26d130f60b391dc9767012c5d94c3b835a36da61cc3030669) (ReplayFast.packedGroup 6 0x3ba415d83d083b743443f98c3d095615544758f89188609942a3897711f225cc213844710ca19c422d892f0c9e4fec14b92cd10d63c2c0058a231df639e40ef81db048e42a2255d0d1187a1fcc0c08c4304ca1bdc33284ab12d208246088c1d190d08261cc839b0606082419a44ab84ca199433786e90dba1bdc8688c3d0fe605fc0c0816d11d63e242aa9511095618cc17c82f7051a3c6ca69845b14de010c197844712de151c35c847b02c61f840658d2f039e214c1cf91008e8f2a9c6ab46cb91263ba2255c2bb05923112132c26521a212ac1bb854702c6072c0e4953106ee151c0b486cb06ee151c0b381690aa61a7c676901d1cf64d8464144ab84ca1bdc25586cb947e154c25e8ced185a4da45168d49106912ae132854f21a2310c37488b5106e1b74379826519da12ac47d8b2c89571d1413290d10aa612f467693690d721a7c62186e9116a20dc36e86f30dee4f0c5a987bd0956198c555893307320e6c600833489571c1c9b484ab1f12067c33a8bcb18a6116c31d864f088e135ca19854703f6058c0e581c9073e032c014942715462e445c18b7915f22e7459f86cb0d4e11942da82230e8e39349488de095472a8c4ce8bed16f52d4e676826511f7115433a864f259a30140e448b58d3634e2132c16d21a206041328a4f147e28dc2e4ca210b92213e7238a4c8b930e9c6a18b5284cb391c132429d87a25252132c7f321a223ac7c48c4304ca0a741bb854702d23a2214ecc3d053a503c4b488fb04de082c555836da866116214ecced02fe05ec2a4892f053a29ba132d0d11f1233b43f9826506ee151c0b4892f203909968688c4319da4f0c0c087f30dee09944b48d15116a0f4442742658dd21b7437986f721a2310c7c48c3d19da060469793c30fe605fc0bd816d11d615542a49511125e0be414e8c2b1876345c12585c9155609941b6904d10da53fc3af87148b933e2468285c91796116c5ae8439088e441406584910a8e201c0a4816317661d7214ec6e90dba1bcc67693c908aa115c682867521620a743248bd704123502497c17f03020e6ca4480cb125d352635c84071495350e44086851a1924be5fa83d1039d1fce0f287f3125d35066018b029a7f3974638818d1bfa137c7824d2f96ae34bc5b04d3d97ea525269cc92f0aa534de3168405090934ce35b8fc71a631a6437e4d2f8afe2d2a696c6910d2e1bf2141c2831d4134a60d191d49a4f08fc1248e849a2f00e401b8d1689cf1a3c34e869b09cd347e124824b1d91084e12c82128437096c10d4d1da94213548eb947a85071fa473b82831a95346e0f7954c9a27242499e4d1182a2055c6e04d0f9a1e0694a914d0f9cbe06bc6c24c8999122f7470e81b31c2d2a9e0d88aa68ddf1bbc9c84d058c5e19d267fc6df0dd605849b74cf1aa6a3a9a644c1a5034238e2617cc2f200d23de1a088f6802702340094c73974e35925d2cba51a2131be6d481a91c7130b66168a4e98973df47e34c3189ea10b429648b58ab2157445a8b50985b28fc2bf8a2c97db15fc5b54b7196e23bba2c0c99117222a642c08b7896eb422c8d54b71aa3613242658df096db534c6444aed85c22bb43a78773000646a2586d3b5155f03b46374499983a4c9a1dac499093a3f3a102c3b5040a278a507c6c70d92283a42dc42f1e3d214e35386a50d522c32343d4c924b114be955827f03ee0cc21fec20706610fe6319933525550ebe1298c72821b363408643479a0a166467f43078d8e1b2459942bf90b630c2086cf65021908161d883af1391060e17e8686821b2db40868347030206140c182bf060e0ff4102940f132200cc7818f0920160e7c1fc855d03a614bc54843f993ae28fc51683f90d8e190c258948b0d4e28da1fec2bf10a50fe64eb8a4f147e2704a1088730ea2443c8cc8f5d0e221a8c51b89ff149213ac88483fd041b083402143078302235215fc10d068e060c0c2818116da09c4807940f00660afc10289911e063bfc46a8b0f0d523c2410583070aba2dd2183ca3f145a292436386430c6a49fa15fc307201625d488e8209281a0afc930410d96da0fe40868b7117da2abc5ab8b6116be1b1c7828847144221841438f4315ba3fec5a5901919e225a25f6c3f916da2dc465d810d17da2e445cf8ac510a62de462591052162343c5cc8b830d4a12b47c88b3e97db3bf45f68f030a9e264c1d38ee3038238c427b8b3297db0e9c7718efd171e153c78181c109ee38c25b8c10d07f22db44c78b7116ae2d845af8a2116963fec439875129fe449c5a890df16b52dc6086898f07f22db45b88c2d17222de4625910521622e6489388611efe52247e18af920be2fb41b54d0f8d6a4422625cef30d723f5a616cefd1e0625a4105854f074e3b8c0b681c10d0a38c427b8b8a8417082c0214b71973e2dc4781498f9896401a2b8c639131d0fe65b6810d0ae230b45578b5716c22d7c3638a210aba0a1c5a88add2a8a3d0468a83f912b130b62b88b6d185a344c6874d1584ea2d72689c3a710a643442a78d1302da15745a9cb5313ad344e55b875f16d6190c3ab4c2d971e2e7c616885316ed30b656183a70e5a21cc7aa883d167915c60868b6d12d209bc803857116ae2d845af8b4b0afe3c24510855d0a5d15c60868b6d185a15c4687d0d10ab115c64b4826f200e0e9c86894890c66153c57288b50c92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22d48038273185d0c1e81288730ea21c446854297850e05b45108a4d147e350c52740f9850e29345278a3f0d8e27fc183829701f2275c52689ff0d520e74a2e89eb295252ba18ac6990dfd03e61438b4f14220a1c3548a4f06a20bec51f86c70e12067c3408397185a139c57285c310ea21cc93f80df0f8e1d4430e83130e2603e4847430783020a5e1438b5514990a1e143953103020a5a143c287052e0c1c18a8301173e2b140f2899b03023d04a528b8315f24f6443487bf167e0fec31d89330c650fee1d49145102a25445ce4315850e0c1c5628b91052e2c5c5cf81811e822e0c9ec811310ce1f1c5c184ad0d521c1c59f86cf05f651a418a8727173a07ec3048b98860f0a1c14b830716b22c5a183c297050e2e445cf86a90e0e06047a08b830ab22cfc25681130d9e45f41a882fb0f8a32f430e87608417082c85883fb00650a1e27686b7052e0a1c1c78720850f0a5c2768181287a0c04a528f41060e1ed43f0872510e61d443f2828715ee53fc57547e5958653fc55b47e18c861f82143c28710b208741e4907d17351ed63f0857f0f691f860c085530d3607441cf8f410fc20dcc49987e512b51f8631990070c762ddc4ce8b6a8f6b2e3c55e828715dd13b672384ec8d570604326855303a21a6c31983731ec913b614b87e1073a0604a2e83071e821f94273887510e61f1c3a887b50d56157427647e583021b5c4ae47e1852e06041838681072e3d04273887510e61f1c3a887b50d661aac261855d0ebd1ed658a8b3d22fa2e02355c6b30e25139e57284e71fed0e5e1cb94888d0306046d5900e8ccf0e3c35b87208c0b0f1c0e8450383025362276caeb050e2ada273c39f03a306040e8850288df3c0471a84f71e110a5e7238296830712b40c144178d2a139a14bc29716c22d5c5af846f082e2d442ae916110c23d0c7fd949d1695105e237829716c22d7c04d86051f5e105c4a28b611bc613b45404605852e2c845b08b570d8e2d7c5828faf082e1c446f1886715021f3c6cc83c888df0a5c5b08b570d8e2d7c56e846f16a21a9c2ae871310c23d0c4d2918a88df0a5c56e8b6116424024439875116be1c4420bd26516b50a5e14b8b8f173e1b1c20b8b81167a0ee417f91c711621a0476b8af70f6a1a8c35786ab0c9e2c545cb85bb0086184410881fb1586530c13485d90c860a145578b7705ca347220bc297132a2e7c5c7809b167a0ee4302841709da2e6c801887710e620148248f55250a2b0c136846f1e821fcc803446f85da2e7c31e864f08de2e3a20bc4b10d6a2cf45cf83b9132a026c20b8b9b200621cc7aa883688df4f0c5bb846f11fa02c410e94d48c0b2cf417f8b9f0d8e471c57b4297852e2e4459f8605119a2e0a302c29724ca2cfc17f8b990c6a1a941d0860489db1ad41e486b90c161b4c276441787921ae430586d3045a1c045f3841710721072302d25122050a5e302839f0fc20a5c868866711b11f86302839f0b7a1f8418383c90fca23ec1658b5c8fcb1acc3f247e18c0a026c183839f0d6a0f2430586d3043a1c041a783d10fc221c4440460581362194183860510a624bc7d7866792ca1a9c3338b2f16fe084431e880a925f1adc18385bd0792182c369821d0e023ebc1a7835f0fc22cbc4ce864316564914a5b48539f5e24bc302830712ca49943528b9510a6400a4b2cb67167618f46f1948b16720844554492f8c0a219404d88718d6e0f2435c860b0da60154276c22d09da1c023f0c2ff29de268a276c6d30b7a1adc258891f082e0c6c88284ec882f105ca79460590e218143f086b310ce2d9ca7f8b2e8c0b0c1c7d786050fcb2d9ca4287e490e321c43598b67110121c6432809b10e122065998881160121c62de83c90c161b4c35a822b0e020d847d7839900fa05944d6887124ca501a46cc6b3125e188c30d88d90ebd18169328604925f1f9488382fd0c7a2c4a432c307134a219447dc8fb125e2b5c57a8b670c7a1a94a618af304222a82497c5c7238e2d3431a875f05fe499459c48fb879247ac02188fb0b8e471c31a918e91f72b5c4728af290cb219417e82ff160121968e387e50d522b42429c8730ea21c447aa866716720ee441bd251227520d63548abe9017530c55b47e18d662d9c5998b01167652d459746b38d4e2ca2333c6a70d4a2df220bc41712b2154a302c6a90d4a2c422e4c6d30d66499a28dc277299512ae61d83db1359060e3578182892310e4302880b09210db66388dfc852f1b1c3628b8c85171a6492242659aae0664782409b9eda026a0edcc0b032a2f2204dc28b21a2076c51b8c4304ca147c14b8553097e12f404d864d1d2e1a6c308896481371bcc36e866f0cca22d4a9f894908f618cc04d8c9900650a5e51f8a4f0d8e30b45168ffb10ea41547f584031a910a2e86881db146e28fc527816d030217220edc26521a2310c7c488eb03b654c414542338466062c0c48d188517154c34f869b09b20a2c33286670c9a193c3308d2d05ee24e4223845b05320a5c9668fa710660722145c63312660a2c1cd911f0f790a2e1458c1d0f79076e72390d1187a1fcc7c48c4304ca076ca07896909563044643828d04161cf41b644ab83020e6c176898f193e34f20edc4ab0fe64344475826503b6193426a8e97092a433428d8c1d23ae116a0edc18121a21fcc25581db02d23e24132892f1126) (ReplayFast.packedGroup 6 0x19da4b2c243047a3122497c6950d1e30f448cd43f0dfd0fe69da83f891f7009403781228acf2cdcaaa8566919b078401a4863882e477242cc14d02b2305a429c64f21d120de8f58c39045d20be13a82f68fd3013c0258bf30b3a38f2145c6b705151f869558c3904fd1f366938b428f97146c31947b5915a0fdc67547218856102c417848e8d631c8435847618cca3c6a390c1ab034a3852358ce2f03423952313c4290866339224bc0ff0d81110e57d863284c727642ef8627088600fa093c7cb0e41044e13181130c8214dc093806b18fa098c24b816921da190409382630a6e01ac08983f104c6125c37c811308aa19e2131c6410daa125c08982630d621bec130892f2335098e3da81810226190409387610c821ed413186d5037e466a131c64102261ed424b82631e7e52f422a84571362155438584f305b204ec497818121da174447d823907322f04435885910c6214c780476187320fc2310c039007a380224bc497022642d224bc641092e3d341cc4497892e0174320862102263d2c0e0876107b23ba239ec0e12761125e32081130c4239a429d85391e9606047a586d5096e05fc9f383690a3a0bd4177927124b21cf424b89771d2d1cf62f6841f08b600c413f873c8ec3394c66a95131d951b9e3738f048dd309c488f46e79aae066c6fe41919cba37f40c88f048c43190408986211e962b341f7462182264072282c45507e108c61188bf91c5e0d0c74744ab9be606546a644919e12165c77d43d79e323c5c2c98f12824308d411b808302410d066f481971d7d0cfe29b8e6885e701ac73441f18c9a19da089c641022607c412e892f0dee519a16cc6d50a92145a0f8c2d90f6a044c335866f0cca19041798053027a04ec02e81bf0daa12dc0c08369129218cca8c8ed30ec2116c2f685131f061ba417a81f085e70b643da81130cd619bc33286410daa276425b80590a2e147422d86330a721ba44b283e303de14a216cc7b5022619ac332864101d64fd414682f30c664f9c46c88de84c7049c320423197f20d0419f8e22827317c41184113822604e2093c6d500ba276409342198cc62aba089c64102261ed410c81bf219a1b5430586f3096e060437392128433044c32086d50de6466a089c7b502260864131805d03821d140c083990955098e32081130f6a015425b818102f60da416c421988aa115c68286750c9e19241318b9303020ce41cc821885b31b5428e851712321ba4282426388ae1c6c86d833904331f849ac41138c8241bc10c87b5037e070416c805d0c823b4ca508f6d02261d143b08181073230ec4d68ad909da233458f83d70c421f32089c2190f6a07040df816d0c8204ec09e80530142115422b8689012a34143a2899d03020e64089870b106d044e3a283990c821b545e082d90aaa3db45a282630dd2493c17c93510922044c46644919dca3b7c77387e90b2e1242131c681134a3a841ee8ec48433266432786750942114425386411da652845c9870527ce0da431994890dee236410c8262933b1b544d14999933a129ca508f6d292a26643da49a38a664c3c35a8fb50e0126763208ed32942267422d85ed206126763da94a1259a073c7b6899983020f423e5c2a90f95263e7478ea105563672340cef70b2a1a024b2c05707c625624a6cd3b032a377a4a2d06f0c811a3634686910a2d25060258ccc925f04ec1b045058a12141247ec94d046d23ee41c89088fa310dc245906d0fa1214e42993a508663baa46cc53b0a720222466c4ed23fa2b4a440ce55031237ba438c3ad0d92424ca8f4865a59a5382429c86310ca21644294865886e10c47764863809a01246c4485982b6054c6fa4853a74a42a477f846b1b3d20de87685d11f45202e6df81951a451f2e1568d8882270f6408981e11015044e08987cb2a51202e59783ad170513b61d384ec900b094c7ef47f38b3a2bc23f2cdf5032a353a3f0c07f046904e679f8640824f04a4093918902711f4621b852c8dcf1b9c2218bea8f6b3d2c3204761a61e17b431347278a2a1c1428b844324ad13ae25884ea8e433a046c7470b80fe2662366c1690a8d19060f0841a84471b34320822281370bec1a8809a8d5749dc32681d10dae1a6c4b086328bf71d1432485fa8d03167477c46539bd6351a111c22307520bec1a887d08c7f0ea432091448c1f18e41738267050918260c08f7d1281060e36383a70e5a060c43945f99aae062c72e45c38d6e170a23ed38708f9172e3a491188b4f15942d3422b8456183c2fc45c399ce1bfa281c161248913b61d885ca89cf12b41fd441b860e00d21fdc70b05fa1abc8d843078e92533a143c5650b5103e6a3d8fa509a900d67b6803481371b3c11183a9209618fa01ac28701f200d404d866713fd026e01a80f9050e28fc527809b0e121aac5168ffb10ea140c51b86b10e8a12b43578a1108360beca238a4a806b03e401a82871442293c04d920513ae1adc3a2841b1422218c525403581f200d41ca8f64806b0a1c4ff8a4f144228fc36380f9006a27ac4469488852f194c2fc40f981f20a5c1808287149a293c51f86c703025294a1e89eb13ae1914a5383b105ce099c31c8877220e1edc35282851712292214bc287149a0a5c4eb86391442293c1d3875715fe190c4f5949d14590a5e1438a2101f2293451f88a1149e0a5c1d38307185a)) (q (ReplayFast.packedGroup 6 0x141f586950d3616ec347825906462f5a1a3c00519f2302491c8c2685b7001c4a9801b0b7616f42e082292a262674a1692b705021014556847b05b60d1c1e283f7147617fc51c43c58036001401e85bb0c061d64479801714a6155c62e43479a06166467e42db92a616ec51b8a49147e23cc4d34185808e288c1a38953092d011e02387450309075e00285bb177631445308cc4830b011c0ee866f144607746d58047030a115431882a10dea129c00d81d71972165466041d792a616ec51b8a4911e633120c2c66f08aa006c34a862d0d3618c42de85c10d1e144c191928b053e24ec5d78c4d030206140f282db10fe1b5c44383c51131011e02385172525011e0ee86950d1e1bec2e085bb08aa19b431881d705423fbc4a9801b008d075e34a868f0df641ec130866d08aa075a28bc88d12a6077422a801b0d2a1704347871b13161bec33680468a2718c496087d689f7001401e8aad08f6468c264907483bb33ec6d584fb1446006c45080590d1203cc0ee44fb92a6288c00d800507d616ec2e08a37149201644ce88f325621bd46678cfc894f00141f585c104b2453a24bc01b000a0fac9588a3688f7189c0024417800a0fac22c43ed82b632e2175cc5111de31a2174c007000a0fac6628bfd18a2306c5b88247118d077600d80051972173c5fe41db809e01245f0409f800a10c42198cee808f00141f592b12aaa274a00dc09f000a0fac00d81db008e4bbc9ab845e808f076c00d82e9013e11545528d9b008e146461e4047813e006c0b382e90896288c2a384c10b7a16fc7f181db08aa2a940038d9b00aa011c00282eb113a19b42b78c1f006a07743da42eb8036076c1748455154a025407686311f464b4497441db800a027c511806b0036059c174844b0a8e137c0ed83eb08bd076e04f801b144601ac0ed8a670db60e34466849683b7006c04f816705d2112c511806b0a8e137c81a401b85d21a6c00d92d308aa152a00dc2e900364a7c34d81db111a50b42a841db813e288c174844b00d6006c47f86cd0d3a4a7c621887d1905006e04f8a2300d60ba4225862d05d62eac0ed801b0e3643141f68fe5188622d21f6c1e5111a18b434e85bb0b7a17042df89911fca179c62188eb0d9a24f410a895e8037006c17581db05d23db404f86f3144601ac23d433d830a0e6200dc2eb03b62eac174862d218a079404f8a2300d6006c01a88b50aea15e40288d3712ad006e31690c503ca16f42df809f144601ac7f1844b0d2a1a743478991090a014464280e9030a0e6467386fd066a19b400d42eb88aa0ba6174809f0d36154c00283eb26ae1162174c00507d6116c1758113013e1a742dd85c11b56025419e82e906d318b4338433d8dee3f1c64b833485d7027c51186950d3618c42de85bf067a01ac29c853b25a64b64114851d083e249497880e5264e2f0c175935904b24ba219ec09f144618b4646833d03b626440f2873f21890cf604f8c8d0b7a16fc7f182e9144647241b486f71b5608a419e83b58e7e079219ed2bb10b2001c00283eb25b616c42dd85bd1322302c6798ca119d2341c5f48c2908ce09340d48aed0e6a13ec5448a8b067a17142914369813e288c31690c506d20792174c09f14461be422786f305d2059c1da91fb0a8d0ed634d8dff125e154a174c09f0de61be4316869d05d2027c379862d218a079451183b525a6076c0358c8d13210ed604f86f30c5a43140f2844f14461a5434d868f06d2461c29d8c6313310da664689911a110ba6089833505cb0ccc33b409f86d2027cab68058813f027c6d585cd0b7a1704968943f266e130465c928b259e105c1da90b905ca014c45a914a85cb001421986950d36145c00382e5080a0ba21dac4170b7a170404f8dab1f6a4a2c99b8cb906ba50fc26092d10dea19b41f6805325120ed49e943ed87da25946484417813e36ac2e685bd0b824a2c967800506d24cdc65c843325a250fc260803d19f62f1c49284172172056c83a441794461a54316869b0dea517c862851303ca00d44c88cc087db001421986950d3616f42df8517000e268c9c382e905c90da604f8a230d2a1a6c6d58d9b0452015c8c388fb05d2105c4be845519f50b96002803d02b614aa10bc6950d1e1bec1308842813f1a6c2a58dab0d2a1a3c1f682170cd21c0404f8829256e0da4878409f813e4b4c10b86950d1e36ac1f6871b144619a4380834f03b618b434d86310b76101423d8739175e0e7c03c8acd05d20c8c14f82e503c22e2c3998b8e88f7079433794a1132200d445a85750af2255a10bc3ed013e076c9698dab0d2a18b434790c50df61bfc83d8261042e11ec95b93d3093a00fa23dc88d03ca288c23d80350af222d42ba86d712ad11ee2de81e5144618b42e085bf1322179c24e86d7127a339c1ca42178d2a1a3c37d86ff07da41ec130866d013e4b4c0ebc95311a2129c9e98217007e0ba40eb43ed80b2027e6d58a230d2a1a6c2de85bf08aa08a467d8517006a027c9c38425124a4bc4993862d29d1027e34d86950452145c67d8953000a18b42dd847b05d247245c5897d16f62dbc1f68689013e03cc5f18be917c22f4456a8be48233133408c41858b8216fc0c2893c83af1a5434786fb0dfe09844898ce703ae259a489c9130739005e3d287ef002d288e34d90c6934701340258c14933b0a6c4c549998c5a) (ReplayFast.packedGroup 6 0x18f41b7898d24d63fcc4ef447193c60ffc4f9847107a20e9c78c43ffa16639f44f489e313c20ffc39d89f10c3e12b42b1d0d113cd0e8e94084f322ce184c4f183ff074627842b194a30c3d1cd618d84db0c6513b68fe84ec8caf156c42344218f86195c21044ed89da1cd2139c27318ad1d5e0a880f510a2132c986473994520e8450c42a3991206cc151473595b60e845714733a5123f1a2b1c5550ac627c44f489e313c23d3c4f3471b81324f9208dca47143228cc08d8a588ddf429c376c2d70b99177e36a86b70dfe0c5c2d841bd935a06f4537444381d2435a10bc5df1bfe098410b4005800a110a145c00505151b8e00287608db700143e546bd800a301a10cc0050431140e00285028d430014377469d800a33fa34dc005168d1a560028d148d2300145ae4687800a1a1a347c00518391a260028aaa8ce300145864655800a2dca319c00513951266002849887f300141fc4631800a2db2316c00529750aee00282ba89df00142774627800a455a301c00518f117fe0028f1a8bfb001492245e7800a30022e6c00527d90b0e00282c28893001422445c5800a1dda2e1c00529a5032600280c889b3001426c433b800a0cea2e0c0050fb116fe00288848b7b001447a45bb800a4f5a2d8c005249d167e002950e8adf0014a884567800a406a2a8c00527c5151600294188a6f00144a3452b800a48fa291c00529111476002900e865300141944519800a401a28bc00511b9144e002933489f7001499244d7800a47ca253c00527310c660028318892f00149a14481800a3f4223ec0052535016e002805a88f70014920445f800a3ec220bc0050dd91016002924c87ef00147a343ed800a247a081c00502050f3e0028fc0878b00147d943b5800a18ca1c5c0050d410da636a85c286b70f3c9b5434787c2103219fc3b124c50cf68d78a0a866718bc338431590124e8a179c02b006224320dec1bd10150bae1ba8da285d309b41768c2122b90b2600282c885cb36c40d881ad1ae90b8e1d38a0885b7069c0d68e14854732240d38bdd1c2d0a6600286e306510a2612a81f4843f154c24084bd0c5e087a131c2630366343a131cd0f034e06c46c0422b9fee400c3648a14845300142a4915684431a4c18a421f9f7a11f210bc2631bfd079619f82f283c7062c694401381a6004a02cc14f00b1011e29c804683bb1a4426b41db8caa08aa0ebc2891a35061601e838a825301249c94125860225d2057c15b0f75027e34f8bb680d7109c09240638c721d5a02cc23f06b5011e34689a8803724443a74017802e1d62003c0ef089624e2002c09f00d619bc04f80070d3a006c00283310b7617048c88058800b006c04f8007008e01ac379800500c601bc110406380aa014c34e85bb06660cd4971890f1236018c6624005813e001c00d8005008e04a40b38185206a47742a080ae800b011c0948167013e075c47c8239013e470c023806b0de6001c8c4805d10b200120ebc417030b011c0948007013e006c0b3869d0b7617046c383312322095c47c80588253001c04f801b14460ccc971869d066a22d458740af8d3a3f1c198816720d1001e00d80470dee3322002c007000a16f42df84c10a6622b47f18ceb25760fda04fc01b008e01ac37b92e880d7332400dcd8d008e0b8c00d40458a6e01aa00dc6950d1e011404f801b0cda19bc37e401b815e011c04f873f0aaa121c2d0806b0e36006c22a81e521a200141f58c43116a51ec4c8401b8a3e006c1da85bb025216f481b8a511496290c52b859f0d8e1a94416412990e621e43a887530b3e5262057c04524d9027e022869d015e0ccc19a86950d1e027c37e871b000a0fac1ce829908b502be316809f0ce902ae0798142813f011c02286f30252027c055800507d602ba094c62d05c9027e00d8045008e1bcc05585bd0b7e04a40358fe3013e001467b8c61181e311c65282450d7a4c5a094c0ab04be011c227800507d6151449340ab808a250c0234045808e006c34a85bb0b7a16fc34786f702d21be41e281290b42112c567806b21723f8c0558185008a014c45588a51142001c4cb821f03b2078c5c38c0c830b115437c83c50dee18c414f800507d616ec2b34129808e1be437b8368815f544c22d4047808e55b409480af1b5504a6094804711be1a3c34a86ff0cd233ea094c04711be288c00d869d02523f1c95992e313fd04a66d5804711be17f434786950dfe288c00d81292ada105a094c69d0b761c6c52488a1149a22e419e409f83b6212c53a4047808e05946d58863008e36ac99b809f25a21154151818502523fd20c2c6f5199104a633781d71901027e023809f015f288c00d80591b3633ec450409f800a0fac22d800507d611640c286f50c621a742aa80af07121d14003809f25c2288c00d85bb0b7a2934524889f1496449c4308f7f02521304002803d19720fb466285ff20e904a6511801b1442011c96881650b7a170409492e7061a2a0c9458a11107a0baa057c0472672009c057957a830b011c10b8cc8808f011c00283eb08be011c51192f503ba36ac0c28229256e101423d8aad05b6001c37a801b000a00f41f586950d3616ec2de85c10d1e0ba412c8bd723220c3494592cb0eb21dec1a384970b3232e224bc01b0b7a13ec52542e9a56e101423d82e885b71bd400283eb08be50b444682da878b))) (q (q (ReplayFast.packedGroup 6 0x10e421a842f1d723abc759847507c6142c9b4461b9d0a013438f461382b610ec2ca939a87bf067c03f80870106242413082591ce23a146a28ead01b23b0c0a6834907be3af498a878b0bc304dc2eec4f71d810f7e0a6812b1d5a351406c82611d8601fc043808312123a1412c823906820f7c63a8bcd098233c402286cc87bf39c401d804d068212e475784351e7a1d643c587a507be4fe47289337120117466a2808f18f50abe06c8e85009a3b0c04682af26621dcc3d7924b044e0d242f08c6b1c52007c75e815b29b9055e6f484270896111421f8ebd1d5e542c759815707c211b427a84090ff61dec08b8119061a044a0dcce51037205ca2e7c50d0a0e125a2d5c0d516ea1aea2d4c44d150914f62298eae89cf093450144b382a6062466d43ab92e63aca1a0c5650056446a144c3e3274d064e0e581c90dda4b3206ec0dd0326023c8e580a4846f00ac72841e98f321e6c3c2877b10a24e548f8402b9d7e138c090828903ca177c01589c1046e04840f281e9051200ac1a080791c52177c2c189b91d7e04543bd879b10823ae42598ec08683160c2ef89b902d23ab467893371bd20eac5d68e29230a04541a4877b1d0a1e6c12982e103cd00ae2ef81e5024207a41448341005608de6f4853f287d00ae2ef81e5024207a414483410b563b04259802b1c5204148ed402b805608da259c1530512112c09081e903ca177c1d58bad1c5224dc08a84fd0ef63acc3cd805703ce034467343ab8d6e13cc1d5434193fe00d435b84f3068237a41d5c9371c5201e4283850d1d5a0eac1c54341a87e20ac8f486f9280630dc52442898242079475f85df1d7a0a247148ec109ee1d5c6f4901f287d0a2675f8ebd0b3207a409081e50bbe01e41448ead09e60d0435b83ab08fa3acc21684b30b522702259cebf1d7a16640f285df037e365c06a80ae868316a44ff42e181c2035475c89791b2d07a6186812103d208dc714810505c252fc18fc0451d4d0b8609082371c523ed46f48ebf1d7a1664265828910ae16a40974289958e16a401a42379d5a04847da8de903ca3afc2ef80f5046e214497c84f306921c2c41c8e85121205a475e872b0b32173c7598eaf1e9249ec7d242379bd2054c0f28ebf0bbe1e1c3c2877b0f3247c44208c5b1d723b041f384531a8907fe0228cf083d30c34760802b824201e47148fb51bd207942ef870b107207a442884f309ee13f475e8eb302d21be437886e526ee174426b933f1a26316c2ee8c37005600c42598a3883d3048403c8e291bd2054c0f28ebf0f0e1e143bd879923e2139c62d8d97192a4ca2090c12107de0c3480e9029159904861f781e50bbe407409089b922563cfc35b8e9f1376403471483430da21e5c74286fd0caa182c144412187de40741ba8e9f02b2079475f85df038607046cb8e291d82035427385910f321e6c3c2877b0f4a04546f483412222048450882e1026e16a4230846d09e630f429e84231d650486888873701fe0704714835506863a148f58121046e08d4738831f03d2239c0ff8f39050231321a0c76f1d820d041a183d11d0a0a9c16988e3017202d46a28eb9011603b41e243418f0a3b04170813708c211b427984f71d6630fc75e41e59d7e0d040c681991d4e39446a2933701fe079441183ee83cb3afc753818d1ca20d0499b81e51c522d941f741e586823afc0c68e511d4e4cdc0958ec10b22079420d45df8bbe38a40d68ec08bef091c1208e7117423a122efc19f1d8206c40d381b31b2e3944756810521de026463b81868b5f452c23d8c748b0705340a98e29229637a22b1c47b1b2d151686891dc89cf164435d44e38b223b02262c8551af1130e42e83751b410f0650b8a5b148a28c41e08a56895f15942d74471812203d43cc879b0ede1e143c7877b260e21440b8811523e21b3c27343ff9f3a07b47ef85f687bf03ec1a481308253023401b812886d7113c044826129ed0c4e2cb8f0885fb03d42678116841b11ac553416f8daa27641948e68825f04bc5a8816f151a3d3401a416f83a628da097c2fd025e2cbc4728b7d02de0834546412f825e2c2c5c087450bf64a4c7f98b7f156e0bf431e8313069b01142ef4313946e2dec01a858315190bf67b68b82825f0c340978b83074e28dc0898a8d225e413443d834c825f04bc18682fd06262a3217ec75f07be2e04903886129662bac1b58b8305fa3dfc2718545156d0f7e39d83a517060d342388872825f0ffc546836307be1f743e78b2f025e3edc5bd44719eaa0f7a1ffc30d06250f7e8978a36877f1b542d8434da0063de45bf8b6b1d2a28945bd416f877e1d7c1b588610e2a15540b7904d10f650848af416f82de217a106c20d10c23dfc1a68b8306d722c4597434d806a51d457594ad06d508363af896b09861c543598555041a25a2189c113146d04b61e186c90e0e1aa417d835107be0d34887871109861c4c30d861d1fee21c443a812d0f8e1f3c84791bf062643040e9824303d60804262878119150d361e186c910ce21843e78f43069a06b48b243df86a21aa498e83df0c3649f43f343a38daa1ad4257838a86df0e8c4f5836f13e20ffc43091bb0ac50ffe4f183ff13e60e9c1d189eb1e863dfc80190e313de15d42bc89e91d2a27921b7c9e10e8a0ffc4f986c9074627ac4f184710aea15e44f489e5096e3a542a989ef02da) (ReplayFast.packedGroup 6 0xfba25ac59502b611ac21b852d102e206c3d582d3a79e162a0bec1571ca202e47148ec103823ab402981130d6e0794058834125fa31d422a8ea71d72165c23580350a1a141c36c8c3302fa26ca05cc1130d6e07940ab8e5101aa0d0405c8e9f03ba115475c82d31d7a4d5c6f48ea7062e3b0458485970ade3acc284803485a7055c72881e501723a7c0ee84551d720534089819f0682167421b803509e614b440b878510a237a4a1f867f0b7d02e60a6811303ca055c72880d50092067c1a0818501724d5c75e82cb1d723a9c19689b705a61e2c09b81e108e313cc01a42d3a612114475742cb829a067c2ce8437006a13cc85281368173055c7288185069e05340f2819f1bd231d497c878b0eea06e405c87cc8373012429e40b983ca31d422a8eb9022600240cf8837054e02e47604185869e04ac08980090686326c7428185106e0b2c16983b4830b3b040f2834126ae3af42ca816f0069055e058816d0392055c973818502ae05b406a8f5b09823b0407e815f033e137c2728ebd1d5e050c2ca843309e62b820c2c15701fa0354024834103ca06142e892e7037247442728e711d3e130401a8ebd02b23abc01d824509e610cc2fa415782da37a462c80f702ae1f04760415788e238a46f480f702a605b462c80d50012067c1a09227289e130418684b523561dbc41987991d8240740f384b30b2a3ae475e815702c601142a344b59bd2054c0b68c59244e13042388e2901aa067c1a0861b03ce3b04259846d0b2a3ae47598ebd087e058c25a461b9bd205b462c80f70122067c55c44719bd205b462c80d50162067c647812b038e0e7c30d87990f0a11c40ae461b9bd203dc0a9816d18b2024406a819f03ce18343c981728c1b37a40a9816d18b2067c1a0877d0f12489ca27874102ba1304290830d06a213cc75e8e9f0bb705a441c85468ba3044c1928ea683c70d0c0ae41b9a5fa229c760418582da044c62c832d1d4d05760a691ac829f13dc2c98af0824307b49c64009830a04846f481b900123af40ae81e31ca2067c0e081c31c523b040158d9709ee165406a804115823ae43c284550f3231d40f3412180123af40f18e510472020c0cf81850382070c7148ec10056365c27b859523ba139406a84c11d5e10cc4a0400983720d3c0a783df03c639440e18d9701aa3b040048e2903720d3c09093571bd2067c1a0803511d613042cb8eb908aa351463a808d25ee47e41a88573126d00260f18e510012041448a445f808a23aa0f1c1e30ba2115475f84e303c617442298eaf007a11540f2845f1b2e035400581b902b2002411c819f068200d49cd84f308664de475e850b1c511746905816d06823d2c01a445f8372078c004834f00fe4c9c22f92cd08f213bc80e445f83720d3c22f82d707dd14f622a84571d721cf475741e382da06e41a7819f1a8a023c0f18e750c0e1d943c783ef038a38a422cc0fb02e5078e6cb8d4502da002404381e308c218347a5842283d713f476041858372053e1a783ee80133acc0dc834f030a00240a78c6d1ca1053e0f281b902b23afc1a78239029e138c0cf876703ce35143cf87ff03263abc2298eb9269a3b020c9c04f007a10a49cd414f81aa365c0e283ee8013061475f8eb30372067c714814f03ca00ac72880fb1d82164427e888b0ece029c0088d45001211840c94185830a3514759804f03720d3c11c80830682056406c81eb1d7211447578429115a1c7c2608e5123ba542c47583df808a40720f5c0d9006e3acc027842b07be153485441859d6606e422a84571d723abc0ac80e103d606121efceb303d711947604185809e10c401e82390e9e1fe44568083010e0d049bd90a9030a392a0dcc239010601fc043819f1d3e242412c82611d0a39c476181eb03720abc1ef8eb90a7a3acc22c84571d5e30dc1f083f30fea1fb43d887f924664cac1538461259a2c1a22cceb901c239c401d8e85009a0d0475f81e5177a4e6c0ad81531d7a37a425c84588a7b067c74f83df1d7214f412c8e71007608e413081b9055e01fc043808312123a1402680e11e7a1e7c2ed8ec30ba2115c80845db9d7e079442045d19d3e09840dc82af04b239c401d807f010e020c4848e85009a0f7c75c80e1047214f43ac87a5033e4c441868113273615362cb8ec08a7b05340ad81531c523af49ae8de887bf3a7c13081b908a609641a085db08aa079475f8c371d82164452442af9d8610e421a853d1d7106e674f81dd03723b020eecc751cea4cdc75341b99d3e351406c82591ce200ec03f808701062424742804d04c23b0c11c819f0c263af40dc8439086a10bc75c8eaf1d6607741f182af08a21532157c26104b2021c01586f109ba14a20dcc19f04723a7c1308ec300fe021c04189091d0a013412c8e710076351406c86131d7a06e4157839f06823cf43ac939b0efe1e5483f85911d7e0f7c72881c126ae38a464e8de887bf351474f808f25d624042788de901ee0b7c8508170855f01940a6815b02a638a475e8de900f2071407e8ec11ca239d494489151b2e13cc7598c6b0ba211b4564840e8373351406c82591ce200ec03f80870106242474281eb009a09847618239033e0d0475682af1b2e0f7c71481bf1d82394473a808f0c263af430f861b02a637a425c8eaf186e17443b487650f4e1e3c988830d1f1a130490e81b88c3f)) (q (ReplayFast.packedGroup 6 0x3ae47578ec31d6600f41268b2507c201a43b9901d0fee2a7405c8d9681cb02c474f804b008203740098ebd0012160c2ef83410b8237a401c89c108f611546cb8eb901ca05748c28f710f160d642448f3c81cb010406e80090b060d441aa944f03721dfa020c06b0982004c75e8009068235140208167229638a40aa8e9f02de03942a3416f80263af4213844b089e3ae44d08ec282ab00240098ebd0082452c7148d4502fa021c213844b089e110475c8ec32756091c1208e7107fe3a12020cd45011e05b40098ebd0012160c2ef8de901ee0554714816f02fa109c22584411d723acc5e793ab0ed21d943c4876f0f1e04c499781710082365a0bec0131d7a01ac260834101ca1b320b7c1551c5237a46a280b10bbe3a7c9c5812b8ed204ac3c4815c82ab37a403584c100263af4004834102c6055c74f815507be151a0aac0b102da004c75e844f08823b0c7598bcf02aa1da20abc1630de2167a095c7690efa0d4416f4111811e4732072c013063e3af206ec06b0012177c1a08ebf03ca27042ab9029138d02c60b680e101b23ae46a284550a9d01ae00485df068201ac0f289c100d6138c75f406b80263af403585df00120d0426f831d025d01ae0b68c591bd203dc91387790f1e0024035808f0122158c6a2406b8bbe05ca020c35507423a7c75685f70df23b0a00ad23d2355004e0048ec1002613cc27b8e292822005462c8c75158e3a9c31b83ee802b002476085950bbe0d044e040139d8216541a085df001227041a085df1d8216540048a910a3e004c714816f03ca00246f48c7508f611546cb80411d71004e0f285df001216bc8a58d9718b231d408284550d823a9c75c8375096a3ab2004c19f0026365c00a8e29009605340358ebd0012351401b80d901623ae406e8e51013200ac760859509ee039415884510c9e3abc1da8433059a02bc29681dd103a1f3479e40e580d63af400a8ec10b2a0d0428a803481bb00246a28cb501b902c60358ebd002a38a40cf80b11ca2053c76040b180d63af421b859d0012351406c80151c52067c1a08ec109ee02bc0ee82cb030a3a7a004c12b00121e34410806b1d7a0054714814d033e02c472887f31d72114c22a8eaf1d7e10cc2cc852c816300243c688210f1601ac75e80151c520534025802b1d8214f42ca80670a5900260098d9701ca01ac75e80151c5200240cf80b1022201d442887411d5a326c1a480f31bd2394474293391f564d644c2932681bb0054714819f0f0e037409588510e8237a472881650a8904ae00a8e2900d6177475e411180d63af400a8e29029a067c2f040dd8f0e0fbc058c06b1d7a005471480131b2e070c72889051d8101ae03580b1241502e604980e51f52519473840b180d6004c6cb800912f2059c0b483ef002a38a40098d970386394476085911d7e11546a286070c1a1da2035c0151c52004c6cb8009033e01ac75c897902ce05a46f48e9f0162007497c8ead06863a1416880b910a207ac75940b981d211d423f40b19bd23a7c3c387850ef61e6405880d91a8a114c05c8e51244e115462d40b98026365c0e183ee8163005471480131b2e0f649cb8ead03863942035c0151c5205340098d970012067c070806b1bd23b0405881c31d5a0f6474f8169017221443c587850ffe1e640f38c7501ca4d341d540b9868211c2058cec1002a38a40358de901ea03840cf83411ca231649488fd92626029c9bc84c11d6613cc22086cd06a23a7a035cec100d639449ab802a80d7059c00a8e29029a067c05c80151c52004c6cb800901ca2f0c4b984471d663abc27e93bd24421d0200ac0131b2e00240cf8ec1016237a40af811105c225e475c859725fa00540f280e5178625cc2138447089e3acc757846507c22b2c24587a1186e201c0ac87f11d3e0c9c03540158026365c76081bf1ca207140588de90222057c00489791d72165c97e8ebf05c23ab40cf83411a8a39d43b380dd00ca056430380151d3e1da43b2876d09721fc43c7880d0fc63abc0ba848b0ac20fcc1b2846908c618aa088c0131b2e3b040df8e51033e3af40ad859501723af40098d971d8216540588de90682039401a821725cd02c67608341022202c407080d91d723514229812b1d7a542c2ca86ad025d04ae004816305c102c605880131b2e06fc728818902a63b040e28009033e079c1f785950b2e058475e89791d7102c60a981110026365c76081bf1ca2067c3cd877b244e02c475e950b0b2a468475f845701731d9c6a240b18026365c76081c500120d040b189791d72165c0ff80348027055c7288013016238a40e08cf081633b0400981571ca205f401593571bd2054c05c80d50012067c1a0901d02d202c40f486f10df21b940f38ec30b2e3ae42288eaf086a327412382411ce23a140f693850a920c62058c4270882225c759401382fa01140be81571ca2004c5fa8e2880273b040958341006a055c728817d00564d5c6f480b90162067c2cb8ae91d7211546a2801308c211b42b985791d66291c8888c0280274dd4009877305021df41ca830d022905f67608ebd02b602e41a085950d761e7440d858b086e05f22c5c0b91d7a056c2ca86bb0f3641fc0ab8e510056035475c8455273e35120bec4710a5902e60ab8e51033e0d040f280b91c5207047568ec102fa3af42ca803509e612d475c845503ba) (q (ReplayFast.packedGroup 6 0x8c673410d804604321cac02319ad0bbe01182ee85eb008c17a43938046318a1c8c02317ed027e011809e871f008c581438780462aea1bbc02311f10d96011894e86b3008c4bb4125804604921a0c02312d90cb60118968863f008c4b0431d80461062175c02312b90b860118958859b008c4a542b58046127a157c0230a6d09de01189208447008c49f4217804624f20ffc023127107c6011893483d7008c49941e5804624c20eec02312590756011892a8373008c81740b3804624a2044c023122d01ce011890c8067008c019407180460222037ca731d6901b601189610769015e5398eb680ab015478a859d1e2101562ca8f0e80a7078403d40518a0a31f2012c33b1f8d008e0ff81b9004615542ad855d203e0c1c0974023860e008c11193e7046d008e02a81e5037201440298ca90dae1594038806d08aa008c0ea895a80470094011819f030e015c0288053098a07740d482ea80db0094037806d0ad2048a038c57d0b0a256a036c1b900a2014c5d2819518e501567b681b900aa07844cd405583ca3db4037806d00ae0154012802300a201c403986d70946258c10b818726b641bc2b2898908ba159cac2890b079e02cc32489af080e45fc6c541e59eda01bc036807100e607940f581f126b507ae15781e500a2014c44d81ff118201ec0f581b90aba3d0446441eb8d9207fc386805700a207ac45b884710c23d0c4589009118622ec13b8387073e3fdc3218483118907ae0ff828103d622ec80488730ea2450489382cc855f06e40f28f6d00de01b40388073055e07549ad42af856a0e7c15781b903fe156c0f286c50c7a1a0c7fb88730ea2271442381d5059b234c45e8211116d0ad615781b903fe156c0f28f6d00de01b4028805300e201cc58e935b27ce232c2ba903710e61d444e29127117a234c1088847116d0abe0f2805700a2014c1578b1d0d72235a157c1e51eda07fc0dc80570d7226bc46b857d10de21cc3a883d503d6195c4784237806a01ea0ffc1ff1c8e2654111c1e1037107fe0ff8e47004a008c0288053042e061c44d88da842f1634837841a83ff391c0ff88db03a606e20ffc1811c8e014402981f10392236a0f8c05100a6226a0f5c26d05da193c7f441e99d220d0c76541dd80a2014c4248c6e826b1e143b19219026906e60dc81dd1eca22ba0dcc1eb037222540f4839f03ba22bc037806d00a2014c0388073112207fc441839311120d4410b81f110e63d548b8816d0391085e0f48651079a22ac15a836e83ff22440f581b9112a07a441e87df209a1efc43d81f10ca20f34455863f06dd07c60f4839f00ae22cc35c9003115506e60f481dd115e01bc036805700e201cc1e38391071e0dbc448888311120b9c1338223037107ae0f4802500463e84029887f00a2226a0f4c1e9004a008c0288053285629f443f41e983d2074443f41e980de01b4028805300e201cc0f4888911220d841a88d6c83d3077433388ae83cb014402981c883bb079445081dd03b221fa0eecf6d1166014402981dd039250ac455816d073e1b1431e81e91fed079644881e528560e7c0288053039205b47b688b300ae120c44c86432a3e07a64398f550ea2217c0c0889483cb015c028848311323db445980250046014c43f85851136061c44883c318de192c1bf84a483bb015c35c41b98d7222aa0c2c6430ae1060e31c85c706dd05f6a498f0882e30afc01a416f8d6e24fc1c5415d805224fc67383fc82af12140288bf682ab300c90b86fa81cb0ecc59340dd9fda284205cc1a11c6501ee03d8f6d153101ee06e807b02aa2a44072851d150e2a5c4e08ffb10e61d44a7f80b881cb01ec54b8a7f01ca29c41088a9311ca29e20aac07b152e1b5425b81550422145c5498a7911ca29fa0aac07b152e2704538815502ae04bca7f88670f8e45f453c4157919e14cc49183a282ab01ec072ca7f152e1aa45b38a7880f71c8c7b285fb22de01ec1c98a9514fe29c42da86c50c7a3ce4097898d02da03947a58a9081cb12b40c183fb150e196c53440dd81ca037453f81550ace29a20aacf65071e29c42fd8a9514be099c173822314f1039607280dd0ace29fa072ca9721a229a452f89c1025e4f644308f43201229e206eca5f1c8e2a5c4e08a79250a413443693d90173434409740b1806a270203bc18d26f101ae07e85cf0285010638b8116802f10ac62f4013808a3e22005c2d103da43f2004c00b1d72005c00485df06820102005cea700263af4035844b0682002c015c045239d002e00b80090bbe002c72880131d7a00ac6a2807d02d20fbc1ba80771b2e026406484770b9a031a03bc3bb0ee101ae00582368057002c728802b002e177c004834108aa3ae4020c54d1381005e0058e5100263af400485df068207949ab8c7508aa11ec7608eb91b2e11ac2cb81f1150d002e0098ebd0012160c1a0816d00d6130405880dd008239d462c847b23123a9c8e8800b065a13c42e080271ce23a7c0408427088e113c7cf803b048a3abc7618281002d010603584c10172039471480fb0096004c75e8169008202c400485830bbe0d0437c8ec3055e055436684f302661e2c03b8e7104b22f0c0da8d9682ab004c1bb8ebc81cb004c75e800902ad02e60098ebd001202e4714901d008a44e205cce9f008202c40098ebd0012160c02580e5084e112c223844f0882) (ReplayFast.packedGroup 6 0x9869c681f30769089e2dc85b5044d031e01f8c7f018e0c3c661826104b5089e11382a90556329c0e28bda861f08e421d800118ce094c12dc3dd192500060cf80df00ca00040d1cbdb038a04fe1ed8ca6800301342dc85b50556089c3b187af0e9e1dcc00080b4818f08e4041807f088a00fc63f85b90b6e416409f8145229630d401380f309e62fec063803919260e1c4848cc318ce10ec02681a312e22f6c048874a834716e432c87b3195d031e5fd80270b6a16cc0d18cc304b616a46278c67061e1e8c15382ab018e2f6a0d1cbfb186a1294422877b2342138a094c4a7198d00fe01f84b9192604a49448bfb0156068c65b83e117ea08e412b8c35189e4c5c3c084b4834700fc094928917f602ac032850508a232ec265845317720364268855f186a067c8064129807e12e46498129196e068c282c59909c7114465d412982c60f840f2823904ae330c0948c4e8973097425c41a3807e111418a84f309c613c421d8cc303ca04ec0d144f180ca14b20d1c34f17f6068c01f806500ce10b465783e327be32fc2788c4f096a1e943cd86bb0b762f6a278c3e327be175431844e3807e207c41284a50cda330a244c45317710c5627980ef00ca057c1d981e500e2324c661823904ae313c0948cb7041b10ec18a84a4834700fc077844501562fec0af83b325ce079464984c109c2330c65b84a528024fda055c195032e2ee4049c455197500fe01f8c930156024c27981a28373115c65d41a3996632dc2ce8437196e0194296881f104a1294661866b198d051e2b280b0812732cc0558cb70b3a038403285b90b6e4a245fd803901262f6c024814701e6041461a81890122068c0dc4147996602ac65b859d0836051a087c2c318cd024e1068bb9007e324c049810f07b2329a106d28917f632cc055820d196d097e0d183cc840716e42db8143028a03cc0cf81b98e961e640f340ab807e324c6598163088e02ac661825f184a06e45ed80eb1772080c20b8142840716dc279850b197e32bc5e9923b276502ae0b180e100ca16e42db824d0872080c627825700e22a6c0758bdb1772012401b922d011a1224055874a8407093401d848917ea4a2461a8bfb096a1e043e44129807616d42d984850912017c400403f82c209740948387007e2ed46618447195e32dc12e803f084e32cc2dc85b70b6a16cc070859d09c62fec8a5928909e61314206830d064e1fec62787a5048e080a271ccb719661674070825d007e109c0b085b70b6a138c5dc84f117b6119c39044f18b72024c278814525e213cc16087b318cd13c665b8cb30b3a03840cf81bf197e30d427a8189015d138e65b8cb3041b16740ca85a7016104a6659806501a2039c0758bdb177202342788cb7086e138c1068bfb032a04a2278c16109e22fec270806a89e302340328195114632fa106c06701d62ee40738bdb011a0344659859d09c62fec1068cbe89c716742db85b522964a240cf84f3098a1adc18d847d195e103491d932e898b067c7c6811309822b8225cc44501de00fa007c7a520fe16cc229800f177112d62dc85b3061e080a252c5b50b66093421d860087eb16dc2d984cd07e9128e0708b18893f112c8f644898a1632bc0278065090a10bc9d0425181c2037c6598c7f04a20dda242c5b70b6a13cc2858caf085e1032032c14d1832054c5fd80fd02b2324c0ad8cb700ca05242db85b50b664a24035891509e613042708caf264632aa00ac46d0029120e2da85b30c0111fe2dc85b3061a0c9c1018c4e86b70d6c0d681b11a4a11ec6b8435b98de11ec6ac416da0563b6a06ec07b03a602c6058884f02da28841d28f6d149e03744eb81850ae228b431e8a4b1d2a28fc2f2942081bb02c47b68a4f02da28841d2884f01ba0dbc1368519145a3de44398751111e1c44686416d81ba04b62b3836e81bb02c47b68a4f109e03744ff812d1421037606e816d1491037642780b11eda293c06e8a2106021adc1df8a3f284221dc3db82110086275c0fd860e82db213c0588f6d149e037451083010d6e0efc51f942110e61d4438840dd81ba0d8c15380b1033e0d6a06ec26b149e191406e40b19eda293c868807b016212dc2a9818114424f1c03d80b1096e154c0c08a2102fe05ec0b6812f109e3cfc2aa917513ae082c3428a4888e301ec0f083cc88d306047be4463a33e080a1d3c4cb033647c20c1c1831eda291a15cc4bf0065060e7238a1f148a060c1d38307147e148c1b7864504d6171c820863510c229048dd92651469060e5228a1f13aa060c3278571030a18f45158a43092a182c1e4867505720ed2092d01702490df60ec83cc81130df404444198c2219d2029c1d300a5101e074860287ff0534842813687fb18bc07483f687f70b1c01a43e182c60dda1e6cf6d13920fec1b78e47138e0f344308f4307c10fee1fd89b51c8e271c1e688611efe3db44e489bb250a159c4de43fb9c8e271c1e688611e863db44e489bb20120fbe291836e87c340244dd43df8b4a168c2d343cd879a0c1c03d43cd879a211c89389b513860f7c7b091bb137d0f7e8a089b8879b155c1e6436785fe0d9a1e6d0d1137d05be08190ae8047008c0b7415d804605721b5c02306d509ce011827285e7008c17940078046001a1b4c02306d10f1e01188d88777008c304420b8046082a1d9c023298d0eae0118d008743))))) (q (q (q (ReplayFast.packedGroup 6 0x67c0d4808b0cb22f6a01fc001183216e42da816706ca2a14649953318cd00860008c1901564be408a83510df2324a00ec00b086a330c218866d1965002e3f687850fea1ea43fb803d0002306401f8cb7001600745fd81670042034406f80e104a2017c63f8cb318ce30d400381e31925008601e87f7007e32dc0008c19009601940348021008231fa010c0011832012c03287f7007a01a411c803f196e00745fd81670fde0ddc659802117b62a6c2278cc3044a091c6338c4f058247aa010c03f196e00745fd81670fe21da43f687f9007a024c657802101d62ee4303808d186a4e049ab81991975024e2db85b50189007601e87f7001600fc65b87ef0f361fb43c287f90002306402580650b7216dc2da80f50e96024c03480b500822f6c63f808d177203ac00e8c93000e07fc6598441195e0316233840a803b000460c8245047e00746278c671682329a049c7f70f06000460c806501b203845dc8cb301560bf404940b580023064005885109e64be43c1804b00ca01a40208c7f016a329c5598c3505be489c9cb830d06a613042c685db192502d6073800118324be407a88f70692324c63382c1120e47ac6618247189d0106124824b19261be4661400b800230640258065034206a40d58c3517b6329c5598c7f01be01a411e824b0486319c661800b189d00fe3fb878300023064032803f17f603d408c84cd191648a418680ab032e2ee40898cb3197611ec2ce856517b606a403d403f8b6a000460c87ed0ff20184657803d0fee00fc61a87850ede1fd441287a900960194020807d02ca324c2528cc300be01a4122823f0492313c6338c7f03da17c409c884d054e0b046538bdb035623dc00680b480c313e466c405f8b7216cc03080df01b231fc5dc93c9113a0a041008c4e809313dc65f40418fda00fc02084c1186a1fbc40c8001183201940248cbb0aca32fc0d685950a4e13cc11b40498a3e0fac2aa84b10d8501068ee8c34807f1e140008c19120a32fa010c7f70fea000460c804b00ca16d42d9844112e608e403480d701c62f6c63f8c2500be330a00acc67192608ec6274001997e000400a8595196e331c0b184a70285000600a8021000232ac2db85b50b6613cc09e8cbf0b2a32dc48a8104802b008400a8c350382329c65f804117f64a2402484f3007e32ba020c021002a30d465f81bf17b600046558041196e10cc03284cd07ea1fbc3cd88190d76149c05584f30b4e00d200ac0011956010465b8433002a2fec26683f5242a489a00ac0011956010465b8433004201942da928909e600545ed81c5194e012465780c7068d0126944804901be038463f8cb3087e0c52024d28909e600046558041196e10cc01084c50d6e11f418d83d91925005694484f3197e00046558041196e10cc010819f007a01942dc85b70b66012406a84c5061a1adc00a8caf0a22143c23e869b0636313c649824508c5010665f816302524d9461a928917f606240a180f3005e00840cf8001195601940208caf2a6e110423085ab17b607140628ca702f21084276404180ca16dc2da85b30852010426084cf1976127c65984a308ca4bec3cc4129800232ac2db85b50b6613cc2858105995e10a41a392ad0ff500fe0008cab085216d41a387eb104e00840cf81bf03822f6c653846d05a500868a58bfb004232dc9088c35197e06241c340218042452c5fd80011956019421984cd07ea1fbc3fb88190f06149c91384f3201a30d2010c021196e165465f402182522da2000c001007e31fc1ee8c93198e17148774001807e31fc00081c1027d000665f8c35000232cc0108cb70b2610dc0cf803f18fe038c0328105038a2f6c259846b01222fec05b92890ee613cc40d852c820b04fc63f40c78ff2205c2964021804230d406381448043067c0008cb3007e31fc2db81052a5e2fd40df8cbf122a329c2798bdb195e0ab49d9923b0041031e01f8c7f018e02440d140c781ee062401c844702c6067c01f8c7f000232cc07180650b7216dc0638bdb197e165c2518fd90f3213043a5804f009a32bc63395370c2a02fc59140c7800232cc2598cbe8003000465b80c72422452c61a8cbf17f6069c05583cc818f031c65f859109c5031e0008cb7018e05165b18bfa818f067c0638caf009e00fc63f80df000232dc0b18065007202ac0f387990ff21d8c65f814526ca080c61a8453011e2ee20a2c1630b6e16d42798485081a1044661806708da089c5ed8c6704aa25e2063c03f18fe037c0008cb702c6111448a850b003e22a422880f30212041c07e81452406130465d8bfb033e16349854001888a00fc63f80c706ae000412f816104b50e1e0d383cc803716dc2da842d0035097e8a58bfb015601c482c80e9186a097c5ed4357807200dc5fd8bb902be0aa6076807080030004661843b007e31fc125819f018e037c2228065070e32bc1f18cbf0b2a0aa4279813b00e203b40748bb917b60d5c40e84f08553019494493a717f62f6c05580492735000601f8c7f055200046338261195e0c3c1c382490486324c627816103da174c2f784490bf90e1e02780df00ca16dc2da874f0ff2103427a8cbe861f00dc244426187c64f7c1304001847a0002154c19f007e31fc06f806500ce10b465783e327be32fc2ca826118ce089c3d687630f4a1e640f383dd0156044c649847f17f5) (ReplayFast.packedGroup 6 0x3c0422a80911aae36940df84d11cb9016e0cf84f300423c240578f01018a3bec235805b1b4a06fc1b640c58042014405840af833e00846fe8461012236940df8e5d06da00745ec4021a2964b9c01084df012236940df8f5a8043008402e401d81be036406a8ea71aae00746d2405b81c210dc0574021a512452c78486b700423bec232846b1dea369423e81c506361b2a010c28725124b9c010805b1de9008606280b122963c242368da5038a06fc2fc802119e1031607e8f090b22165478291d11e0102d602e86b721fd02ae22a818e81274efc08b40919e121184236808daa6e3bd2032c1471e09005e7658245002e39e2031c2451d95017e69f92e706d9012622a85f88083038406f80d51df63a9c6d28021a64e0a3427d801d85924b3200dc5910b2e3c1422a8efa80333b2c0ac80390eb21dec3a7878502c638d407a81151c6a3b2c0ac901d11260d447748131156640f200bcecb047e09241268e911d4e0b0c7854015831a477472e400f885a10cc77a83e31de1002e50a8a19139e18f4031400180be000460c800f17f603d400a8cb7009201d43c380011832003c5fd877b002a32dc0058cab002e114c5dc83a709c5005600c800f17f6005c05580211772036402f8015195e000460c80650b1a079c65f879909fa32c200cc00f17f6005c055800b1956114465d80b10b2232fa00ac0211772000460c800f17f603d400c800b1956012c2dc85b707c632fc00a936909e6006c5ed808d037641e200dc01d001632ac1f180211772005c65f801526d213cc2288cbb0002306400d819f036e110c61a401d804203645dc401b801e2fec0cd80011832019466883e6802b000460c800f17f603d400c80170096118423a8bdb01a602340dd80e6801f002c6558017091200540058cab001e138400d8cc3085e32bc99d85bc8037007400740158036003c00c80011832012c03280410ec6005463f80db0eb62094048801d1985024600d8482802b003c0b3800b1956005c2228001183216d400380ef06ee2f5412b80148083006c00c80011832012c03280d90e9d006e0058cab001e13840b3801704720ddc63f82490496090c6498cc3189e1754387400f802e002c6558cb700422ee42718041001e313c00d8041001e313c048800b1956000460c85b90b6a324c0498cc323ea175401883e507c60c842e98caf071610b406385ef1002319c3d89532812701240328599041902460058cab0036324c1268249047e330c0878c7e80370c9c951400f801632ac00b8445001e090c1228c7f192603bc1d9400f801e163c65f400f809201940078cc30876083464993a30032002c6558017088a000460c804b00ca3cf44c180d1076631fa007c00f1926012400c8017001632ac0008c190096019402f80d90332006c1ff8caf06860984633400f801632ac00b844500ca05941b281e501a231fc02f819903ce003c3cd40418092002c65580650982139465d80211772017c2cc80d90332079c3ce881b0a4900860058cab08a6005a00cc00b19560c3c00bc00b195616d40628cb7002e00e40ce8bfb09c21b4c2de4017996603840628cb7001632ac0008c1900ca16dc00b8bb900be32fc2cb801917f603d40ca8fd903ce13043cc879b0f3e1fe43c287a50ffe2bf495e8caf09e6024a00cc0410031005e0008c19004232cc00c800b1956024422b8cbb0b36031465b91e917f6065c0008c1901ea0384032884126161e643cd879f09821e143d287ff257a4be42798017195e024e1f1910508c21e84a308067198647d437c80b481230064659800118322f6c0d4804117f603d406b808d1772024c65d81970121024e0058457195502460008c1901ea2f6c0d48cb3001632ac03288410f321fe43c292bd09e602440768cae812310ac0494041818a32dc00591e9195500666598001183230d407d81a100322f6c04880d68033000460c8c35034232cc070800b1956019431286290032023c5dc810502321e44094859b00ee210498984f30f321eac00b8caf220a32fc23085891fda05d200bccb300ca21043cc87f901c2002c65580c5196e111c0008c19009616dc2da842b002e102c11c804108c22f0c63f92cd02d20b1416082308253002c0dc8caa823300640478bb9020a000460c81a1196601943cd84a3197d04160058129195500660008c19034203ec0058cab009616e42db80190f2a04145dc8119025306340dc4119800230640d08458820b062c0b940eda7764412024c0010092306206bc0d7001632ac0008c19009601942dc85b70e9a039c3c3846108ce04cc65784f32209039e2dc85b71f2d03166598437000230642ce80c517f632fc27b81ad00023064428878d00ca208429640c5800230640108cb30a3e169c06240c78b6e16d427c840c818b167403d80e1086e000460c804b00ca32fc27b814f0a5a30d411b82cb102e20743c2934100063cf41aa8c93007f2764a1f400b8b6e16cc005803f196e10cc1f94061a632488403040b5992612d4627405f8002008460c403f8b6616dc005801d198610d41f94021835a32fa00ec6f3198d002e01e800118321fd43f687f70f621dbc3c1800b084e019c2198431086a10a465b8cb3198632bc00e8c7f00422fec01f80e901da2f6c5dc81a911c64dd415382ab08c225ec63340218f0a000460c804b0b7216dc07a80210e96)) (q (ReplayFast.packedGroup 6 0x1e2c22b8efb0ffa4ef477840178da63f8a006c0111c6a1be47e681e880070a1c008846f1e0238d478481ad029a012c03d80b1006a1454346800d00063bec228845500923bc46ab803d086603642968817103a1e1479e8017026d000e0088e351e1206b403d8f0108de00d40a6804b15e20b2c07084371cba14b440b881d0f0a01d40018f3d002f0d5401f8eca801b3c0405880111c6a06b40a6804b04ca0074229843d1df6038421b852d102e20743b7878500ea000c0068f3d266608e400b8da502ca2f0a00ecf051e023bc487f84c9025d0046008801f003a0084a0882870069008600e801f00220084028836d0b5a016c0be823680430074143801f0161007600f801d00220084784816300be01e489c928917ea050c6fe8e5d01e6054c2d58fd91b4a038406f81c51df63a9c77480071125007e78485911e0a165478085971df6112c008858d02c6151c26f8dfd02a6137431086b5008200745fa81430bfa397401784170dca489c9a38f0b1d961dfc2738ef4803b004478484c1003a165c2c885951df63c147808163093d0076260801100423c2400e8f0102c6017c03c801f1f1223ac2a38b35088e112c2278ef51de23bec785804f007a2fd40a180af1cba00b42f985ab049609046d28ea710763a4200fc01d1e0201a4035807902c600449448bf5028654dc00f8dfd1cba00bc01381070212105c3698297252225fc9238023067220fa035c01d1e0201e402f84c100423bd40358efb085602bc3d0406b80d20074780807909821684057806a80f30044784819f034e45b472e406b803a3c0402f801103ce1e643c7928917ea0242034c0e1011a3bea02fc01117ea017a00ec15b0a3e130400880211e124a246fe948f09963c1400e8ef5085a30c440e87ff08a201a477d401da20a3e947a491d724f60a5a008c01d00223bd4288850f00d601e4260948f1f1a03f435b84970dfd01e600e8f0102b613cc7848595004201e477d80e1153d01e603c8f09003a3c042ca80c5025e01ac22a80b509d101e6784801d1e021654062815b09e601ac77884330a5a205c3b780111dea00846ab80d9153e3bec03c847501d228b49ff85f880f300846d2817d26e901ae784801d1e02165406284f3004201ac77d845308a20994058406b82b603843e84011803a3c040ad8f090b2a13cc010842d0a5a205c40c87f920fe02a42048ef1002201ac77d845308a2355c1328c7a80d713cc010801d1e0210b40ad8f090b2a14b440e87ff00d30384245405b837e452c01dc47b07e10076299850b1dea141c28684f31e1200ec057801d0b2e164477d8f0519ba010402d842901a1016e0b1805b1e161be40f2901c80b7067c225804f02c6008402d8ecb00d6001c6fe8009049625c47cd876f19e202dc0e28da4808303640208d5680b70934027802100d20f744018ea7081e03bc5ea85e31d210076285805b09aa007202dc0791df6058c0108f090192017c062850b1dea031c0cf8e5d0b5636944bc823900b6064c78280d188a23bc2064c0c5018e01e477d80211e1206fc6d280d500b63c149ab84550e8e37f2063cf0900f6069c9088e5c80f3031429c850d0a0e00ec2858ef502c6008478480e1018e08e4064807b292606cc0d38a9b1dd23974004840500f2347a064c0c50042142c77a850d0a0e00ec07080c704720f1c243819f28260324595805f02263db40e0851716f23ba41dc8b4a807700e401d8dfd1cf21a6c7c640c78856013c85440c5804216340628efb0b5a03842858ef5009e10ac0638dfd0072054c85480c71bfa054c06285ad0a163bd429a81631df61634784823900e2034406980c9292606cc0d38a9b1dd23974004807904923b2a069c0c50b5a484402f40d1818e37f40a980c50b5a142c77a8efb0b1a067c064805f07e207040758cf0819310ac01087a0818f03142d685310a1a16f2062c287011a163429885a11e0a016c908817680b7058c06284f3015e016a062c01500a102be0b1815902a63b2c0358dfc811b124c00e405b833e008478481e70f321eac2c340219e1211840108dfd02a6016c2c680c5011a014400e80c90a1616840638ef5033e02bc23681e71b4a1e640df878f01210326143805a818f0234062805b08c23c2428585a11dea11b46d284430a9d031602d84611e1203141438141018e00bc77d936908ca3bd2063c02100a20314784916d070e3972062c05b08c23c2406281bf1b4a11ac2368efb1dea10fc20e82870b42503a062c19f00b616340108dfd02a6118472e836d01ee023400e81e71fb21e643c78565012337f472e80f706da3c142678ef102e6023c2298d56811b016c2308f091df616b4232808c80b7016c04880350122016c78485970b2a3bec780844b02c6151c26080c48123016c0108f090122165c2bd8efb00a20f32048cf0900f6069c8068e5c80b71184784805b01223c042ca807b292606cc0d38ee91cba319403c901c8123016c2308f090a163bd4232846d1df603246d2405b9e12016c2ca8f010a0e02446d281bf0aa5016e02d813b033e00846fe815300721184784812f018e142c0488ef51b4a11940df8efb06da0074074897903ce08e41ac879f14063c2a063c6d51bfa1184780948f09963c14063896f0bda3d2488940c79e123bd423284511df5016e260805b018b00846fe8f090b2e16442ca8efb1e0a) (q (ReplayFast.packedGroup 6 0x1bdc1c590630bae3f5432582dd0e620f52047c30102ce026404740a984a6093c1984099815e0dda047c0a906021b9419886dd0bae1b5437086d1011e059c053844b20c60e2407f864b07aa0b7404c84430cb225e424d82070a8e24740ab40a986020cea047c301224a3f54a0a833b0dca1b8436e8331011e418a053d4250302029ca18844b060250f41c492370c5e09f4054816706761f6c08e84e106560e4415881c881533f1c7d3800704b2085437b9370814f0c0422584a9014e126ca18833b015602a2057c25d120502ae13e837f27ca315407e81c881530c0480040a787423f1a052c287136200d2049c6790dc20092048c1670219023e0779272811b0e6c00140798e720eb4171407786de0cfc1d48a188073012c01c875480eb219c43a910a80d7203c4088f4310ce442a034cfc711c2042c316406782260102032c6b70e021b4c0fa4063974e358c0d68c7280bf09c4150405b9f6a439c080838480a30734131807a809f14fc257404783fa50d2020c04f00821d0c5024041860e011c7b68a0721a20102027c0471eda281c2b68a05060e15a40204047808e391c5024047809e27f483780470ad23cfa027c04f0d4e1a944fd92651401013e7b68a0713f20c1c0588ffb10f21d4c43a905510ee1efc2bf86c70c861c2402786230c3a18e44e6852306de43444fd8f75095a3e1c280908f08ce27d41a282b6809f3db450389f9060e02c47fd88730ea21c6486889fa808302c44fd86a70aae011c4fe86c70aea20b47ba84870c9a14640248a010c6a45540208b0e8093010c20c81ef0b865012023ce4713f639f45028a07008e27dc7a68b0e808f1a9c5b389f480830e7c0e88a6313ed00fe18380b0807b011c1d0403b819a19341fb402f897a0fa2010c6931a61007e018815c80373d2c10f4019837e405200bc2a50505004635e8c40801f26ac3088d32801b15042a18070801305b4770400588ee17341fe84fa8007001478080030b2a3c22001c005002211bc004800d000a3c040088e35000637f407a89810022067c00b903c801b00147808003086e10cc77d8ef108a6114437340098012000c002800d1e0237f42658064801b001478080111c6a000c6fe80f50296426c08b8b85086e10cc21d842d001e1de40cf8efb1de23c2c77a878527be2ec41308e9106923ba4203903c80130014008846e800b004471a80031bfa03d40a58ccb000200142c68069003e00340048fd903ce1e643cd87850ef6214497c8115095a1abc17d8353250e3b2c3e286f90622091c78540098032002477a4019800a000c78480511df60034033801f00d216340088e351bfa03d40a5846509fa04cc3c587ff09150026001836d07e200342208009113a03ac0ff80631cf100260068009047a092c1218e911e16048473c400d800a01a42c680111c6a000c6fe814b0072012c00c8da50036014477d800d1e1211ac854401b803e0014034858d002238d40018dfd01ea052c01c804b03ce4e6c3cc800d0f0a3bec42885a109e63c2478284fd27de3bd477884932209006600f800500d216340088e35000637f407a814b0032003477d85a100a23c2478281e727de1e64778878510a213cc27e82891de9003600f800500d216340088e35000637f40a5842b087210c477a8f0b1de2006c0f387990f0a214497c84f30019006e00183f108ae31f200cc01f000a01a42c680111c6a000c6fe814b0072012c9cd874f002e1e1442884f30835005e001803a802b07640584005802238d400c8005002238d40018dfd002a111c2208ef5002e214427e8f08802f3bc477d80111c6a1e2c3fe93bd1e11005600b8e5d000a3bec07080111c6a000c6fe80f5029600541f88f09003608dc03d84f3022604cc35b853b0daa1e2c1c987ff203a33c437c81c31e16369421c846b091d005e0018dfd031200560028efb062602c2002c0051cba005c22a8d57011e00840088e35000637f407a814b034200542608092802b112c0028021008239740088e350342005c22a8d57011e000c6fe801509e61b34765812b0149005e0028017004339740018dfd01560642002c00300a2001427980031bfa004471a801f170a00846ab845508a63c142678ef08043004471a80031bfa03d40a581330f0a1e643c587fd0f0e41fc06c93b7014a369404580e91e120f9c78284511de2008486b93e503860b24678402188c211d40548ef4803f004471a8019835a3c22002c00300a2005c22a8d571e12004471a801f035a3bd42b484511de211546ab80d90896000c6fe80111c6a127c47586cd1d960064785800d27e20f748c2847300120c3441f85c30009006676580031bfa004471a804b086a093400c401f81b2004471a81ad0896000c6fe80f5029600e427e9341170a1e2c26086cd1d964074273866d1e15005e00b8f08803b434451a40179e0a164405840158342053408840039e12000c2c685970b22165477d8f051e02112c2e04003802238d478481ad0006005403d801709be3cfc01a4017802238d478481ad002a01ec00180350daa16f200ac00302ce004471a8f09035a01a400a84f30a62048c61e85bd01e6397428492bd00ee4de477a878b1e0a17e43fe85a108ae3bec778846526f50056784800300d243440b380111c6a06b40918c3d0b7a00bc0798e5d002e3bd405384fd002a17e495e8f0508aa) (ReplayFast.packedGroup 6 0x2d672388d48143391c1cd40979c8e276a044ce47142d02067238a4480c7391c513405b9c8e295a025ce47146100de7238a5a8067391c67040058dd61b7c026801700c60dc41f6816f0b62020401986f70dea391c1ba839d05022e8c44d8bef08f6025c01b854f07be0f3c39782d7000a469c22d851d0dc6012c88280cf01be2f7c02d808b165a092c04440639c8e013400b8341073a1c2c03190f50a56435a031ce47002e01341a0837906f61b7c37582af0c4e12dc34e8229266e1bdc1ce80330dea0b945d4873f0a46391c21d80e500c6132c1ce80c5226a07e414a829b016a308c5df824b040a231c05040c58c920f3a053c0e505ca018c26587490d120afc097404d9c8e0e6400b404b809a012c16a81a71c21025e04b81a7014d025e69581a11a69022606d909680f7391c1cc40339c8e005c019839880c31b8c14f4033802e1b7c37586f7006608a41bd874900f61a2415f40338ace1cfc070402985ea0bbc13f401f8826484a00bc0170e7e1b7c37586f50e16007c0198d0500520bac0c084d7012a4d649e4869104160f54805923480b710e421d885a80671c2c332825d0db500a600f80170e921bdc37a802903023ed48788ba3179600cc615880b18761f943408a6f1a2e092c02584f728d500ce34080b080530bac00fc6df003e1bac013401f803e1a4400f8839002e1cfc36f86eb0dee1bd41e884ed1dbe3b9c770843700663a84071824b00520c2c31985b10a0638bc0258151076a1934324880520be3a3c76e85e3033a2b7a014cee71dbe20e4385803100520ed43268649019644d420f8d9d1d1e031476e846715cd00ce00f86650769007e38580170dea341412e8033003e09bc4174033802e1bd468290ed02c2052431787490e7e1b7c37586f709ae12fc319803307a213b454786b11dbe3b8472a82810d1e16749508d4a80670aec15e86b1038e01ec0698edf0b3a3b8200fc25d0e160c2c31984bd04e600cc13c82f6802f1d2439f86df0dd61bdc33183b500b6007c044801702f60434a92856e802f022433184a1003e067c37586df00b6140c1da866f0e7e1bdc37a8553096212fc25e801703de07cc13a8529267a0f442768edb1dce3b847178e8f1caa3b742f180fb00c1005e1398033042609e404b80430a520f4427680168113198c00f83b5030207aa00fc7490dee016c39f810d0cc60ed400f80d307a63b8404486330a9203ac772859500f502260fb845501dd007e72387490dee016c39f810d0aaa1bac36f85030cc60ed4337834f079e159c13e827b003e084c1ea83af008653140628033097a18cc17c83810d6229945358a5d11d229b202dc70b0cc60ed439f86df0dd61bdc27983bf242607dc044805b0a26196437480d306160f4c6ce8ee10202042c0838d11110239540da8e2e81133d2c7a6899f05c1016e0fb80ef01120c241c0805b21de03b2077c30b07a60404085810701db1ac43de83cc81d703ac0d981a71ca903ae77281a51cb5028671b8e39033e0a8c1ad81b10b2235c407580a10926110a050c0a128dd03ae0cf80b103320d6a073ce470739039626185e8809f0e34027408d9c8e0232070c3d5068102060b0859e80df01f4040839f09da193c17780bc80af015c2ca806e800b0014377409981322ac206fc5770b01036634c86e51f8d032636a80c881af3c5c2ca8f1881ab058c2fe40d3891a29dc1d280e481a301dca2d8078811f3fb404740cd87724a147ab8830805b014c00ac01508e1009e016802709ae01ca064d213082a12dc7a580c782fe008a062c127131d02de191913503f102d665181b3035e3652059c64f0ce902be26c8552807301c41b08427061a00e2055c6b7062e0e2a012c6dd0dee0092054d0d113a5029e0d68d2081331ef422a8c1281270a2c399408f811e0784509408f967241bc509864103a629ea02fc65d0769013e003804f0cee001c02786790c16185c18090bf07123f54326805f0c96070438280a480bf001c18086790df2024a027c00700be023c04c804f014e02a41998fd50156192c01a80a526ae0b1a055c099014e001c05483331faa2acc02f808f2512013c18080af079e02ac00682f7286226c46b7807a8157001c05483331faa026405386b705e202ac37d86d124a902ae178800701520ccc7ea8099014e017c047804f06020cec9ab86d107f60f52054c09900be047c047800706020d6430882f101523f547b683d5014a1b8419d40a9860207740eb86a10661029e00383010712075431783330d42204c0eb83308133017c180800701320e2431783331026075c14c83308133017c18080af23ba01f445f851b0cc209dc7ea408f86021adc36a83a3071602cc26c891880bf42cc1808fa7000e017c047838880bf0c047d3800700be3f54047c62f1026075a02fc1810077159c1ea401f81d2159c01d4007800e1adc00f808500fa0d7c043805f06d219a47c740878e7e1e5a02fc01f06be23841808331000e021c02f88bf0cc60f3a02fc01f06be0c04198865f0cda19c402f40878106021c32f8611042a07bc1da4087810622fc183810d0d12114413d914e803f001c18086b7072a021c03f80af06ba007c30c80a90e063e3c183925707921cfc047827d2942108c086845107d2085a047c619000e0d743448702800f0c0435b80a7011e3f1c7d38169000e09644bc86e50df2)))) (q (q (ReplayFast.packedGroup 6 0x21d43e7801516b20e5c020836f011225540714015860e0052003c307005a001c18380b100f6000401986ab1456190c2bc8a0f0e4a21cc3a891bb003900ce18380b1000e15d400086ab006621847a18ffb067900ce000818100660c1c05880070aea1c8c38891bb007202a40208639108e516c068855506de00fc13382e70f720a147ad81fb008628e2019c3070162001c2ba86c700021c8c1cb80770e5221d443987cf0ea20c1c05891bb00020e5c1b78b590082001c1e792530c9228342b58a3a800f0c1c01683070162000401983010d6e3db400389dd00c2211c43487bf2092060435594a5077e0344519836f0c8e046c4a88814806700cc183802c806700040198f4d010900ce7b68041008e1d24019404793ba1aa4058803910ce1f1c0238a55008607eca1a404790ce1f1c0234085808200041e58a47011629643248084811700041e5808b1466159c1b7809b1431022e3558000810b0f3c000407b800241bc05881d91e9a009203cc2210cd65162034c003014201a203ac1d3004901ce49d89aa80c7446c016405d81423f1a029c0e1065900ee15181cb0049000e029807b0076000c000802500c63f8400c847b01fe06f2029c03b1eda0f4a027d2130bda116a001c07b0006013c01d802500ba029a027c00115620f7c000803b00a500961838470800f0c04027838d000e0094340406d8a9201ca035c6d50e4d018e0318da3035e3b92031c1b32971015e61e89b080a3170c669404d8ed6108a024c295066900fe436887b1eb100ee08980008067039c001400da4ae154a000c00100a1002e042807d0a760da2000c03f0002002c2c6803b07dd000636880008017002c39f808c8017012400086970da601e40058fe700650006026873f0e9200ec1b780510002003429180790162012400580330aae02a41348367209a21ec02b8061a1a2033a02bd057200615e4517400d8002014402687490e7e00ec1b7807901620124006800b006615541be8f3f281e54f2019c993236a2772006c04d0e921cfc01d852b06dd000602687490e7e00ec1b785230d72100c02687490e7e00ec1b783c9045a08740ed860b00a2193c03c80490002277450c82690c7220f4a2b82ff0fbe1f74351867b0d4a1a9c3db87cf0696295451e834f216217642e4800d0a661274882400181420004058804900ae273c33e81850c72282c8b48183141e15d40198835008100ce35b8033004a147c17c84ff0d15015e0588b6713261a9c2aa80a9019a15f419683cc80a301343a4873f00760dbc0588049006e0224028860b0a46025c06685790aea012c8b4818280a30224026873f006e1d2401d836f0092016c31e94c30a46025a01dc04904d601440588049007602c4802904d10da21ec38891bb201228f49328a548077012450c8061007621848dd9265141901360468f6d009a0dbc0248057000601ec108806114aa502c50c406184d6171c3228635011d015e1358051806e02243228fec809b148c0464049807e01247b68a2880934344031858d143a037c35383830092060c2ba84ad0a4220b40358f7500ea134c243905507d63e1c201804d08b6274499390e129ce21849e08a1a8093027450e806307060efc1db86a7009a274431c86bf1436193428c84950092507a026ca1d00c6148c1b79521237500ee13583bd0c8a410201ccf5d237602a2019c701000a1bea018d2891f8e024c0b19458803f4d5c0574017a7d20a9482892a70ce6113415440058e7e013400280170dbe1bdc00f80ab06460e3425f84bd04e6146401885490a461a2403083d109da01549668050806312f425f8273096e153c344806102e21b0200fc04d0dee007c79f810c803f0134002801705021b7c37586f70dea009c2918031003e0c04092401f804e0f442768ee11dce3b942ca843b003d00c6002835f0e6a048a00fc0b109da0f44770815b061a26b444080950a921b0401183190836077c0188e77242623f44778e8e802f001436f86eb0dee005c2b48032802f028c026800506be1b7c240855506ba1bac37b86f50e7e0eac00f83370076067c89880c10a0602e45d183630a2e0c042b3806d063e06041dd84bd0c9219940e48323046a02dc212805726c2478c43580730fd22cc422d8bcb011602ec200842701d60dbc01c8597002d03ae62980e58b2e2cb201dc03b07a503068988034803f030405080b9025e02c4072926f134a00d434a801f1e9503964d68ee108ae05b200fd26f134a00d40bf82e10d22007c0148d048183145c2a4834081730284340403997e22e8c3ac907f130e00e470384c70c26380a033c3d1059e0b4406081f900cd029e16d80b91cb5028e37b86df000a013439f80a30a9e503c22e86630aa2008c25b810d0d120dec05040a38dee1bac36f8005009a1cfc05186f5264e1a1c10c8d05057e153c2a58027012a12dc20d8237030e140c05340a3864a040c24b84b70219019e15c8022809b00141ae835f056a1bdc2d3403387da0c6c27540179796015c2638b3112e21d743c7876905ce05d40518d34800b005c026800501ca07c41cf80330d3e506c1e5811301ce019c1b7854f096e155428e83cf0c76192407186a90e2621a443090491e8608ac08d40e5800a0134234863281c7391c1e040e19c8e082206fce471959036e7238c8281a7391c3e940cf9c8e1562062ce4729a1) (ReplayFast.packedGroup 6 0x3a40378054802b01d4006800f006a0044003800b17fd0046009800703860042009c0030026186412794590669004e00181f50c160192008c3d10c9e000c16e94d5011a007405c8fc70cd25162007c0030d6e001c36a8f8f0dfe197400783d1038212ea007c0030d6e3e3c36a86ff0cd219ac32e860b00160d6400380bd001e06fc07883f90022034c197400f80061adc7c7800b06b2182c0e780bf00d5003603a800d000e002c070800f05c215246ae802a801f01d4029800d80063f1c181832d0ad2000c7e38305000e0c0c34f832f001605fc0048013071e00340118b4926bd0036001832f00163f1c34f800706060b846ae854702fe0024009809f1f3a003c2798d33002a11540068018802b000c699832f00160c3422d866f072a1a245a2820f0fc2194c5e282a7129a202c1a18059026a1f52009c45708a212aa005c003000e020c1af800b0142004c4d58fc70c220c1403a817f0599004e00a800700fa002c9e480a100060d7c04186b701fe059c0af811f010e0c1c03a80130a920b6400b817f076a00d468e852f0d021a54228838f2162411410a8cf48027000c1af800b0142059c35b8087060e01d40098090802b002c050800306be1adc00a8167010e0c1c03c833100ea510432783bf006a04343408451076a19b402840158016510432780a1000e000c1af8fc700d201e415d81630592073a005c3071eda006c17684ed21a6000c1af801f0cc2002c0b380110bfe26b2005c01b003e19ac0038003001619b41af8221004a047c02b8014803f3db400d800306be0084a2c802502be007a012c335052a3f1a010c00300360d7c0b380250042012469940259eda0bb427690d30006199437180111359006e7b68083060e006c1e48649130a0ed200dc07d00ea006c0b18ced0a460a7200dc07500060d7c0418007002600d400f81bf03824a2442984ed00360154331866928b200c42f38334803f01d4009803500060d7c03e816b002e01d4001800702fe007c27683d1039e032c24a8054803f0f14174401780ea193c326829c80271b5409d919a800f3db40038063022650f40098519002e193c432801e802f004c1da400780c6001c4a280a11e9a2332003c007002e00141b64017800e1ef455884550026005c8a4832f004634cc39f868701660f4427688808047184410d40178226018a009c007002e2ac42b28012802f005c0f580a0802f18bc1e78523002e0a4c7b6801f800e0f442768232802f18bc1e78003000e2ac43de828d0522004422a835f236e005a00ec37307a209b40504007860e018c003854f2876154c26d8328800f3db42a7801f1e96154c944803b27aa495c3348006803713b41e880d6802b00d406e40139562002404c400f8a1a142c0178026801b0f4434882bb1a09002600085691eda121c006802d02261adc00789b1014a04bc25b8f4b1e9a1b54a1b9213063a0d3406491310dfe009c97384130bda0e840378008801f121c7b6800d005a000408986b7003e0054220801b02f6245400e83e3002603642b780230016003c010803d13da19e2007c6f906d601fc22d80ad001d008e2488034803b4d1c0134013888215a40008113069a1b34009801f003a00845c983352192507200ec4410dc200744a4804c803b000408986b708b613bc2f5847902a9006e220801f0002044c2b48f4b1efa0bcc2a98f890d9a4da4696801d1f8e006c0618022802b007c006802d0002044c00a80d9004a115c017836d004f152406340258002007c00683f1002b007c006802d002a115c0008113069a337c01a401d8d3e1a5c25e88ed0669005601684871eda00340008113069a00d42b4845f0026007c35b802f002a1a7c34b8549156a009400e86fd066a113c038816303921c7458d402582261adc1a08605287a0bdc06a88d115d24d8422d40238a921a5c34f8001022601b4011943d1f3e116a011c00102260d34070801d8d6e140c19181cb00ce072200ac01f0002044c2a9818102fe0b8401186e501c10036016800102261adc2b48f6d090e001400681d1003200d400e8f8911d6007c37986dd002a009c2a4817f07160b3406a830300e6073c291822f292a0f24676864d093203e200ec0550172148c276401983a2001400081130d6e15a47a586d5077e05fc1118ce3003a465c18e8f8f00324b9c02f865d0cd61864429804f00221f8200ecf4b02fe000408986b7077e088c671830302f612dc0e8801f0de614ec29c8045003a13b44d692cd08ae427c1c7401d8d220bbc682400d9eda121c0068f4d0daa0f4489882bb0d221bcc682400d9eda001400081130d6e15a4243800711d6007c37986dd004e003400a817f059a0f442918072802b3df41798c4b01b6028422d82112865003601a800102261adc30283bb03021aac06a8ae9259a0392003c035000a001c18f818100be0032003c0b90a460f42000c0071eda00dc00e80250066007400380010b9602d2000c00700f60204000801d004a3db401b8015012e012c39688770f7e0acc09640338786022200ec001000e02240038f6d006e007418094a506de0ec418386ab018a005404b80b1009615e48b188770f7e205410e863f0792016a00ec01501ce010400e836f0302517200ec0071eda00dc00a80972936022200ac001000e0c1c00a8f4d016900560038f6d006e147402580811ff6)) (q (ReplayFast.packedGroup 2 0xc1c006807500061adc002800f077e0d34181832d00123b7a007cf6d060e003400283d109da01d4005800726ca00d41eb86f90cf20ccc28c94fc801b003400780790006009402e400f801a004c1e48075001e00d4003800b26ca000c008801500320d6400b9459066a3f1c33a80a1051e536c27d871a8033) (q (ReplayFast.packedGroup 1 0x48a001cf6d060e003400480030c9e002c0038551000a1a4434a8677251a00a2001cf6d060e00341d5800280133db4183800d00060eac7b683d109da) (ReplayFast.packedGroup 0 0x8003000e060403a4003800e000c07f800b21a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33460 : (runProg 6 (evenMask 217) (s33460,get4 s33460 0) p33460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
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
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h91 h96 h102 h109 h111 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u102 Z2782 102) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s33460 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R Z4793 u78 78),Z887,Z887⟩,⟨Z1762,Z6138,Z1762,Z1762⟩,⟨(R Z2690 u60 60),(R Z7151 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z170 68),(R Z3978 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1076,Z4974,Z1076,Z1076⟩,⟨(R (R Z2027 u101 101) u111 111),(R Z6454 u30 30),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R u57 Z2920 57),(R Z7568 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4230,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R Z5320 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,(R Z6690 u111 111),Z2212,Z2212⟩,⟨(R u124 Z3102 124),(R (R Z7762 u30 30) u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u109 Z641 109),Z4601,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1490,Z5772,Z1490,Z1490⟩,⟨Z2419,Z6923,Z2419,Z2419⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R Z4819 u78 78),Z926,Z926⟩,⟨Z1815,Z6206,Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z7209,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z228,(R Z4024 u78 78),Z228,Z228⟩,⟨(R Z1126 u118 118),Z5066,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 (R u102 Z2068 102) 120),(R Z6522 u111 111),(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7643 u30 30),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R Z487 u78 78),Z4306,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1322,(R Z5424 u91 91),Z1322,Z1322⟩,⟨Z2243,Z6748,Z2243,Z2243⟩,⟨(R (R Z3209 u118 118) u125 125),(R Z7822 u64 64),(R (R Z3209 u118 118) u125 125),(R (R Z3209 u118 118) u125 125)⟩⟩,⟨⟨(R u16 Z706 16),Z4686,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u32 Z1554 32),Z5856,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2491,(R Z6997 u30 30),Z2491,Z2491⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3792,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),(R Z4870 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),Z6274,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),(R Z7280 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z321,(R Z4064 u91 91),Z321,Z321⟩,⟨Z1161,Z5172,Z1161,Z1161⟩,⟨Z2136,(R (R Z6558 u30 30) u111 111),Z2136,Z2136⟩,⟨(R u121 Z2981 121),(R (R Z7686 u64 64) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z541,Z4382,Z541,Z541⟩,⟨Z1347,(R Z5494 u91 91),Z1347,Z1347⟩,⟨(R u124 Z2282 124),Z6820,(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R u124 Z3296 124)⟩,⟨⟨Z743,(R Z4744 u78 78),Z743,Z743⟩,⟨Z1571,Z6002,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7044,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3873,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),Z4915,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1977,(R Z6398 u64 64),Z1977,Z1977⟩,⟨(R u120 Z2892 120),(R Z7387 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4126,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1180,Z5233,Z1180,Z1180⟩,⟨Z2177,(R Z6626 u64 64),Z2177,Z2177⟩,⟨(R u124 Z3086 124),(R Z7736 u30 30),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4546,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5571,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2372 u38 38) u45 45),(R (R Z6882 u64 64) u111 111),(R (R Z2372 u38 38) u45 45),(R (R Z2372 u38 38) u45 45)⟩,Z3357⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R (R Z4769 u78 78) u91 91),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R u1 Z1663 1),Z6074,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z7100,Z2613,Z2613⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z895,(R (R Z4799 u78 78) u91 91),Z895,Z895⟩,⟨Z1787,Z6154,Z1787,Z1787⟩,⟨(R u124 Z2694 124),(R Z7164 u111 111),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3986 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1103,Z5006,Z1103,Z1103⟩,⟨Z2035,Z6470,Z2035,Z2035⟩,⟨(R u57 Z2928 57),Z7580,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4250,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z5368,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R (R Z6706 u64 64) u111 111),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u16 Z653 16),Z4620,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1498 u125 125),Z5788,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2425 u45 45),(R Z6961 u30 30),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,(R Z4825 u78 78),Z941,Z941⟩,⟨(R u4 Z1822 4),(R Z6222 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),(R Z7237 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z254 u38 38),(R Z4030 u78 78),(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1134,(R Z5095 u91 91),Z1134,Z1134⟩,⟨(R u120 Z2076 120),(R Z6534 u30 30),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2953 57),Z7656,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4314 u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1329,(R Z5454 u91 91),Z1329,Z1329⟩,⟨(R Z2265 u60 60),Z6760,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z3234 u64 64),(R Z7834 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z710 16),Z4701,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u32 Z1558 32),Z5954,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2503 u80 80) u111 111),(R Z7006 u111 111),(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3799,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R Z4883 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),Z6350,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7290 u111 111),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z329,Z4084,Z329,Z329⟩,⟨Z1165,Z5181,Z1165,Z1165⟩,⟨Z2147,(R (R Z6566 u30 30) u64 64),Z2147,Z2147⟩,⟨(R u57 Z3012 57),(R Z7695 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z546,Z4402,Z546,Z546⟩,⟨Z1358,Z5532,Z1358,Z1358⟩,⟨(R u109 Z2328 109),(R Z6838 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z4750 u78 78),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1594,(R Z6018 u111 111),Z1594,Z1594⟩,⟨Z2576,Z7056,Z2576,Z2576⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3877,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),Z4930,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1985,(R Z6410 u30 30),Z1985,Z1985⟩,⟨(R u120 Z2902 120),Z7490,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z367 68),Z4166,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1205 u56 56),Z5266,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2184,(R Z6642 u111 111),Z2184,Z2184⟩,⟨(R u124 Z3090 124),(R (R Z7740 u30 30) u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4562,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1470 u30 30),Z5586,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u109 (R u102 Z2379 102) 109),Z6901,(R u109 (R u102 Z2379 102) 109),(R u109 (R u102 Z2379 102) 109)⟩,Z3375⟩,⟨⟨Z811,(R Z4775 u78 78),Z811,Z811⟩,⟨(R Z1706 u101 101),(R Z6090 u111 111),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2639,(R Z7117 u64 64),Z2639,Z2639⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z908,(R (R Z4806 u78 78) u91 91),Z908,Z908⟩,⟨Z1791,Z6170,Z1791,Z1791⟩,⟨(R u124 (R u120 Z2703 120) 124),Z7175,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z3992 u78 78) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1108,Z5022,Z1108,Z1108⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z6490 u64 64),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u121 Z2933 121),(R (R Z7596 u30 30) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z440,Z4270,Z440,Z440⟩,⟨(R Z1310 u30 30),Z5397,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2235,(R Z6728 u111 111),Z2235,Z2235⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7784 u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z659,Z4656,Z659,Z659⟩,⟨Z1535,Z5801,Z1535,Z1535⟩,⟨(R u16 Z2458 16),Z6973,(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z966,(R Z4857 u78 78),Z966,Z966⟩,⟨(R u4 Z1831 4),Z6246,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),(R Z7253 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,(R Z4046 u78 78),Z281,Z281⟩,⟨Z1151,Z5109,Z1151,Z1151⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6542 u30 30),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7670 u111 111),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z514,(R Z4350 u91 91),Z514,Z514⟩,⟨Z1336,(R Z5472 u91 91),Z1336,Z1336⟩,⟨Z2269,Z6770,Z2269,Z2269⟩,⟨(R (R Z3258 u111 111) u125 125),(R (R Z7841 u64 64) u111 111),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u16 Z714 16),Z4730,(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R u32 Z1562 32),Z5974,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2507,(R Z7028 u111 111),Z2507,Z2507⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3833,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4889 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1961 102),(R Z6362 u30 30),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u117 Z2843 117),(R Z7342 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z334,Z4098,Z334,Z334⟩,⟨Z1172,Z5201,Z1172,Z1172⟩,⟨Z2156,Z6594,Z2156,Z2156⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7704 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4514,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1395 32),Z5544,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),(R Z6844 u30 30),(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,Z3331⟩,⟨⟨(R Z757 u111 111),(R Z4754 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6034,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2585,(R Z7065 u111 111),Z2585,Z2585⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3881,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),Z4945,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2003,Z6426,Z2003,Z2003⟩,⟨(R u120 (R Z2906 u118 118) 120),(R Z7511 u64 64),(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨(R Z384 u80 80),Z4172,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u120 Z1218 120),Z5284,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2188,Z6658,Z2188,Z2188⟩,⟨(R u124 Z3094 124),(R (R Z7747 u30 30) u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z620,Z4569,Z620,Z620⟩,⟨Z1474,Z5723,Z1474,Z1474⟩,⟨(R u102 Z2391 102),Z6908,(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3384⟩,⟨⟨(R u65 Z845 65),(R Z4782 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u38 38),Z6106,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2649,(R Z7129 u30 30),Z2649,Z2649⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R (R Z4812 u78 78) u91 91),Z915,Z915⟩,⟨Z1805,(R Z6193 u30 30),Z1805,Z1805⟩,⟨(R u124 (R u120 Z2710 120) 124),Z7182,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4008 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1116,Z5041,Z1116,Z1116⟩,⟨(R u120 Z2062 120),Z6502,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2938 121),Z7639,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z464,Z4291,Z464,Z464⟩,⟨Z1316,Z5407,Z1316,Z1316⟩,⟨Z2239,Z6739,Z2239,Z2239⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7795 u64 64) u111 111),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u16 Z667 16),Z4670,(R u16 Z667 16),(R u16 Z667 16)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5842,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u16 Z2467 16),(R Z6989 u111 111),(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3780,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R Z4862 u78 78),Z970,Z970⟩,⟨(R u4 Z1837 4),Z6258,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2762 53),(R Z7262 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z306,Z4054,Z306,Z306⟩,⟨Z1156,Z5151,Z1156,Z1156⟩,⟨(R u121 Z2123 121),(R Z6550 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2977 121),(R Z7677 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z523,(R Z4366 u91 91),Z523,Z523⟩,⟨Z1340,(R Z5488 u91 91),Z1340,Z1340⟩,⟨(R u124 Z2276 124),Z6806,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨Z721,(R Z4735 u78 78),Z721,Z721⟩,⟨Z1566,(R Z5989 u30 30),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7035 u64 64) u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3854,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1010 68),(R Z4897 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u118 118),Z6378,(R (R u102 (R Z1971 u101 101) 102) u118 118),(R (R u102 (R Z1971 u101 101) 102) u118 118)⟩,⟨(R u117 Z2847 117),(R Z7358 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z4114,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1176,(R Z5220 u91 91),Z1176,Z1176⟩,⟨Z2166,Z6610,Z2166,Z2166⟩,⟨(R u121 Z3037 121),(R Z7732 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4526,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u32 Z1405 32),Z5554,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2361,(R Z6853 u111 111),Z2361,Z2361⟩,Z3351⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z4762 u78 78),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6058,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R Z2608 u118 118),Z7091,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3885,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),(R Z4959 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2022,Z6442,Z2022,Z2022⟩,⟨(R u120 (R Z2911 u118 118) 120),(R (R Z7530 u30 30) u64 64),(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4194 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,Z5297,Z1235,Z1235⟩,⟨Z2198,Z6674,Z2198,Z2198⟩,⟨(R u124 Z3098 124),(R (R Z7756 u30 30) u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z637,Z4588,Z637,Z637⟩,⟨Z1479,Z5737,Z1479,Z1479⟩,⟨Z2409,(R Z6914 u111 111),Z2409,Z2409⟩,Z3412⟩,⟨⟨Z859,(R Z4788 u78 78),Z859,Z859⟩,⟨(R u102 Z1743 102),Z6126,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2661,(R (R Z7134 u30 30) u111 111),Z2661,Z2661⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z888,(R Z4794 u78 78),Z888,Z888⟩,⟨Z1765,Z6142,Z1765,Z1765⟩,⟨(R (R Z2691 u56 56) u60 60),Z7158,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u68 Z171 68),(R Z3980 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1088,Z4978,Z1088,Z1088⟩,⟨(R Z2028 u111 111),Z6458,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2921 57),Z7576,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4233,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R Z5326 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2215,Z6694,Z2215,Z2215⟩,⟨(R u124 Z3103 124),(R (R Z7763 u30 30) u111 111),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u109 Z644 109),Z4602,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1495 u125 125),Z5773,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2420,Z6928,Z2420,Z2420⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3749,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,(R Z4820 u78 78),Z935,Z935⟩,⟨Z1816,Z6210,Z1816,Z1816⟩,⟨(R u53 Z2725 53),(R Z7217 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z249,(R Z4026 u78 78),Z249,Z249⟩,⟨(R Z1127 u118 118),Z5067,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6526,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨Z2946,(R Z7646 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R Z488 u78 78),Z4310,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1325,(R Z5426 u91 91),Z1325,Z1325⟩,⟨Z2255,(R Z6754 u30 30),Z2255,Z2255⟩,⟨Z3211,(R Z7829 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z707 16),Z4690,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u32 Z1555 32),Z5862,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2492,(R (R Z6998 u30 30) u111 111),Z2492,Z2492⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3793,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),(R Z4871 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),Z6278,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2820 53),(R Z7284 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z322,Z4068,Z322,Z322⟩,⟨Z1162,Z5176,Z1162,Z1162⟩,⟨Z2138,(R Z6561 u30 30),Z2138,Z2138⟩,⟨(R u121 Z2982 121),(R Z7687 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4394,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1349,(R Z5498 u91 91),Z1349,Z1349⟩,⟨(R u124 Z2284 124),Z6823,(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R u120 Z3298 120)⟩,⟨⟨Z745,(R Z4745 u78 78),Z745,Z745⟩,⟨Z1572,Z6006,Z1572,Z1572⟩,⟨Z2560,Z7048,Z2560,Z2560⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3874,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1018,Z4920,Z1018,Z1018⟩,⟨Z1979,Z6402,Z1979,Z1979⟩,⟨(R u120 Z2893 120),(R Z7392 u111 111),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4130 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1181,Z5234,Z1181,Z1181⟩,⟨Z2178,Z6630,Z2178,Z2178⟩,⟨(R u124 Z3087 124),(R Z7737 u30 30),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4552,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,Z5576,Z1447,Z1447⟩,⟨(R u109 Z2375 109),Z6884,(R u109 Z2375 109),(R u109 Z2375 109)⟩,Z3359⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4770 u78 78),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u65 Z1689 65),Z6078,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R Z7106 u64 64),Z2623,Z2623⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3694,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z897,(R (R Z4802 u78 78) u91 91),Z897,Z897⟩,⟨Z1788,(R Z6158 u111 111),Z1788,Z1788⟩,⟨(R u124 (R u120 Z2697 120) 124),(R Z7167 u111 111),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨Z175,(R Z3987 u78 78),Z175,Z175⟩,⟨Z1104,Z5007,Z1104,Z1104⟩,⟨(R Z2052 u38 38),Z6478,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2929 57),Z7586,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4252,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1282 u91 91),Z5375,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2224,(R Z6710 u64 64),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7768 u30 30) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u16 Z654 16),Z4650,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1499 u125 125),Z5796,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2426,Z6964,Z2426,Z2426⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z950,(R Z4850 u78 78),Z950,Z950⟩,⟨(R u4 Z1825 4),Z6226,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R Z7238 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u102 Z264 102),(R Z4032 u78 78),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1135,(R Z5096 u91 91),Z1135,Z1135⟩,⟨Z2083,(R Z6537 u30 30),Z2083,Z2083⟩,⟨(R u57 Z2954 57),(R Z7657 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z493,(R Z4326 u91 91),Z493,Z493⟩,⟨Z1330,(R Z5457 u91 91),Z1330,Z1330⟩,⟨(R Z2266 u60 60),(R Z6761 u111 111),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3235 u64 64),(R Z7836 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z711 16),Z4702,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u32 Z1559 32),Z5958,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R Z2504 u80 80) u111 111),(R Z7015 u64 64),(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3801,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R Z4884 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),Z6354,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7291 u64 64) u111 111),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z330,Z4088,Z330,Z330⟩,⟨Z1166,Z5182,Z1166,Z1166⟩,⟨Z2149,(R (R Z6567 u30 30) u64 64),Z2149,Z2149⟩,⟨(R u57 Z3013 57),(R (R Z7696 u30 30) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4414,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1363,Z5535,Z1363,Z1363⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R Z6839 u30 30),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,Z3317⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4751 u78 78),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1595,Z6022,Z1595,Z1595⟩,⟨Z2580,(R Z7058 u30 30),Z2580,Z2580⟩,Z3569⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3878,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1038 53),Z4931,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1986,Z6414,Z1986,Z1986⟩,⟨(R u120 Z2903 120),Z7492,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z372 68),Z4168,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1209,Z5270,Z1209,Z1209⟩,⟨Z2185,Z6646,Z2185,Z2185⟩,⟨(R u124 Z3091 124),(R Z7742 u30 30),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z595 u80 80),Z4564,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1471 u30 30),Z5710,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u109 Z2380 109),Z6905,(R u109 Z2380 109),(R u109 Z2380 109)⟩,Z3376⟩,⟨⟨(R u1 Z814 1),(R Z4777 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z6094,Z1712,Z1712⟩,⟨Z2645,(R Z7118 u30 30),Z2645,Z2645⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,(R (R Z4807 u78 78) u91 91),Z911,Z911⟩,⟨Z1793,Z6178,Z1793,Z1793⟩,⟨(R u124 Z2706 124),Z7176,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3994 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1110,Z5036,Z1110,Z1110⟩,⟨(R u102 Z2058 102),(R Z6493 u30 30),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2934 121),Z7597,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z459,Z4274,Z459,Z459⟩,⟨(R Z1311 u30 30),Z5398,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2236 u111 111),Z6734,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7786 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z661,Z4666,Z661,Z661⟩,⟨Z1544,Z5810,Z1544,Z1544⟩,⟨Z2459,Z6976,Z2459,Z2459⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u91 91),(R Z4858 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),Z6250,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R (R u117 (R Z2752 u101 101) 117) u118 118) u125 125),(R (R Z7254 u30 30) u111 111),(R (R (R u117 (R Z2752 u101 101) 117) u118 118) u125 125),(R (R (R u117 (R Z2752 u101 101) 117) u118 118) u125 125)⟩⟩,⟨⟨Z301,(R Z4048 u78 78),Z301,Z301⟩,⟨Z1153,Z5114,Z1153,Z1153⟩,⟨(R u121 Z2117 121),(R Z6545 u30 30),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7672 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z515,(R Z4352 u91 91),Z515,Z515⟩,⟨Z1337,(R Z5474 u91 91),Z1337,Z1337⟩,⟨(R u124 Z2271 124),Z6773,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3259 u125 125),(R Z7843 u111 111),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u16 Z715 16),Z4732,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u32 Z1563 32),Z5978,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7030 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3835,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4892 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1963 102),Z6366,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2844 117),(R Z7352 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4100,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1173,Z5207,Z1173,Z1173⟩,⟨Z2157,(R Z6598 u64 64),Z2157,Z2157⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7711 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4517,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1396,Z5546,Z1396,Z1396⟩,⟨(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R (R Z6845 u30 30) u111 111),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125)⟩,Z3337⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R Z4758 u78 78),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6038,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2601,Z7084,Z2601,Z2601⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3882,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),Z4946,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2009,Z6430,Z2009,Z2009⟩,⟨(R u120 (R Z2907 u118 118) 120),Z7514,(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨Z387,Z4182,Z387,Z387⟩,⟨(R u120 Z1221 120),Z5292,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2189,(R Z6662 u111 111),Z2189,Z2189⟩,⟨(R u124 Z3095 124),(R Z7750 u30 30),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z621 u45 45),Z4570,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1475,Z5724,Z1475,Z1475⟩,⟨Z2406,Z6910,Z2406,Z2406⟩,Z3385⟩,⟨⟨(R u65 Z849 65),(R Z4783 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1735 u38 38),Z6114,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2658,(R Z7131 u30 30),Z2658,Z2658⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z916,(R Z4815 u78 78),Z916,Z916⟩,⟨Z1808,(R Z6194 u30 30),Z1808,Z1808⟩,⟨(R u53 Z2721 53),Z7184,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4014 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1119,Z5042,Z1119,Z1119⟩,⟨(R u120 Z2064 120),Z6506,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2942 121),(R Z7640 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z466,Z4292,Z466,Z466⟩,⟨Z1317,Z5411,Z1317,Z1317⟩,⟨(R Z2240 u111 111),Z6742,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3200,(R Z7796 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z670,Z4672,Z670,Z670⟩,⟨(R (R Z1550 u78 78) u96 96),Z5845,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u16 Z2469 16),(R Z6991 u64 64),(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3786,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R Z4863 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z6262,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2806,Z7272,Z2806,Z2806⟩⟩,⟨⟨Z309,Z4056,Z309,Z309⟩,⟨Z1157,Z5156,Z1157,Z1157⟩,⟨(R u121 Z2125 121),(R Z6553 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2978 121),(R Z7679 u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z526,(R Z4367 u91 91),Z526,Z526⟩,⟨Z1343,(R Z5489 u91 91),Z1343,Z1343⟩,⟨(R u124 Z2278 124),(R Z6808 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3291 124)⟩,⟨⟨Z723,(R (R Z4736 u78 78) u91 91),Z723,Z723⟩,⟨Z1567,(R Z5990 u30 30),Z1567,Z1567⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3861,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1012 68),(R Z4903 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u118 118),Z6382,(R (R u102 (R Z1973 u101 101) 102) u118 118),(R (R u102 (R Z1973 u101 101) 102) u118 118)⟩,⟨(R u117 Z2848 117),(R (R Z7359 u30 30) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4116,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1177,(R Z5221 u91 91),Z1177,Z1177⟩,⟨Z2169,Z6614,Z2169,Z2169⟩,⟨(R u121 Z3039 121),(R Z7733 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4528,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R Z1418 u60 60),Z5566,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2364,(R Z6855 u64 64),Z2364,Z2364⟩,Z3352⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R Z4766 u78 78),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z6061 u30 30),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R Z2609 u118 118),(R Z7094 u64 64),(R Z2609 u118 118),(R Z2609 u118 118)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3886,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),(R Z4960 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2024 u101 101) u111 111),(R Z6446 u64 64),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R u57 Z2914 57),(R Z7538 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4198,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5298,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R Z6678 u111 111),Z2204,Z2204⟩,⟨(R u124 Z3099 124),(R (R Z7758 u30 30) u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u109 Z638 109),Z4594,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1481,Z5754,Z1481,Z1481⟩,⟨Z2410,Z6915,Z2410,Z2410⟩,Z3413⟩,⟨⟨Z864,(R Z4789 u78 78),Z864,Z864⟩,⟨(R u102 Z1744 102),(R Z6129 u30 30),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2665,(R Z7135 u30 30),Z2665,Z2665⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3684,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z890,(R Z4797 u78 78),Z890,Z890⟩,⟨Z1773,Z6146,Z1773,Z1773⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z7160 u111 111),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3982 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1098 u30 30),Z5003,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2029 u101 101) u111 111),Z6462,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R u57 Z2922 57),(R Z7577 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4234,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5333,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,(R Z6698 u64 64),Z2217,Z2217⟩,⟨(R u124 Z3104 124),(R (R Z7765 u30 30) u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u109 Z645 109),Z4614,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1496 u125 125),Z5778,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2421,(R Z6929 u111 111),Z2421,Z2421⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,(R Z4821 u78 78),Z938,Z938⟩,⟨Z1817,Z6214,Z1817,Z1817⟩,⟨(R u53 Z2726 53),(R Z7224 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z250 u38 38),(R Z4028 u78 78),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨(R Z1128 u118 118),Z5072,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u102 Z2071 102),(R Z6530 u64 64),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2951 57),(R (R Z7649 u30 30) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z490,Z4311,Z490,Z490⟩,⟨Z1326,(R Z5429 u91 91),Z1326,Z1326⟩,⟨(R Z2263 u60 60),Z6755,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3232 u64 64),(R (R Z7831 u64 64) u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 Z708 16),Z4691,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u32 Z1556 32),Z5868,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2494,(R (R Z7000 u30 30) u64 64),Z2494,Z2494⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3794,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),(R Z4874 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z6286,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2821 53),(R Z7287 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z327,Z4080,Z327,Z327⟩,⟨Z1163,Z5177,Z1163,Z1163⟩,⟨Z2143,(R Z6562 u30 30),Z2143,Z2143⟩,⟨(R u57 Z3010 57),(R Z7688 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4396,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1353,(R Z5502 u91 91),Z1353,Z1353⟩,⟨(R u124 Z2287 124),(R Z6828 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨Z748,(R Z4746 u78 78),Z748,Z748⟩,⟨Z1573,Z6010,Z1573,Z1573⟩,⟨Z2574,Z7049,Z2574,Z2574⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3875,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1023,Z4921,Z1023,Z1023⟩,⟨Z1982,Z6406,Z1982,Z1982⟩,⟨(R u120 Z2894 120),(R Z7395 u111 111),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u68 Z361 68),Z4134,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,Z5261,Z1182,Z1182⟩,⟨Z2180,Z6634,Z2180,Z2180⟩,⟨(R u124 Z3088 124),(R (R Z7738 u30 30) u111 111),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4554,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1461,Z5579,Z1461,Z1461⟩,⟨(R u109 (R u102 Z2376 102) 109),(R Z6898 u111 111),(R u109 (R u102 Z2376 102) 109),(R u109 (R u102 Z2376 102) 109)⟩,Z3372⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z4773 u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u65 Z1694 65),Z6082,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,(R Z7108 u30 30),Z2634,Z2634⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z899,(R (R Z4803 u78 78) u91 91),Z899,Z899⟩,⟨Z1789,Z6162,Z1789,Z1789⟩,⟨(R u120 Z2699 120),(R Z7169 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3988 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1105,Z5014,Z1105,Z1105⟩,⟨(R (R Z2053 u38 38) u56 56),Z6486,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2930 121),(R Z7587 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4254 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z5376,Z1288,Z1288⟩,⟨Z2225,Z6719,Z2225,Z2225⟩,⟨Z3158,(R Z7775 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z656 16),Z4652,(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1531,Z5797,Z1531,Z1531⟩,⟨Z2454,(R Z6970 u64 64),Z2454,Z2454⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,(R Z4852 u78 78),Z956,Z956⟩,⟨(R u4 Z1827 4),Z6238,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R Z7245 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u102 Z270 102),(R Z4042 u78 78),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1137,(R Z5101 u91 91),Z1137,Z1137⟩,⟨(R u57 Z2086 57),(R Z6538 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2955 57),(R Z7659 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z505,(R Z4330 u91 91),Z505,Z505⟩,⟨Z1331,(R Z5462 u91 91),Z1331,Z1331⟩,⟨(R Z2267 u60 60),Z6767,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3237,(R Z7837 u111 111),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z712 16),Z4706,(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R u32 Z1560 32),Z5962,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2505 u80 80) u111 111),(R Z7021 u64 64),(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3823,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R Z4887 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),Z6358,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7325,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z332,Z4094,Z332,Z332⟩,⟨Z1167,Z5186,Z1167,Z1167⟩,⟨Z2151,Z6570,Z2151,Z2151⟩,⟨(R u57 Z3014 57),Z7701,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z4418,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1364,Z5537,Z1364,Z1364⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z6842 u30 30),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3319⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R Z4752 u78 78),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1599,(R Z6026 u64 64),Z1599,Z1599⟩,⟨Z2581,Z7059,Z2581,Z2581⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3879,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),Z4935,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1995,Z6418,Z1995,Z1995⟩,⟨(R u120 Z2904 120),Z7499,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z373 68),Z4169,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u120 Z1212 120),Z5276,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2186,(R Z6650 u64 64),Z2186,Z2186⟩,⟨(R u124 Z3092 124),(R Z7743 u30 30),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z599,Z4566,Z599,Z599⟩,⟨(R Z1472 u30 30),Z5715,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u109 (R u102 Z2382 102) 109),Z6906,(R u109 (R u102 Z2382 102) 109),(R u109 (R u102 Z2382 102) 109)⟩,Z3380⟩,⟨⟨(R u65 Z840 65),(R Z4778 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1720,(R Z6098 u64 64),Z1720,Z1720⟩,⟨Z2646,(R Z7127 u64 64),Z2646,Z2646⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,(R (R Z4808 u78 78) u91 91),Z913,Z913⟩,⟨Z1802,Z6182,Z1802,Z1802⟩,⟨(R u124 Z2707 124),(R Z7178 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3996 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1113,Z5037,Z1113,Z1113⟩,⟨(R u120 (R u102 Z2059 102) 120),(R Z6494 u30 30),(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R u121 Z2936 121),(R Z7604 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z461,Z4275,Z461,Z461⟩,⟨(R Z1313 u30 30),Z5401,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2237 u111 111),Z6736,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7788 u111 111),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u16 Z663 16),Z4668,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5838,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u16 Z2461 16),(R Z6979 u111 111),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3446⟩⟩,⟨⟨⟨Z35,Z3775,Z35,Z35⟩,⟨(R Z968 u91 91),(R Z4859 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),(R Z6253 u30 30),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2758 53),(R (R Z7256 u30 30) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z302,Z4050,Z302,Z302⟩,⟨Z1154,Z5142,Z1154,Z1154⟩,⟨(R u121 Z2119 121),(R Z6546 u30 30),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7673,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z517,(R Z4362 u91 91),Z517,Z517⟩,⟨Z1338,(R Z5476 u91 91),Z1338,Z1338⟩,⟨Z2273,(R Z6776 u111 111),Z2273,Z2273⟩,⟨(R (R Z3260 u111 111) u125 125),(R (R Z7847 u64 64) u111 111),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z716,(R Z4733 u78 78),Z716,Z716⟩,⟨Z1564,Z5982,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7031 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3837,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4893 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1965 102),Z6370,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u117 Z2845 117),(R Z7353 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4102,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1174,(R Z5208 u91 91),Z1174,Z1174⟩,⟨Z2161,Z6602,Z2161,Z2161⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7715 u111 111),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4518,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1399 32),Z5550,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2348,(R Z6846 u30 30),Z2348,Z2348⟩,Z3339⟩,⟨⟨(R u16 Z762 16),(R Z4759 u78 78),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6046,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2602,(R Z7085 u30 30),Z2602,Z2602⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3883,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),Z4951,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2010,Z6434,Z2010,Z2010⟩,⟨(R u120 (R Z2908 u118 118) 120),(R Z7521 u64 64),(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4186,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1224 120),Z5293,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2194,Z6666,Z2194,Z2194⟩,⟨(R u124 Z3096 124),(R (R Z7753 u30 30) u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z622 u45 45),Z4582,(R Z622 u45 45),(R Z622 u45 45)⟩,⟨Z1476,Z5733,Z1476,Z1476⟩,⟨Z2407,Z6912,Z2407,Z2407⟩,Z3386⟩,⟨⟨(R u65 Z851 65),(R (R Z4784 u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1736,Z6118,Z1736,Z1736⟩,⟨Z2659,(R Z7132 u30 30),Z2659,Z2659⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z4816 u78 78),Z917,Z917⟩,⟨Z1813,Z6198,Z1813,Z1813⟩,⟨(R u53 Z2722 53),(R Z7185 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4022 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1124 u118 118),Z5046,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 Z2066 120),Z6514,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2943 121),Z7641,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z476,Z4293,Z476,Z476⟩,⟨Z1319,Z5417,Z1319,Z1319⟩,⟨(R Z2241 u111 111),(R Z6745 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3205 u118 118) u125 125),Z7801,(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨(R Z677 u30 30),Z4673,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5846,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u16 Z2472 16),(R Z6992 u30 30),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3787,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R Z4867 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z6266,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),Z7273,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z315,Z4060,Z315,Z315⟩,⟨Z1158,Z5158,Z1158,Z1158⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6554 u30 30),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2979 121),(R Z7681 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z532,(R Z4368 u91 91),Z532,Z532⟩,⟨Z1344,(R Z5492 u91 91),Z1344,Z1344⟩,⟨Z2279,(R Z6817 u64 64),Z2279,Z2279⟩,(R u120 Z3292 120)⟩,⟨⟨Z724,(R Z4737 u78 78),Z724,Z724⟩,⟨Z1568,Z5994,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7042,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3866,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),Z4904,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u118 118),Z6386,(R (R u102 (R Z1974 u101 101) 102) u118 118),(R (R u102 (R Z1974 u101 101) 102) u118 118)⟩,⟨(R u120 Z2890 120),(R (R Z7361 u30 30) u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u4 Z347 4),Z4118,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1178,Z5228,Z1178,Z1178⟩,⟨Z2173,(R Z6618 u111 111),Z2173,Z2173⟩,⟨(R u124 Z3084 124),(R Z7734 u30 30),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4530,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1435 124),Z5567,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2367,(R Z6878 u111 111),Z2367,Z2367⟩,Z3353⟩,⟨⟨(R u16 Z771 16),(R Z4767 u78 78),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z6062 u30 30),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2610,Z7095,Z2610,Z2610⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3974 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),(R Z4965 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2025 u101 101) u111 111),Z6450,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R u57 Z2917 57),(R (R Z7565 u64 64) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4210,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5302,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6682,Z2207,Z2207⟩,⟨(R u124 Z3100 124),(R Z7759 u30 30),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z639,Z4596,Z639,Z639⟩,⟨Z1484,Z5768,Z1484,Z1484⟩,⟨Z2411,(R Z6916 u64 64),Z2411,Z2411⟩,Z3415⟩,⟨⟨Z882,(R Z4790 u78 78),Z882,Z882⟩,⟨Z1746,(R Z6130 u30 30),Z1746,Z1746⟩,⟨Z2666,(R (R Z7136 u30 30) u64 64),Z2666,Z2666⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z892,(R Z4798 u78 78),Z892,Z892⟩,⟨Z1782,Z6150,Z1782,Z1782⟩,⟨(R u120 Z2693 120),Z7161,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3984 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1100 u30 30),Z5005,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2030,Z6466,Z2030,Z2030⟩,⟨(R u57 Z2927 57),(R Z7578 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z5339,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z6702 u111 111),Z2219,Z2219⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7766 u30 30) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4618,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1497 u125 125),Z5782,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2423 u45 45),(R Z6958 u64 64),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3753,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R Z4824 u78 78),Z940,Z940⟩,⟨Z1818,Z6218,Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R Z7235 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z251 u38 38),(R Z4029 u78 78),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1129,Z5087,Z1129,Z1129⟩,⟨(R u120 (R u102 Z2072 102) 120),(R Z6533 u30 30),(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R u57 Z2952 57),(R (R Z7651 u30 30) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4312,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1328,(R Z5430 u91 91),Z1328,Z1328⟩,⟨Z2264,Z6758,Z2264,Z2264⟩,⟨(R Z3233 u64 64),Z7833,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 Z709 16),Z4692,(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u32 Z1557 32),Z5935,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2502 u80 80) u111 111),Z7005,(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,Z3491⟩⟩,⟨⟨⟨Z88,Z3797,Z88,Z88⟩,⟨(R u4 Z986 4),(R Z4875 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R Z6290 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),(R Z7289 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z328,Z4082,Z328,Z328⟩,⟨Z1164,Z5178,Z1164,Z1164⟩,⟨Z2145,(R (R Z6565 u30 30) u64 64),Z2145,Z2145⟩,⟨(R u57 Z3011 57),(R Z7691 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4398,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1355,(R Z5508 u91 91),Z1355,Z1355⟩,⟨Z2290,(R Z6829 u30 30),Z2290,Z2290⟩,(R u124 Z3302 124)⟩,⟨⟨(R Z752 u80 80),(R Z4749 u78 78),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1593,Z6014,Z1593,Z1593⟩,⟨Z2575,(R Z7050 u111 111),Z2575,Z2575⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3876,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),Z4926,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,(R Z6409 u30 30),Z1984,Z1984⟩,⟨(R u120 Z2895 120),(R (R Z7396 u64 64) u111 111),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z366 68),Z4150,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1184 32),Z5263,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2183,Z6638,Z2183,Z2183⟩,⟨(R u124 Z3089 124),(R Z7739 u30 30),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4556,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1469 u30 30),Z5580,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u109 Z2377 109),(R Z6900 u64 64),(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3373⟩,⟨⟨(R u16 Z780 16),(R Z4774 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u65 Z1700 65),Z6086,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z7109,Z2635,Z2635⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z901,(R (R Z4804 u78 78) u91 91),Z901,Z901⟩,⟨Z1790,(R Z6166 u64 64),Z1790,Z1790⟩,⟨(R u124 Z2701 124),(R (R Z7171 u64 64) u111 111),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z3990 u78 78) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1107,Z5020,Z1107,Z1107⟩,⟨(R Z2055 u56 56),(R Z6489 u64 64),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2932 121),(R Z7588 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z436,(R Z4256 u91 91),Z436,Z436⟩,⟨Z1302,Z5381,Z1302,Z1302⟩,⟨Z2230,Z6725,Z2230,Z2230⟩,⟨(R Z3179 u64 64),Z7782,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z657,Z4653,Z657,Z657⟩,⟨Z1533,Z5800,Z1533,Z1533⟩,⟨Z2455,(R Z6972 u30 30),Z2455,Z2455⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u91 91),(R Z4854 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1828 4),Z6242,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),(R Z7248 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4044 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1146,Z5108,Z1146,Z1146⟩,⟨(R u121 Z2112 121),(R Z6541 u30 30),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2956 57),(R Z7666 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z512,(R Z4346 u91 91),Z512,Z512⟩,⟨Z1335,(R Z5466 u91 91),Z1335,Z1335⟩,⟨(R Z2268 u60 60),(R Z6769 u30 30),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3246,(R Z7839 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z713 16),Z4708,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u32 Z1561 32),Z5966,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2506 u80 80),(R Z7026 u64 64),(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3830,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R Z4888 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R Z6361 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7340 u111 111),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z333,Z4096,Z333,Z333⟩,⟨Z1169,Z5192,Z1169,Z1169⟩,⟨Z2154,Z6582,Z2154,Z2154⟩,⟨(R u57 Z3015 57),(R Z7702 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4420,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z5540,Z1394,Z1394⟩,⟨(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R Z6843 u30 30),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125)⟩,Z3323⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z4753 u78 78) u91 91),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6030,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2582,Z7062,Z2582,Z2582⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3880,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),Z4936,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2002,Z6422,Z2002,Z2002⟩,⟨(R u120 Z2905 120),(R Z7500 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z379 68),Z4170,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u120 Z1215 120),Z5278,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2187,Z6654,Z2187,Z2187⟩,⟨(R u124 Z3093 124),(R Z7744 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z602,Z4567,Z602,Z602⟩,⟨Z1473,Z5718,Z1473,Z1473⟩,⟨(R u102 Z2385 102),(R Z6907 u30 30),(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3382⟩,⟨⟨(R u65 Z843 65),(R Z4779 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,Z6102,Z1726,Z1726⟩,⟨Z2648,(R Z7128 u30 30),Z2648,Z2648⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3725,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z914,(R (R Z4811 u78 78) u91 91),Z914,Z914⟩,⟨Z1803,Z6190,Z1803,Z1803⟩,⟨(R u124 (R u120 Z2709 120) 124),Z7179,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4006 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1114,Z5040,Z1114,Z1114⟩,⟨(R u102 Z2060 102),Z6498,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u121 Z2937 121),(R Z7611 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z462,Z4290,Z462,Z462⟩,⟨Z1315,Z5402,Z1315,Z1315⟩,⟨(R Z2238 u111 111),(R Z6738 u30 30),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3183 u30 30),(R Z7790 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u16 Z665 16),Z4669,(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R Z1548 u96 96),Z5841,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u16 Z2463 16),(R Z6981 u64 64),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3778,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z969 u91 91),(R Z4861 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),(R Z6254 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),Z7261,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z303,Z4052,Z303,Z303⟩,⟨Z1155,Z5150,Z1155,Z1155⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6549 u30 30),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7675 u111 111),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z518,(R Z4365 u91 91),Z518,Z518⟩,⟨Z1339,(R Z5480 u91 91),Z1339,Z1339⟩,⟨(R u124 Z2274 124),(R Z6805 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z3261 u111 111) u125 125),(R (R Z7850 u64 64) u111 111),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z718,(R Z4734 u78 78),Z718,Z718⟩,⟨Z1565,Z5986,Z1565,Z1565⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7034 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3841,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4896 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z1968 102),Z6374,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u117 Z2846 117),(R Z7356 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4104,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1175,(R Z5215 u91 91),Z1175,Z1175⟩,⟨Z2164,Z6606,Z2164,Z2164⟩,⟨(R u121 Z3036 121),(R (R Z7731 u64 64) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4520,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1400 32),Z5552,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2360,(R (R Z6847 u30 30) u64 64),Z2360,Z2360⟩,Z3341⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R Z4761 u78 78),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R u32 Z1611 32),Z6050,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2607 u118 118),Z7087,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3884,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),(R Z4952 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2013,(R Z6438 u111 111),Z2013,Z2013⟩,⟨(R u120 (R Z2909 u118 118) 120),(R Z7522 u30 30),(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4188,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u96 96),Z5296,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2196,(R Z6670 u64 64),Z2196,Z2196⟩,⟨(R u124 Z3097 124),(R Z7754 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z623 u45 45),Z4586,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1478,Z5736,Z1478,Z1478⟩,⟨Z2408,Z6913,Z2408,Z2408⟩,Z3390⟩,⟨⟨(R u65 Z854 65),(R Z4785 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1738 u38 38),Z6122,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2660,(R Z7133 u30 30),Z2660,Z2660⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z4817 u78 78),Z922,Z922⟩,⟨Z1814,Z6202,Z1814,Z1814⟩,⟨(R u53 Z2723 53),Z7186,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z225 u101 101),(R Z4023 u78 78),(R Z225 u101 101),(R Z225 u101 101)⟩,⟨(R Z1125 u118 118),Z5050,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u102 Z2067 102),Z6518,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2944 121),(R Z7642 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z482,Z4294,Z482,Z482⟩,⟨Z1320,(R Z5421 u91 91),Z1320,Z1320⟩,⟨Z2242,(R Z6747 u64 64),Z2242,Z2242⟩,⟨(R (R Z3206 u118 118) u125 125),Z7818,(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨Z705,Z4674,Z705,Z705⟩,⟨Z1553,Z5852,Z1553,Z1553⟩,⟨(R Z2475 u64 64),(R Z6996 u30 30),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3789,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),(R Z4869 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),Z6270,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2818 53),(R Z7275 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z316,(R Z4062 u91 91),Z316,Z316⟩,⟨Z1160,Z5159,Z1160,Z1160⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6557 u30 30) u111 111),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2980 121),(R Z7684 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4378,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1346,(R Z5493 u91 91),Z1346,Z1346⟩,⟨(R u124 Z2280 124),(R Z6819 u30 30),(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z742,(R Z4741 u78 78),Z742,Z742⟩,⟨Z1569,Z5998,Z1569,Z1569⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7043 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),Z4914,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u118 118),Z6394,(R (R u102 (R Z1975 u101 101) 102) u118 118),(R (R u102 (R Z1975 u101 101) 102) u118 118)⟩,⟨(R u120 Z2891 120),(R Z7367 u111 111),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4120,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1179,Z5230,Z1179,Z1179⟩,⟨Z2175,Z6622,Z2175,Z2175⟩,⟨(R u124 Z3085 124),(R Z7735 u30 30),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4534,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 Z1436 124),Z5570,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2370 u38 38) u45 45),(R Z6880 u64 64),(R (R Z2370 u38 38) u45 45),(R (R Z2370 u38 38) u45 45)⟩,Z3355⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R Z4768 u78 78),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6070,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2611 u118 118),(R Z7097 u30 30),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3976 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1070,Z4972,Z1070,Z1070⟩,⟨(R Z2026 u101 101),(R Z6453 u30 30),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u57 Z2918 57),Z7567,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4214,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z5312,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R Z6686 u64 64),Z2210,Z2210⟩,⟨(R u124 Z3101 124),(R (R Z7760 u30 30) u111 111),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u109 Z640 109),Z4598,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1487,Z5769,Z1487,Z1487⟩,⟨Z2418,Z6920,Z2418,Z2418⟩,Z3417⟩,⟨⟨Z885,(R Z4792 u78 78),Z885,Z885⟩,⟨(R u102 Z1755 102),Z6134,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2670,(R Z7144 u64 64),Z2670,Z2670⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33460 ok33460)
