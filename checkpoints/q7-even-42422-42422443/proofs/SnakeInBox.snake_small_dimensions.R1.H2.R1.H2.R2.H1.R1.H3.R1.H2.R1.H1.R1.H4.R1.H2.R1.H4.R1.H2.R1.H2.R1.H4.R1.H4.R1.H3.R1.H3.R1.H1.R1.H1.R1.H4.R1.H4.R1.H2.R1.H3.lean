import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s18819 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136351925076054) (lf 155653) (lf 155653)) (node (lf 97318390292645) (lf 7231844329804901122060) (lf 97318390292645) (lf 97318390292645)) (lf 1892579) (lf 3457387)) (node (node (lf 11476787339) (lf 1080990361923141718) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 7969849205141493235732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16175177933) (lf 126452897726550)) (node (node (lf 3825410069) (lf 1022438071625023508) (lf 3825410069) (lf 3825410069)) (node (lf 109964519030918) (lf 1153030366995988512) (lf 109964519030918) (lf 109964519030918)) (lf 16980582645) (lf 1117024660526923888)) (node (node (lf 10805772432) (lf 1022421581366280248) (lf 10805772432) (lf 10805772432)) (lf 62128917192721) (lf 3211529) (lf 12080382036))) (node (node (node (lf 1335443) (lf 112155823816780) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 7969885229540465754124) (lf 34637904994319) (lf 34637904994319)) (lf 131407277777095) (lf 3416479)) (node (node (lf 1140973581) (lf 1035953267077333092) (lf 1140973581) (lf 1140973581)) (node (lf 136351858360472) (lf 1153025968278323222) (lf 136351858360472) (lf 136351858360472)) (lf 8523735119) (lf 102266259734574)) (node (node (lf 12550627475) (lf 1022407285701640218) (lf 12550627475) (lf 12550627475)) (node (lf 13490512069) (lf 8560118003799113007142) (lf 13490512069) (lf 13490512069)) (lf 16645021926) (lf 102266259111982)) (node (node (lf 125906229502117) (lf 1044959921273897028) (lf 125906229502117) (lf 125906229502117)) (lf 64327403610181) (lf 3293463) (lf 1035953270701211748))) (node (node (node (lf 1171591) (lf 1080976069211586636) (lf 1171591) (lf 1171591)) (node (lf 8781505959233624260750) (lf 7010555459613533536270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 108807751488355205353373736) (lf 16912842885)) (node (node (lf 11879587985) (lf 1022413881831981068) (lf 11879587985) (lf 11879587985)) (node (lf 516145) (lf 7674701303260138422298) (lf 516145) (lf 516145)) (lf 132507191877809) (lf 12483657814)) (node (node (lf 2214764557) (lf 1022421579755667488) (lf 2214764557) (lf 2214764557)) (node (lf 1663115) (lf 8117423173124600873008) (lf 1663115) (lf 1663115)) (lf 141303956185305) (lf 1026916381008625710)) (node (node (lf 1384489) (lf 140753059471464) (lf 1384489) (lf 1384489)) (lf 16644776088) (lf 3350935) (lf 16912072758))) (node (node (node (lf 1253521) (lf 1035953265466703956) (lf 1253521) (lf 1253521)) (node (lf 1080961228892078224) (lf 8559982885914686996500) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1958125) (lf 12080685182)) (node (node (lf 99516071190675) (lf 1022425976594284558) (lf 99516071190675) (lf 99516071190675)) (node (lf 8338874188302428700867) (lf 8117360113933724549152) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 111830139851395718072385586) (lf 136350985551956)) (node (node (lf 12819112079) (lf 1022413883576811558) (lf 12819112079) (lf 12819112079)) (node (lf 121509793800333) (lf 7674728344649111994430) (lf 121509793800333) (lf 121509793800333)) (lf 1720444884832141422) (lf 136351925567608)) (node (node (lf 15637749925) (lf 1153002877862707212) (lf 15637749925) (lf 15637749925)) (lf 6241820749) (lf 3391829) (lf 112162669314124)))) (node (node (node (node (lf 286731) (lf 126456320278624) (lf 286731) (lf 286731)) (node (lf 130304007577765) (lf 1153009474932572172) (lf 130304007577765) (lf 130304007577765)) (lf 107598678076773038304280644) (lf 3482023)) (node (node (lf 112711552835723) (lf 136347898544214) (lf 112711552835723) (lf 112711552835723)) (node (lf 34638441930775) (lf 1153042460818767892) (lf 34638441930775) (lf 34638441930775)) (lf 15906676909) (lf 16912523360)) (node (node (lf 5973155865) (lf 1022405086409916438) (lf 5973155865) (lf 5973155865)) (node (lf 126457193447558) (lf 1153035864554209312) (lf 126457193447558) (lf 126457193447558)) (lf 16980549813) (lf 136350985601144)) (node (node (lf 11476967587) (lf 1022435875017654328) (lf 11476967587) (lf 11476967587)) (lf 132505178579089) (lf 3326217) (lf 16912908372))) (node (node (node (lf 106501) (lf 1035940071327039564) (lf 106501) (lf 106501)) (node (lf 105015240155307) (lf 1153042460281896972) (lf 105015240155307) (lf 105015240155307)) (lf 9076870068535266394278) (lf 3441023)) (node (node (lf 2214731789) (lf 1080990362862747750) (lf 2214731789) (lf 2214731789)) (node (lf 104466155454618) (lf 7010483408616565243930) (lf 104466155454618) (lf 104466155454618)) (lf 16040911023) (lf 95669055373358)) (node (node (lf 1532059) (lf 1022421579353014298) (lf 1532059) (lf 1532059)) (node (lf 14027399365) (lf 8117423167627042734118) (lf 14027399365) (lf 14027399365)) (lf 13872496543863466164280) (lf 102266259357742)) (node (node (lf 8412526040113556504708) (lf 1022438074980466758) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 102762974726246480931749908) (lf 3227941) (lf 1117019163505655910))) (node (node (node (lf 204817) (lf 16912121934) (lf 204817) (lf 204817)) (node (lf 97318524526761) (lf 8117423154432903200782) (lf 97318524526761) (lf 97318524526761)) (lf 132506789404841) (lf 102266259415086)) (node (node (lf 1543675923) (lf 1022425976460066828) (lf 1543675923) (lf 1543675923)) (node (lf 4228259873) (lf 1153035864151556122) (lf 4228259873) (lf 4228259873)) (lf 141303419347153) (lf 112161729445964)) (node (node (lf 6241394701) (lf 1022435873407041568) (lf 6241394701) (lf 6241394701)) (node (lf 51132727140365) (lf 1153035865627951152) (lf 51132727140365) (lf 51132727140365)) (lf 9445854497302812360920) (lf 12080382006)) (node (node (lf 7046766631) (lf 6493893502061884063756) (lf 7046766631) (lf 7046766631)) (lf 1810643) (lf 3195205) (lf 136347495612470))) (node (node (node (lf 1646745) (lf 1080990361923141716) (lf 1646745) (lf 1646745)) (node (lf 12148170899) (lf 7969714097152671875092) (lf 12148170899) (lf 12148170899)) (lf 1958115) (lf 9060728886)) (node (node (lf 98966046916740) (lf 1044959917650018318) (lf 98966046916740) (lf 98966046916740)) (node (lf 97926681079912863791333380) (lf 7969822190140798730272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2007219) (lf 125355869110358)) (node (node (lf 1269911) (lf 1022425978204897318) (lf 1269911) (lf 1269911)) (node (lf 8707800064226900869260) (lf 8117540274411494113342) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 141304224751857) (lf 112162266333260)) (node (node (lf 1400875) (lf 6493947545257412608012) (lf 1400875) (lf 1400875)) (lf 53332555800609) (lf 3342681) (lf 131953878499406)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483280992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907620) (lf 7010555458514021908492) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 9003074085041039229092) (lf 3252619)) (node (node (lf 918828891447050372) (lf 1117019159478976608) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515577) (lf 7305658333195195957270) (lf 1515577) (lf 1515577)) (lf 1957999) (lf 125353252077668)) (node (node (lf 14563877015) (lf 1022424877619511318) (lf 14563877015) (lf 14563877015)) (node (lf 5973286983) (lf 1153049058693939232) (lf 5973286983) (lf 5973286983)) (lf 8121147479) (lf 98967724228654)) (node (node (lf 1351717) (lf 1022424880303865918) (lf 1351717) (lf 1351717)) (lf 131955422724240) (lf 3244303) (lf 136351522422870))) (node (node (node (lf 1155205) (lf 112158642438220) (lf 1155205) (lf 1155205)) (node (lf 105015240155279) (lf 7010429358823966933006) (lf 105015240155279) (lf 105015240155279)) (lf 62129454243941) (lf 95669055447086)) (node (node (lf 5436219409) (lf 124805308178464) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 1153009475872096282) (lf 1564735) (lf 1564735)) (lf 13577312605488510992464) (lf 12081004640)) (node (node (lf 2214813709) (lf 1022435873004388378) (lf 2214813709) (lf 2214813709)) (node (lf 15638077641) (lf 7674674293757002055728) (lf 15638077641) (lf 15638077641)) (lf 141303956299961) (lf 95663954706478)) (node (node (lf 88859811120682653817520134) (lf 1022438075651555408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 66526426882133) (lf 3227943) (lf 136351522472056))) (node (node (node (lf 1187975) (lf 136347495612494) (lf 1187975) (lf 1187975)) (node (lf 132503030849681) (lf 7010438369321756573716) (lf 132503030849681) (lf 132503030849681)) (lf 9150666052579048063176) (lf 95666572345390)) (node (node (lf 12013707411) (lf 1044959917515800588) (lf 12013707411) (lf 12013707411)) (node (lf 3825606689) (lf 1153011675298037792) (lf 3825606689) (lf 3825606689)) (lf 132506789224625) (lf 11543511118)) (node (node (lf 761877) (lf 1022408385884373028) (lf 761877) (lf 761877)) (node (lf 100344827939109294114897932) (lf 7674701319752812838968) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9445854497302006923448) (lf 12080627766)) (node (node (lf 7046832169) (lf 5903624713299868942348) (lf 7046832169) (lf 7046832169)) (lf 1728715) (lf 3260743) (lf 138553766740022))) (node (node (node (lf 1006739467) (lf 1117024657037197396) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 7010510426915794632724) (lf 101716973740181) (lf 101716973740181)) (lf 1859755) (lf 136351925182584)) (node (node (lf 84023517546404981246148614) (lf 1022407285298987028) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 918844288368394372) (lf 7674701306558673305632) (lf 918844288368394372) (lf 918844288368394372)) (lf 1859795) (lf 125355869110368)) (node (node (lf 12819030159) (lf 1044959919260631078) (lf 12819030159) (lf 12819030159)) (node (lf 44535523106831) (lf 8117540284307098763344) (lf 44535523106831) (lf 44535523106831)) (lf 17249042672) (lf 112162266660940)) (node (node (lf 12550774955) (lf 7674539165976971395084) (lf 12550774955) (lf 12550774955)) (lf 1585320401323098144) (lf 3473761) (lf 126456320278612)))) (node (node (node (node (lf 1204359) (lf 138554572750960) (lf 1204359) (lf 1204359)) (node (lf 1062946280693858444) (lf 7969849200743446724620) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 65427989127207) (lf 3473785)) (node (node (lf 9961593089371192508422) (lf 136347898544224) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 136901614280857) (lf 1153022669743390742) (lf 136901614280857) (lf 136901614280857)) (lf 7584210991) (lf 126452897923174)) (node (node (lf 12416458905) (lf 1022438071759241238) (lf 12416458905) (lf 12416458905)) (node (lf 7047028805) (lf 7010555472807673069606) (lf 7047028805) (lf 7047028805)) (lf 8523800631) (lf 138550142484526)) (node (node (lf 1315106069458231300) (lf 1022425980218163268) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 1728707) (lf 3162391) (lf 131953475846240))) (node (node (node (lf 122887) (lf 112158642454604) (lf 122887) (lf 122887)) (node (lf 8781505959783715651750) (lf 7010456380421731205134) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 62129454243913) (lf 125355869380708)) (node (node (lf 14026940559) (lf 1022401787203895308) (lf 14026940559) (lf 14026940559)) (node (lf 69823216672815) (lf 7010555466210603302938) (lf 69823216672815) (lf 69823216672815)) (lf 132507192074449) (lf 125355869110326)) (node (node (lf 221205) (lf 1022407286104293408) (lf 221205) (lf 221205)) (node (lf 13758980291) (lf 1153022671488221232) (lf 13758980291) (lf 13758980291)) (lf 141303956283625) (lf 138550142746670)) (node (node (lf 8486285992611741450374) (lf 1044959922616074328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 103971162662587912732344344) (lf 3440943) (lf 136351925076022))) (node (node (node (lf 1187973) (lf 138554572144718) (lf 1187973) (lf 1187973)) (node (lf 1080961229026328744) (lf 7010456383720266088468) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 9150666052579047833768) (lf 125356406251620)) (node (node (lf 14161207443) (lf 1022405085873045518) (lf 14161207443) (lf 14161207443)) (node (lf 13356277955) (lf 6789194540624220913696) (lf 13356277955) (lf 13356277955)) (lf 8892402629997261095088) (lf 11543429204)) (node (node (lf 1319067) (lf 1022435873675477028) (lf 1319067) (lf 1319067)) (node (lf 121510062301381) (lf 7969876246530466807864) (lf 121510062301381) (lf 121510062301381)) (lf 140754468897004) (lf 12483723350)) (node (node (lf 12416524455) (lf 7674512144379207122956) (lf 12416524455) (lf 12416524455)) (lf 1810525) (lf 3457357) (lf 112162668986444))) (node (node (node (lf 10403029131) (lf 1035953265466703958) (lf 10403029131) (lf 10403029131)) (node (lf 134702591025301) (lf 1153018271562596372) (lf 134702591025301) (lf 134702591025301)) (lf 7584194637) (lf 9060401230)) (node (node (lf 2214797335) (lf 1022424877485293588) (lf 2214797335) (lf 2214797335)) (node (lf 56630687948871) (lf 1153025968949411872) (lf 56630687948871) (lf 56630687948871)) (lf 2007157) (lf 11543756896)) (node (node (lf 855771900466610318) (lf 1022431476434206768) (lf 855771900466610318) (lf 855771900466610318)) (lf 62127843434573) (lf 3514795) (lf 131953475846222)) (node (node (lf 11745452171) (lf 1153006176397639692) (lf 11745452171) (lf 11745452171)) (lf 1859683) (lf 3457381) (lf 12483035222))))) (node (node (node (node (node (lf 286725) (lf 16912957526) (lf 286725) (lf 286725)) (node (lf 97318390292621) (lf 7674566187574735667212) (lf 97318390292621) (lf 97318390292621)) (lf 1859779) (lf 3285391)) (node (node (lf 7453250302387237781643) (lf 1117019159478976598) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098977826827436180) (lf 8117423157731438084116) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 16175177901) (lf 16912138245)) (node (node (lf 5972893717) (lf 1044959918052671508) (lf 5972893717) (lf 5972893717)) (node (lf 1035937878814244998) (lf 7969930276531855818784) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16712114405) (lf 138554572636272)) (node (node (lf 1335331) (lf 1022424879901212728) (lf 1335331) (lf 1335331)) (lf 101553310987325458780586000) (lf 3227913) (lf 125356405981268))) (node (node (node (lf 1597587) (lf 112155958034508) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 7969930265536739541004) (lf 34637770711055) (lf 34637770711055)) (lf 135805324288167) (lf 3359103)) (node (node (lf 2214731791) (lf 1080989263351119972) (lf 2214731791) (lf 2214731791)) (node (lf 1116994424494424216) (lf 1153035863883120662) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 8523735087) (lf 95669054980142)) (node (node (lf 1269907) (lf 1022408385213284378) (lf 1269907) (lf 1269907)) (node (lf 14027399367) (lf 1153022670817132582) (lf 14027399367) (lf 14027399367)) (lf 2039929) (lf 1080966176828162094)) (node (node (lf 6641602578041397330052) (lf 140752723673156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 48933972254741) (lf 3326231) (lf 1080989266974998628))) (node (node (node (lf 1237127) (lf 138552156340300) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 1153018271159943182) (lf 1450033) (lf 1450033)) (lf 132506789404901) (lf 16912842887)) (node (node (lf 14027071633) (lf 1022418279878557708) (lf 14027071633) (lf 14027071633)) (node (lf 516129) (lf 7969849208440028119066) (lf 516129) (lf 516129)) (lf 141303419347177) (lf 12483657824)) (node (node (lf 270357) (lf 1022424878290599968) (lf 270357) (lf 270357)) (node (lf 1679437) (lf 1153025970023153712) (lf 1679437) (lf 1679437)) (lf 141303956185273) (lf 1135033561612337198)) (node (node (lf 2751782949) (lf 5460875833932270125068) (lf 2751782949) (lf 2751782949)) (lf 136354006106264) (lf 3375425) (lf 16912121910))) (node (node (node (lf 1384593) (lf 1080989262411497556) (lf 1384593) (lf 1384593)) (node (lf 1466419) (lf 1153006176934510612) (lf 1466419) (lf 1466419)) (lf 1941731) (lf 131950321729590)) (node (node (lf 810731505810817156) (lf 1022431474152505358) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1613893) (lf 1153018272367902752) (lf 1613893) (lf 1613893)) (lf 2023669) (lf 16912842836)) (node (node (lf 1319055) (lf 1022418281623388198) (lf 1319055) (lf 1319055)) (node (lf 130306960629901) (lf 7969930293024530235454) (lf 130306960629901) (lf 130306960629901)) (lf 14093884496544902529086) (lf 12483723390)) (node (node (lf 12416589993) (lf 5682272791614206427148) (lf 12416589993) (lf 12416589993)) (lf 16980353229) (lf 3424597) (lf 12482953294)))) (node (node (node (node (lf 548875) (lf 131953878499424) (lf 548875) (lf 548875)) (node (lf 130304007577741) (lf 6494001588452941152268) (lf 130304007577741) (lf 130304007577741)) (lf 107598678076771388835266596) (lf 3391859)) (node (node (lf 112711552868493) (lf 1035953265466703968) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772698647) (lf 7010483406417541988374) (lf 31339772698647) (lf 31339772698647)) (lf 16980484301) (lf 16912539744)) (node (node (lf 10268893333) (lf 1022407285433204758) (lf 10268893333) (lf 10268893333)) (node (lf 1646665) (lf 8560262115688654241824) (lf 1646665) (lf 1646665)) (lf 16443547829) (lf 16912842878)) (node (node (lf 11476983971) (lf 1022438074040942648) (lf 11476983971) (lf 11476983971)) (lf 131955422757064) (lf 3244301) (lf 12080627796))) (node (node (node (lf 172037) (lf 1080976068271833164) (lf 172037) (lf 172037)) (node (lf 97318524510351) (lf 1153049057351761932) (lf 97318524510351) (lf 97318524510351)) (lf 9076843046387410583718) (lf 3473791)) (node (node (lf 3288473613) (lf 1117019159881777254) (lf 3288473613) (lf 3288473613)) (node (lf 104466155389082) (lf 7674566195271317061658) (lf 104466155389082) (lf 104466155389082)) (lf 1974385) (lf 12483723436)) (node (node (lf 12550627475) (lf 1022424877887946778) (lf 12550627475) (lf 12550627475)) (node (lf 14564270277) (lf 1153025969352065062) (lf 14564270277) (lf 14564270277)) (lf 13872496543863466033208) (lf 918829986730311726)) (node (node (lf 56628540203047) (lf 1044959921408114758) (lf 56628540203047) (lf 56628540203047)) (lf 48934106488855) (lf 3309861) (lf 126455917822054))) (node (node (node (lf 335889) (lf 125351037157454) (lf 335889) (lf 335889)) (node (lf 97318524526737) (lf 1153025967741452302) (lf 97318524526737) (lf 97318524526737)) (lf 136905372803301) (lf 1035923580867362862)) (node (node (lf 1812127763) (lf 1022431474018287628) (lf 1812127763) (lf 1812127763)) (node (lf 466993) (lf 1153040262198132762) (lf 466993) (lf 466993)) (lf 141303419347121) (lf 112161729544268)) (node (node (lf 761889) (lf 1022438072430329888) (lf 761889) (lf 761889)) (node (lf 51132458639373) (lf 1153040263674527792) (lf 51132458639373) (lf 51132458639373)) (lf 9445854497302812360888) (lf 125356405981238)) (node (node (lf 3825541157) (lf 7010402336126691033100) (lf 3825541157) (lf 3825541157)) (lf 1810635) (lf 3293509) (lf 8456421430))) (node (node (node (lf 1646761) (lf 1117019159478976596) (lf 1646761) (lf 1646761)) (node (lf 12550824099) (lf 8117288049742616723476) (lf 12550824099) (lf 12550824099)) (lf 1958091) (lf 12483338324)) (node (node (lf 98966248267908) (lf 1022399588717477908) (lf 98966248267908) (lf 98966248267908)) (node (lf 97926681115943860034904068) (lf 8117396142730743578656) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 2023651) (lf 131952938975318)) (node (node (lf 12819062927) (lf 1022431475763118118) (lf 12819062927) (lf 12819062927)) (node (lf 8707854109071898132620) (lf 1153040264614051902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 141304157634800) (lf 112162266415180)) (node (node (lf 1342097980609806346) (lf 6789095450437302304780) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 53332555735073) (lf 3318163) (lf 12483280974)))) (node (node (node (node (lf 1138821) (lf 138553767444580) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 1153018271025725452) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9003056068993060733092) (lf 3408249)) (node (node (lf 918828891648401540) (lf 138553900974176) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8120639543) (lf 1153012774138593302) (lf 8120639543) (lf 8120639543)) (lf 7584211047) (lf 138553901228134)) (node (node (lf 10805780629) (lf 1022425977131155478) (lf 10805780629) (lf 10805780629)) (node (lf 7047028807) (lf 1153018272636338212) (lf 7047028807) (lf 7047028807)) (lf 8121147447) (lf 1116991675312308270)) (node (node (lf 1315073083908046852) (lf 1022431477373730878) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 1080978823225868432) (lf 3260687) (lf 16912908374))) (node (node (node (lf 1220741) (lf 1026932871938097228) (lf 1220741) (lf 1220741)) (node (lf 131404458762415) (lf 7305586271203111387150) (lf 131404458762415) (lf 131404458762415)) (lf 66527500755045) (lf 12081004677)) (node (node (lf 9731956877) (lf 1022395190134030348) (lf 9731956877) (lf 9731956877)) (node (lf 4228309039) (lf 6494001596149522546714) (lf 4228309039) (lf 4228309039)) (lf 13577312605488510992432) (lf 12081004670)) (node (node (lf 270363) (lf 1022438072027676698) (lf 270363) (lf 270363)) (node (lf 15638143177) (lf 7969822198936891752496) (lf 15638143177) (lf 15638143177)) (lf 136905775456473) (lf 138550142681134)) (node (node (lf 88859811120685952419553286) (lf 1044959922079203408) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 53332287348809) (lf 3260711) (lf 16912908414))) (node (node (node (lf 1253511) (lf 16912138318) (lf 1253511) (lf 1253511)) (node (lf 132503030833321) (lf 7969669061156398088212) (lf 132503030833321) (lf 132503030833321)) (lf 9150666052579048063144) (lf 12483723397)) (node (node (lf 14161191059) (lf 1022398488803180558) (lf 14161191059) (lf 14161191059)) (node (lf 1441185969377509408) (lf 7010510433512864399392) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 141303419117745) (lf 131952938975310)) (node (node (lf 761869) (lf 1022413883442593828) (lf 761869) (lf 761869)) (node (lf 121510062301387) (lf 7969849224932702535736) (lf 121510062301387) (lf 121510062301387)) (lf 9445854496202495295672) (lf 112162669756492)) (node (node (lf 7046897705) (lf 6789068428839538032652) (lf 7046897705) (lf 7046897705)) (lf 1728667) (lf 3293511) (lf 1117019159478976566))) (node (node (node (lf 1812045835) (lf 136347898544212) (lf 1812045835) (lf 1812045835)) (node (lf 99517816152213) (lf 6789194534027151147028) (lf 99517816152213) (lf 99517816152213)) (lf 1663147) (lf 16912957573)) (node (node (lf 83573018345606) (lf 1022408384810631188) (lf 83573018345606) (lf 83573018345606)) (node (lf 8412634141899923931268) (lf 7969849211738563002400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1859763) (lf 131952938975328)) (node (node (lf 1237135) (lf 140752723427366) (lf 1237135) (lf 1237135)) (node (lf 12322920481182758551622) (lf 1153040265822011472) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 17249009904) (lf 12080283726)) (node (node (lf 11611234443) (lf 7969687071156861091852) (lf 11611234443) (lf 11611234443)) (lf 1585320401323032608) (lf 3490145) (lf 136351925076052)))) (node (node (node (node (lf 1204363) (lf 138555109621880) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 8117423153333391573004) (lf 1433647) (lf 1433647)) (lf 57731273252903) (lf 3506553)) (node (node (lf 9961593105863866925062) (lf 16912466016) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716906541208) (lf 7674701301061115166742) (lf 101716906541208) (lf 101716906541208)) (lf 8523735143) (lf 138554572316784)) (node (node (lf 14563942553) (lf 1044959918186889238) (lf 14563942553) (lf 14563942553)) (node (lf 5973352521) (lf 8560081975002093977638) (lf 5973352521) (lf 5973352521)) (lf 7986798679) (lf 102266258964526)) (node (node (lf 99517413499043) (lf 1022431477776384068) (lf 99517413499043) (lf 99517413499043)) (lf 1728659) (lf 3211543) (lf 136351522422880))) (node (node (node (lf 188423) (lf 138552156094540) (lf 188423) (lf 188423)) (node (lf 8781442908838841073806) (lf 7010483402019495477262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 66528037642341) (lf 131952939147376)) (node (node (lf 10805715085) (lf 1022405085738827788) (lf 10805715085) (lf 10805715085)) (node (lf 12819325103) (lf 7674638252865355120666) (lf 12819325103) (lf 12819325103)) (lf 132507192074417) (lf 16912842806)) (node (node (lf 6241345557) (lf 1022408385615937568) (lf 6241345557) (lf 6241345557)) (node (lf 1679563) (lf 7305766433879904206896) (lf 1679563) (lf 1679563)) (lf 141303956283577) (lf 95665968037934)) (node (node (lf 1035920284480454790) (lf 140752723837016) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 103972048137830297584074776) (lf 3309873) (lf 16912957494))) (node (node (node (lf 1253509) (lf 131949851967566) (lf 1253509) (lf 1253509)) (node (lf 8855234388183685070992) (lf 7674539170375017906196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 9150666052578913616040) (lf 125356405981191)) (node (node (lf 7748434236364146507923) (lf 1022413881966198798) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161584323) (lf 7010555469509138186272) (lf 14161584323) (lf 14161584323)) (lf 9445818464107209818288) (lf 11543511124)) (node (node (lf 10805764239) (lf 1022438072698765348) (lf 10805764239) (lf 10805764239)) (node (lf 114912724033677) (lf 1153035866164822072) (lf 114912724033677) (lf 114912724033677)) (lf 140754468896988) (lf 12483723360)) (node (node (lf 15637749927) (lf 7969660049559096819724) (lf 15637749927) (lf 15637749927)) (lf 53332555767885) (lf 3457359) (lf 112162669068364))) (node (node (node (lf 11476770955) (lf 1080989262411497558) (lf 11476770955) (lf 11476770955)) (node (lf 828761849185206420) (lf 7010591491709087449108) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315693645) (lf 16912523342)) (node (node (lf 3825410071) (lf 1022425976996937748) (lf 3825410071) (lf 3825410071)) (node (lf 98530627489893313900199942) (lf 7674728328156437577760) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121131109) (lf 125355869323364)) (node (node (lf 1318945) (lf 1022438073504071728) (lf 1318945) (lf 1318945)) (lf 62128917192783) (lf 3547567) (lf 136351522422862)) (node (node (lf 12550758563) (lf 6493974566855176880140) (lf 12550758563) (lf 12550758563)) (lf 827491) (lf 3424615) (lf 125356808634454))))) (node (node (node (node (node (lf 548869) (lf 12483280982) (lf 548869) (lf 548869)) (node (lf 95119232770189) (lf 7969714092754625363980) (lf 95119232770189) (lf 95119232770189)) (lf 1859747) (lf 3408241)) (node (node (lf 1155085) (lf 138553900974166) (lf 1155085) (lf 1155085)) (node (lf 1098979476296204436) (lf 1153025968144105492) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16980484325) (lf 125353386082400)) (node (node (lf 3825475609) (lf 140752723279892) (lf 3825475609) (lf 3825475609)) (node (lf 1035937878814244998) (lf 8117504229121800667168) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16712114357) (lf 131952939090032)) (node (node (lf 2617548835) (lf 1022431476971077688) (lf 2617548835) (lf 2617548835)) (lf 101553901350691461164236816) (lf 3260681) (lf 131953475846228))) (node (node (node (lf 1597603) (lf 112158642389068) (lf 1597603) (lf 1597603)) (node (lf 91277957943850287122169894) (lf 8117504218126684389388) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128108608413863) (lf 3383707)) (node (node (lf 3288473615) (lf 1117018060370149476) (lf 3288473615) (lf 3288473615)) (node (lf 105015911211163) (lf 6493974574551758274586) (lf 105015911211163) (lf 105015911211163)) (lf 16175194343) (lf 95669055127598)) (node (node (lf 12550627467) (lf 1022413882771505178) (lf 12550627467) (lf 12550627467)) (node (lf 14564270279) (lf 7674701309857208188966) (lf 14564270279) (lf 14564270279)) (lf 66527500640313) (lf 1116994973847191598)) (node (node (lf 8412490009117514285188) (lf 1022431477910601798) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 51132995510293) (lf 3178789) (lf 1117018063994028132))) (node (node (node (lf 1368199) (lf 5772050510) (lf 1368199) (lf 1368199)) (node (lf 7583703087) (lf 7674701296663068655630) (lf 7583703087) (lf 7583703087)) (lf 136904835916005) (lf 98967724531758)) (node (node (lf 14027202705) (lf 1022421578413490188) (lf 14027202705) (lf 14027202705)) (node (lf 4228325425) (lf 8117423161029972967450) (lf 4228325425) (lf 4228325425)) (lf 132507057856721) (lf 16912957612)) (node (node (lf 6241394709) (lf 1022425977802244128) (lf 6241394709) (lf 6241394709)) (node (lf 51132727140421) (lf 1153029268558086192) (lf 51132727140421) (lf 51132727140421)) (lf 141303956054201) (lf 138550143074350)) (node (node (lf 3288670247) (lf 5682236762817187397644) (lf 3288670247) (lf 3288670247)) (lf 136354006106264) (lf 3522881) (lf 8456405046))) (node (node (node (lf 1646737) (lf 1117018059967332436) (lf 1646737) (lf 1646737)) (node (lf 12550840499) (lf 7010483405318030360596) (lf 12550840499) (lf 12550840499)) (lf 1941707) (lf 16912523318)) (node (node (lf 83572884127876) (lf 1022435872199081998) (lf 83572884127876) (lf 83572884127876)) (node (lf 55531042086981) (lf 7010591498306157215776) (lf 55531042086981) (lf 55531042086981)) (lf 2007267) (lf 11543756884)) (node (node (lf 1564833) (lf 1022421580158320678) (lf 1564833) (lf 1564833)) (node (lf 8707854109071898132676) (lf 8117504245614475083838) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1720444884832141374) (lf 112162266267724)) (node (node (lf 15637815465) (lf 7010438364923710062604) (lf 15637815465) (lf 15637815465)) (lf 16913244364) (lf 3473749) (lf 12483035214)))) (node (node (node (node (lf 286739) (lf 136351925076064) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 7010510422517748121612) (lf 130303739076749) (lf 130303739076749)) (lf 128108474179749) (lf 3424627)) (node (node (lf 774698310208405636) (lf 1080989262411497568) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 30239992635415) (lf 7969714098252183502870) (lf 30239992635415) (lf 30239992635415)) (lf 16980484269) (lf 1035953267681312868)) (node (node (lf 10805780631) (lf 1022408384944848918) (lf 10805780631) (lf 10805780631)) (node (lf 4899528773) (lf 1153040262600785952) (lf 4899528773) (lf 4899528773)) (lf 2023543) (lf 98967723884590)) (node (node (lf 12013854883) (lf 1044959920468590648) (lf 12013854883) (lf 12013854883)) (lf 114912656949392) (lf 3162383) (lf 12080382038))) (node (node (node (lf 303109) (lf 1117004865827668044) (lf 303109) (lf 303109)) (node (lf 105015240155303) (lf 6124985643284297842702) (lf 105015240155303) (lf 105015240155303)) (lf 9076870067985174806694) (lf 3506559)) (node (node (lf 5435957261) (lf 138553901170790) (lf 5435957261) (lf 5435957261)) (node (lf 102816283967642) (lf 7969714100451206758426) (lf 102816283967642) (lf 102816283967642)) (lf 62129722695761) (lf 112162267037772)) (node (node (lf 12550627467) (lf 1022425977399590938) (lf 12550627467) (lf 12550627467)) (node (lf 15638012101) (lf 1153035864956862502) (lf 15638012101) (lf 15638012101)) (lf 141303956300009) (lf 918829987938271278)) (node (node (lf 88858040197222780681601030) (lf 140752723689542) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1777753) (lf 3326245) (lf 1117024661063794800))) (node (node (node (lf 598033) (lf 126450683002958) (lf 598033) (lf 598033)) (node (lf 132503030849709) (lf 1153035863346249742) (lf 132503030849709) (lf 132503030849709)) (lf 136905372803273) (lf 138550143131694)) (node (node (lf 10134659219) (lf 1022435872064864268) (lf 10134659219) (lf 10134659219)) (node (lf 466977) (lf 1153042461221421082) (lf 466977) (lf 466977)) (lf 141303419314385) (lf 1080976072298594380)) (node (node (lf 172045) (lf 1044959918857977888) (lf 172045) (lf 172045)) (node (lf 100344827939109294114947140) (lf 1153042462697816112) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9445854497302812229816) (lf 136351522422838)) (node (node (lf 7046766629) (lf 5534689831825006821388) (lf 7046766629) (lf 7046766629)) (lf 1810587) (lf 3342661) (lf 8456503350))) (node (node (node (lf 7379454317793767374980) (lf 138553900974164) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824083) (lf 1153009475469443092) (lf 12550824083) (lf 12550824083)) (lf 1958059) (lf 125356808904804)) (node (node (lf 10256632912558071889926) (lf 1022401787740766228) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 112713432342723) (lf 1153022670414479392) (lf 112713432342723) (lf 112713432342723)) (lf 2023635) (lf 136350985551958)) (node (node (lf 1269903) (lf 1022435873809694758) (lf 1269903) (lf 1269903)) (node (lf 8707854107422429315212) (lf 1153042463637340222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141304157634800) (lf 1080976072835465292)) (node (node (lf 11745468587) (lf 7010456379322219577356) (lf 11745468587) (lf 11745468587)) (lf 53332287299617) (lf 3375457) (lf 12482953300)))) (node (node (node (node (lf 1204357) (lf 125356808847460) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907596) (lf 7010591487311040937996) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 9003074083391570215076) (lf 3424633)) (node (node (lf 1171471) (lf 126452293746784) (lf 1171471) (lf 1171471)) (node (lf 11511308765289750265880) (lf 7010555464011580047382) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 8523751535) (lf 138553901244518)) (node (node (lf 12416393365) (lf 1022431474689376278) (lf 12416393365) (lf 12416393365)) (node (lf 5436416069) (lf 7674701308757696561188) (lf 5436416069) (lf 5436416069)) (lf 8523800679) (lf 98967724474414)) (node (node (lf 10773348921001831055364) (lf 1022438074443595838) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 5839167571) (lf 3326223) (lf 12080627798))) (node (node (node (lf 1351813) (lf 1035940071327055948) (lf 1351813) (lf 1351813)) (node (lf 131403519221903) (lf 6125012664882062114830) (lf 131403519221903) (lf 131403519221903)) (lf 57731273498665) (lf 11543814198)) (node (node (lf 10805715087) (lf 1022398488668962828) (lf 10805715087) (lf 10805715087)) (node (lf 8523341879) (lf 7010510430214329516058) (lf 8523341879) (lf 8523341879)) (lf 13577312605488510795824) (lf 12483657782)) (node (node (lf 6241394715) (lf 1044959918455324698) (lf 6241394715) (lf 6241394715)) (node (lf 8560262142083443769540) (lf 8117396151526836600880) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 136905775456441) (lf 138550142730286)) (node (node (lf 127005338427555) (lf 140752723771472) (lf 127005338427555) (lf 127005338427555)) (lf 66526963769431) (lf 3309863) (lf 12482953270))) (node (node (node (lf 1384583) (lf 8456503374) (lf 1384583) (lf 1384583)) (node (lf 132503030833297) (lf 5903651739295679725588) (lf 132503030833297) (lf 132503030833297)) (lf 8855486620552901755048) (lf 12483723399)) (node (node (lf 10403111059) (lf 1022399588314824718) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 8560036935707285307424) (lf 4765294659) (lf 4765294659)) (lf 9445818464107210014928) (lf 16912842830)) (node (node (lf 10805797007) (lf 1022418281489170468) (lf 10805797007) (lf 10805797007)) (node (lf 114912724082829) (lf 8117423177522647384120) (lf 114912724082829) (lf 114912724082829)) (lf 1040507) (lf 12483723342)) (node (node (lf 11342766245) (lf 7010429357724455305228) (lf 11342766245) (lf 11342766245)) (lf 1663131) (lf 3342663) (lf 16912465974))) (node (node (node (lf 1812062219) (lf 16912466004) (lf 1812062219) (lf 1812062219)) (node (lf 101716973625493) (lf 7010555462912068419604) (lf 101716973625493) (lf 101716973625493)) (lf 1071986468854513834) (lf 12483338366)) (node (node (lf 1253401) (lf 1022413882368851988) (lf 1253401) (lf 1253401)) (node (lf 1026930679425286276) (lf 8117423164328507850784) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1728691) (lf 136350985551968)) (node (node (lf 1564823) (lf 1022418282294476848) (lf 1564823) (lf 1564823)) (node (lf 1712209) (lf 1153042464845299792) (lf 1712209) (lf 1712209)) (lf 141304157634800) (lf 12080300110)) (node (node (lf 11745452195) (lf 8117261023746805940236) (lf 11745452195) (lf 11745452195)) (lf 1585320401054597152) (lf 3375461) (lf 16912957524)))) (node (node (node (node (lf 1335435) (lf 136351925125240) (lf 1335435) (lf 1335435)) (node (lf 34637904994343) (lf 1153025967607234572) (lf 34637904994343) (lf 34637904994343)) (lf 108203214782563847118798886) (lf 3187075)) (node (node (lf 783705509597364358) (lf 9150621013826612281444) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 136351858458792) (lf 7969849206241004863510) (lf 136351858458792) (lf 136351858458792)) (lf 7449927759) (lf 16912523390)) (node (node (lf 14564139161) (lf 140752723296278) (lf 14564139161) (lf 14564139161)) (node (lf 7047094345) (lf 1153018272770555942) (lf 7047094345) (lf 7047094345)) (lf 7986798647) (lf 102266259013678)) (node (node (lf 125906229436579) (lf 1022435875822960708) (lf 125906229436579) (lf 125906229436579)) (lf 51133264076869) (lf 3227927) (lf 16912908384))) (node (node (node (lf 319495) (lf 112158642536524) (lf 319495) (lf 319495)) (node (lf 8781505959783715651726) (lf 1153009475066789902) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 62129454227529) (lf 131952939163760)) (node (node (lf 11879456909) (lf 1022407284762116108) (lf 11879456909) (lf 11879456909)) (node (lf 12819316910) (lf 1153018271965249562) (lf 12819316910) (lf 12819316910)) (lf 141303419363537) (lf 11543756854)) (node (node (lf 221197) (lf 1022413883174158368) (lf 221197) (lf 221197)) (node (lf 13758980235) (lf 7674701315354766327856) (lf 13758980235) (lf 13758980235)) (lf 136905641238745) (lf 1080959575597514798)) (node (node (lf 1035923583082487942) (lf 1044959922884509788) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 16644776136) (lf 3178809) (lf 12483280950))) (node (node (node (lf 1384581) (lf 16912138324) (lf 1384581) (lf 1384581)) (node (lf 1080961229026328720) (lf 7969687075554907602964) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 893003) (lf 131953476034672)) (node (node (lf 1220629) (lf 1022418280012775438) (lf 1220629) (lf 1220629)) (node (lf 13624729795) (lf 7674638256163890004000) (lf 13624729795) (lf 13624729795)) (lf 9445818464106941382832) (lf 125355869110356)) (node (node (lf 12819112087) (lf 1044959919126413348) (lf 12819112087) (lf 12819112087)) (node (lf 121510062301325) (lf 1153040264211398712) (lf 121510062301325) (lf 121510062301325)) (lf 140754468831452) (lf 125356809289828)) (node (node (lf 11879653541) (lf 8117234002149041668108) (lf 11879653541) (lf 11879653541)) (lf 6510321749) (lf 3244369) (lf 1080976073238118476))) (node (node (node (lf 13624254603) (lf 1117018059967332438) (lf 13624254603) (lf 13624254603)) (node (lf 1098979476296319140) (lf 7674674278363839266836) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 16175177957) (lf 9060483156)) (node (node (lf 5972893719) (lf 1022431474555158548) (lf 5972893719) (lf 5972893719)) (node (lf 98531217785703672605851654) (lf 8117450185926272122912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121131093) (lf 138553901547622)) (node (node (lf 270353) (lf 1044959919931719728) (lf 270353) (lf 270353)) (lf 62128917192781) (lf 3383707) (lf 12080627790)) (node (node (lf 12550758539) (lf 6789122472035066576908) (lf 12550758539) (lf 12550758539)) (lf 843875) (lf 3211625) (lf 126456320278614))))) (node (node (node (node (node (lf 155659) (lf 125356808634464) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 8117288045344570212364) (lf 97318390243469) (lf 97318390243469)) (lf 57731139018789) (lf 3457393)) (node (node (lf 9887797105876965343236) (lf 126452293746774) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638441930791) (lf 1153040261795479572) (lf 34638441930791) (lf 34638441930791)) (lf 15906676941) (lf 126452897726560)) (node (node (lf 5972959257) (lf 1022401787874983958) (lf 5972959257) (lf 5972959257)) (node (lf 126457260597382) (lf 8560226086891635212320) (lf 126457260597382) (lf 126457260597382)) (lf 16980549861) (lf 138555109507192)) (node (node (lf 11208532131) (lf 972878681226281016) (lf 11208532131) (lf 11208532131)) (lf 132505178579145) (lf 3293449) (lf 136351522422868))) (node (node (node (lf 7158066364012550996100) (lf 1026932871938080844) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524510375) (lf 1153035863212032012) (lf 97318524510375) (lf 97318524510375)) (lf 9076870068535266394310) (lf 3408255)) (node (node (lf 5435957263) (lf 138553766953060) (lf 5435957263) (lf 5435957263)) (node (lf 104466155454634) (lf 6789122479731647971354) (lf 104466155454634) (lf 104466155454634)) (lf 16175194287) (lf 138550143451182)) (node (node (lf 1269899) (lf 1022418280818081818) (lf 1269899) (lf 1269899)) (node (lf 15638012103) (lf 7969849215037097885734) (lf 15638012103) (lf 15638012103)) (lf 13872496543863466164312) (lf 138550948773934)) (node (node (lf 8412526037914533249156) (lf 1022435875957178438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 102762974726248130400632900) (lf 3195173) (lf 125356406194276))) (node (node (node (lf 1630343) (lf 136347495596110) (lf 1630343) (lf 1630343)) (node (lf 11216124826914795094032) (lf 7969849201842958352398) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 136905372803303) (lf 95666571755566)) (node (node (lf 1204243) (lf 1022424876948422668) (lf 1204243) (lf 1204243)) (node (lf 4228325409) (lf 1153025968546758682) (lf 4228325409) (lf 4228325409)) (lf 132507057856689) (lf 12483657854)) (node (node (lf 270349) (lf 1022431475360464928) (lf 270349) (lf 270349)) (node (lf 44535388872717) (lf 1153030368069730352) (lf 44535388872717) (lf 44535388872717)) (lf 136904835801273) (lf 12080283702)) (node (node (lf 3825541159) (lf 6124958620587021942796) (lf 3825541159) (lf 3825541159)) (lf 136354006106264) (lf 3178821) (lf 6443155510))) (node (node (node (lf 1384601) (lf 125352782102612) (lf 1384601) (lf 1384601)) (node (lf 12148170915) (lf 7674566191972782178324) (lf 12148170915) (lf 12148170915)) (lf 1941675) (lf 16912539702)) (node (node (lf 810731505810817156) (lf 1022438071222370318) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97926090784102505085681668) (lf 7674674284960909033504) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2007251) (lf 11543511126)) (node (node (lf 12819062935) (lf 1022424878693253158) (lf 12819062935) (lf 12819062935)) (node (lf 8117504253868195217548) (lf 8560226103384309628990) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1720444884832075838) (lf 112162266316876)) (node (node (lf 15637881001) (lf 5903651734897633214476) (lf 15637881001) (lf 15637881001)) (lf 53332555800657) (lf 3277145) (lf 126456320278606)))) (node (node (node (node (lf 548883) (lf 16912957536) (lf 548883) (lf 548883)) (node (lf 792728653582860428) (lf 6789194529629104635916) (lf 792728653582860428) (lf 792728653582860428)) (lf 9003074085041039229124) (lf 3473779)) (node (node (lf 918813498284261508) (lf 1080990361923141728) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638307581975) (lf 1153009475603660822) (lf 34638307581975) (lf 34638307581975)) (lf 15906480301) (lf 138553767010404)) (node (node (lf 12416393367) (lf 1022418280549646358) (lf 12416393367) (lf 12416393367)) (node (lf 5436416071) (lf 1153042461624074272) (lf 5436416071) (lf 5436416071)) (lf 8523817079) (lf 98967724081198)) (node (node (lf 8338730055520019054755) (lf 140752723574840) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 131955422757008) (lf 3211535) (lf 131953475846230))) (node (node (node (lf 565253) (lf 138552155996236) (lf 565253) (lf 565253)) (node (lf 97318524477583) (lf 6493920524759159963662) (lf 97318524477583) (lf 97318524477583)) (lf 1908841) (lf 3539327)) (node (node (lf 5436088337) (lf 1135043461646319728) (lf 5436088337) (lf 5436088337)) (node (lf 855786745484361882) (lf 8117288053041151606810) (lf 855786745484361882) (lf 855786745484361882)) (lf 62129454063665) (lf 12081004630)) (node (node (lf 2214813717) (lf 1022431474957811738) (lf 2214813717) (lf 2214813717)) (node (lf 14564335817) (lf 7010591507102250238000) (lf 14564335817) (lf 14564335817)) (lf 141303956299993) (lf 9150503890549486485550)) (node (node (lf 88859811084653856798556166) (lf 1022435876628267088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 53332287348821) (lf 3162407) (lf 131953475960944))) (node (node (node (lf 79791760605869320014184452) (lf 131948912230478) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 132503030849705) (lf 5903633724897170210836) (lf 132503030849705) (lf 132503030849705)) (lf 136905372803241) (lf 95666438127662)) (node (node (lf 10403094675) (lf 1022438071088152588) (lf 10403094675) (lf 10403094675)) (node (lf 401441) (lf 1153049058291286042) (lf 401441) (lf 401441)) (lf 141303419314353) (lf 112161729790028)) (node (node (lf 6241296397) (lf 140752723378208) (lf 6241296397) (lf 6241296397)) (node (lf 100344237589254090412032012) (lf 1153049059767681072) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9187586568371679461560) (lf 16912908342)) (node (node (lf 3825606697) (lf 5682263784414951669772) (lf 3825606697) (lf 3825606697)) (lf 14832787659) (lf 3162439) (lf 1035953265466703926))) (node (node (node (lf 1138699) (lf 126452293746772) (lf 1138699) (lf 1138699)) (node (lf 101716973740197) (lf 6494001592850987663380) (lf 101716973740197) (lf 101716973740197)) (lf 1859787) (lf 131953878671472)) (node (node (lf 10256777027746147745798) (lf 1022405086275698708) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 125907840311491) (lf 7305766425083811184672) (lf 125907840311491) (lf 125907840311491)) (lf 2023603) (lf 16912842838)) (node (node (lf 1564827) (lf 1022438072832983078) (lf 1564827) (lf 1564827)) (node (lf 8707854109071898083468) (lf 8560262136579375169606) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17249042680) (lf 1117004869854494796)) (node (node (lf 11611234467) (lf 7305604284502109274124) (lf 11611234467) (lf 11611234467)) (lf 1585320401323098192) (lf 3440993) (lf 12483035220)))) (node (node (node (node (lf 1138823) (lf 126456320475238) (lf 1138823) (lf 1138823)) (node (lf 1062944631225090188) (lf 7674701295563557027852) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1892455) (lf 3449251)) (node (node (lf 9961448974183116652550) (lf 131949851967584) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 136901614280873) (lf 1153018271696814102) (lf 136901614280873) (lf 136901614280873)) (lf 7584211023) (lf 126452763705446)) (node (node (lf 14563877013) (lf 1022435872735952918) (lf 14563877013) (lf 14563877013)) (node (lf 5973286981) (lf 6789194543922755797030) (lf 5973286981) (lf 5973286981)) (lf 8523800663) (lf 102266258767918)) (node (node (lf 10773348921001831055364) (lf 1044959920871243838) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 5704933443) (lf 3277077) (lf 125356405981280))) (node (node (node (lf 1613957) (lf 1080976068271849548) (lf 1613957) (lf 1613957)) (node (lf 7010555477762724118670) (lf 6493947546356924235790) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 66528037642343) (lf 12483657861)) (node (node (lf 11879456911) (lf 1022399588180606988) (lf 11879456911) (lf 11879456911)) (node (lf 8523341871) (lf 6789194537325686030362) (lf 8523341871) (lf 8523341871)) (lf 141303419363561) (lf 11543511094)) (node (node (lf 1812111373) (lf 140752723329050) (lf 1812111373) (lf 1812111373)) (node (lf 5302231115) (lf 8560118009296671146032) (lf 5302231115) (lf 5302231115)) (lf 136905775325369) (lf 95665968021550)) (node (node (lf 783718705347707014) (lf 1022438076188426328) (lf 783718705347707014) (lf 783718705347707014)) (lf 66526963769429) (lf 3162411) (lf 12483035190))) (node (node (node (lf 1646727) (lf 1080990361923141710) (lf 1646727) (lf 1646727)) (node (lf 797232803100295312) (lf 6789095454835348815892) (lf 797232803100295312) (lf 797232803100295312)) (lf 9150634525732254580904) (lf 12080685140)) (node (node (lf 12013723795) (lf 1022401787338113038) (lf 12013723795) (lf 12013723795)) (node (lf 5033730115) (lf 1153012774809681952) (lf 5033730115) (lf 5033730115)) (lf 9445818464107210014896) (lf 11543756878)) (node (node (lf 12819112091) (lf 1022424878559035428) (lf 12819112091) (lf 12819112091)) (node (lf 121509793849485) (lf 1153025970560024632) (lf 121509793849485) (lf 121509793849485)) (lf 1153060609204256988) (lf 12483723348)) (node (node (lf 11879653543) (lf 7305577262904345001996) (lf 11879653543) (lf 11879653543)) (lf 120960373571738) (lf 3375437) (lf 112162668920908))) (node (node (node (lf 9597722763) (lf 126450683084886) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 7674638249566820237332) (lf 134702591025317) (lf 134702591025317)) (lf 7584194661) (lf 138552156397644)) (node (node (lf 1677910037) (lf 1022418280415428628) (lf 1677910037) (lf 1677910037)) (node (lf 1026932878448541828) (lf 8560145022098342395936) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1108019663920054450) (lf 16912842848)) (node (node (lf 1564815) (lf 1022424879364341808) (lf 1564815) (lf 1564815)) (node (lf 53331750412365) (lf 1153042465382170712) (lf 53331750412365) (lf 53331750412365)) (lf 3195139) (lf 12080382030)) (node (node (lf 12550791339) (lf 8559982881516640485388) (lf 12550791339) (lf 12550791339)) (lf 12986944727638820388896) (lf 3391845) (lf 12483280980)))) (node (node (node (node (lf 1597579) (lf 16912957566) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 7674737324360576057356) (lf 26941189316623) (lf 26941189316623)) (lf 108203214782563297027211302) (lf 3219847)) (node (node (lf 1187857) (lf 1135033565236215908) (lf 1187857) (lf 1187857)) (node (lf 136351858458776) (lf 8117423158830949711894) (lf 136351858458776) (lf 136351858458776)) (lf 7449927727) (lf 16912539774)) (node (node (lf 7969822190145161576596) (lf 1022405086678351898) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7047159881) (lf 7305739406784581795878) (lf 7047159881) (lf 7047159881)) (lf 16712130791) (lf 102266259030062)) (node (node (lf 99517413531813) (lf 1022438074846249028) (lf 99517413531813) (lf 99517413531813)) (lf 51133264076821) (lf 3277079) (lf 12080627808))) (node (node (node (lf 581639) (lf 9150621000632472748108) (lf 581639) (lf 581639)) (node (lf 8781505959783715618958) (lf 1153012773601722382) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 108807456308923179341512744) (lf 136350985658488)) (node (node (lf 14026940557) (lf 1022408384273760268) (lf 14026940557) (lf 14026940557)) (node (lf 516153) (lf 7010591495007622332442) (lf 516153) (lf 516153)) (lf 141303419363505) (lf 12483657812)) (node (node (lf 761883) (lf 1022418281220735008) (lf 761883) (lf 761883)) (node (lf 1663171) (lf 7969849220534656024624) (lf 1663171) (lf 1663171)) (lf 136905641238713) (lf 95665968119854)) (node (node (lf 1035923583015338118) (lf 140752723869788) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14564262040) (lf 3277113) (lf 112155823800374))) (node (node (node (lf 1646725) (lf 8456421460) (lf 1646725) (lf 1646725)) (node (lf 1080961229026295952) (lf 8117261028144852451348) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 109412288176133264657432618) (lf 16912908421)) (node (node (lf 10182981044251920580612) (lf 1022424877082640398) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161600707) (lf 7969786161343779700768) (lf 14161600707) (lf 14161600707)) (lf 9445818463007429755056) (lf 131952938975316)) (node (node (lf 1319063) (lf 140752723410980) (lf 1319063) (lf 1319063)) (node (lf 130306155323533) (lf 1153042463234687032) (lf 130306155323533) (lf 130306155323533)) (lf 139104597410012) (lf 131953879056496)) (node (node (lf 12416524453) (lf 8559955859918876213260) (lf 12416524453) (lf 12416524453)) (lf 6510321741) (lf 3342673) (lf 138552156831820))) (node (node (node (lf 10403045515) (lf 138553766740054) (lf 10403045515) (lf 10403045515)) (node (lf 1098979476296319124) (lf 7674701299961603538964) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16980517101) (lf 9060483158)) (node (node (lf 2214797333) (lf 1022435872601735188) (lf 2214797333) (lf 2214797333)) (node (lf 98531217821732469624815622) (lf 1153029267484344352) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7852564565) (lf 126455380951142)) (node (node (lf 794657) (lf 140752723509296) (lf 794657) (lf 794657)) (lf 62128917192777) (lf 3178761) (lf 12080300116)) (node (node (lf 6862972516324592599178) (lf 7010483400919983849484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1876195) (lf 3342697) (lf 131953878499414))))))
set_option maxRecDepth 524288 in
private def p18819 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x180e0188ba68bff00c45cd4453808e114a22cc1e308b10dce24e83728bef00ec5f945f3808a2fd22f5c5550be510261fd8408832f00b40cb4193805a064a174c02f05d10b9e01782e6810f00a404340f1807603c2077c03b01dd03b601d80ec81bf00ac06f40978072025a04cc0390131026e01c809a835f00f40d741b1807a06c20d6c03d03590bae01782ea833300b40cc41b3807a06ca17ec03f05f90bfe01f82fe85f700fc17d45658aaa15922f0c6210bc117a631085f68b67180c2d945938c06164a2e8c6030ba116c630885b08b3b18442ce445f8c12117a2f1c6090c0d177e30b86148b9b185c2f145c18b8217322eac5c10bfd17262e085e88b7717042ef45b78b8217522dac5eb0b7516be2f585b48b5717ac2d540118c3e00422c4c61f0b9107ae30e81ea8b0f18742d744e18c1e13820f5c5b703d5013e2c4804e8b03161c027457f8b02013a2bbc57f009d00462bb801088170fec205462588061892214c40108512f260f68be4977307545dc4bbb808a2eea5e2c3ff179d2ede0238bb6977b07c45e44b8389422f12071c03301c506de02281b6837301140dc41bb808a06ea0dfc045037d0c2602383088607011c1814301808e0c02183c047060d06f602281bc834b00d40d2470387c62e0a048c0310121023e018808e831f10140c742e188060b82074c03301d1039601980e4813b010404e442d880210b2079c04301e5024e018809281cf00cc07340eb806603aa208c3ff0821104e1ff84128857100421544278802109a0d1c0350345069e01a81a6835300d40d442f3806e0bca178c03705e10bde01b82f685eb00dc17a441587fe1052112c48304491a9e0228bcc860b1c0c12286a685bf0c1420182df09ed1a7627b80db08e211bc0418bc68d2707b405c80bf04762e64109468f89ca13ac2a446898082011411d467b880a11c40d382128ccb292c10f8b2a8aa72af40988a128aa3154427185528c9b046c0c04625864a0cac17045038802140a2fdc2bb1779176e15d85b983ee2ec22b3c137123d147601980350a0a2e22281c4470a3e10a224fca6d141204dc558441d888e103e25284d6844f18242ed41e983d21904112c031006a09340f6821283d3089c22386930c9a127c2178037081e1a3c1fd85030cca14740d5841d0bf6185c2dc81e90ace19020f4c64d00b200c401a805d0486095c11281e9042d188e23684da8acf00c401a82188a1b070c4b84503856e1a72214c4a50851089e113869c87df0f6c1f742278a06129c11384d48a07089c26a84df08da1432113c05900be089c1c6440f87fe103a113c6890cf60dd419d8226881f140c225840e8a1b0164018803500ba085c12b422789421554018803706da188c24d85670ac21a4c15b850d0802111c25284290c9a135c11384748c470f6431186250bda0ef22fcc6090bf1160e3088583009d2fae0278beb03252fd611681b897db2fbc5f6854c8b3318742cc4bed82322fb2305c6210c16138233cc371075619e25f9c0c901dd183630b860d09c1163630e858c97e30ad43dd4bef82362fb6060806c832b013c0ca8beb8b4e16025f4c041048116a630885a897cf04740364be5849a2f8e253823c8a2b2f841eb847507360e640f981ef004d107e5e3847487fb0ff420f449b8a2a126c2b04be188de13c41eb4bdf83c60a8a5eeca8302862bd25e5c32d00d92df65bc82ad16fa09ac5e54bdb88fe15ca2c2c585009d2de623981fb03fa2de25ecc4950ac1180625384da88bf180422f4bd786f212d25eac1f708e92f4e2aa85668be714642b245798af217ca5e8c4950a3215821e0c12905590ef60bf83f284bb0ef403483c084b3097403182588ac7155428a849b0ac52f3e0ed81d508212f36200840503712f2e1368341067e009a5e4c48d04212efe5df8628978f100c2028026978b145c2b045d98c121762092c121024a009a5e1c495178315542b14bbd83ee2ef25dfc6170bf5107e17c841e977b04a415745618aaa15822ebc6230c4a175a5ddc1b7095206ea5dcc045036e12a45cc45858c0616125dbc2d906050a1601a81d5030e069a13dc27b09d20a125dac0c103012ece06980d109ed2ec613282a6961700cc28280ea960f2c1c585831d16052c1e18f831b160d2ebe019811500d90b7602382dd0601114e2298307175b0c841918364975707c423a4ad5838a074456a4ba9808a076403640e3819e038a5d3c08d011e2e960f6848f17470cec23a4ba186460e425cfc047064e01b2588cb11095e2c225cec2a1053614141414b9b811a023c247821088b3150c26782a100d21162046c0310119169e30f85a69733075402281870375283e05d80c1141d2e5e02281d70379173e30e85ce972b07c410b8211055a01e405e808e97271214283855897230cc40364b8b80c20efa42bc17f07e10e3e0918127004d0e2e1c58065071d15f6454817f10ae188c440857d0bda2e2a5c7c3df171b0ddc1f94b8b97160fc41d7886897170f744344b8984ca0a0a1f7c3af07dd2e1e1ff840e970b0cec1eb48578aaa220442b8517094215825c1c48b0676157c2e2c4e707ad15ee2bd85c497032dfc2f642ef879a0ab214fc2ef004d0a7614f80670539170e2e18b7f8c4a188a5bec3d709ea0ab25bdc3db074d2de61eb83990736009a229c2dd06110dce19b82f906e51146228806b08a5) (ReplayFast.packedGroup 6 0x242466e894907561dfa68ac48d09ca157c44782751a2a341c1ae838a9a3300ac01788f89a2b223c13a8d15040e341e68c81431a0d34664778d17829a22ea68ac88f04ea077c6848401080a06ec20088f5129a251c4a2893b127a106c257857c91eb050c47a4d13802e01440474d1184ea223a687c1e305413436200840306460c0a685c077013934262008403189e0c0a683c147116925864b0897d038a25c24b0c1d103922582682c32519ad23d616788f49a0723fc1f688fc9a03250c097892a99ff23ec1d588ea99fb018c03082a299f701a403582a291030ffc2008879110610ec4404cf9822603aa432c865086221aa414c82d105210cc4134cf7819e03a267ac4070f49332e23b86048c0f148c1ff84011996181c0c0806900ce115c4c68cf385261d22678c32919b133061ff840103ce115c03482a2911f0ffc2028cc0911b262c29289b691172234445843b111d22362198437111926164c28983068e230a677c01b011d33b6203894299d70274674c2bd02f1339e01f803b12253396047807917c1263e4e089bb0a4a263a671c401080a06ea670cce107da0fac4db4ce193620fa44d74cdf93460e8c4dd4cdd92860e8c4a44cdb84aa136a66cc3ff08060bd266bc40108060c0a66ac21f048d334e4dd89b507da253a668c35906520bca667c25303ce135a666c28b121132ce0198cb29997016402d8180998b04540754cb999723312664ccc9119e05044804cc9828a052445a4cc589d613943038cc5030232bc2a74cc787fe100c19582f492ab25542038982998b181c3264cb99972046402c8180996b26f409a8cb4998702fc1c64cbf824e32fa660c1df034d32fe0918bc6997b253c4c782d112fd32ee12682bc9973181c63b4cb7849a135a65ac935137a05140a4890311a232ce0678cb180f22f1a657c3ff080201a403384548c0f018c06080bb0c0d32b6031818099570cc426880c5072132a6283855e994f12542878bc09837142c60d4ca588c2119c11e4ca3822203ca650c2d905e9327e0ec81ba8217033408580f2993b02f40464c9b89de13a45c382d90855326613581fb054d1cae1be837b0e55325e2478216881313ec2044c958a6214ec27b4c0f8186303a176c481070e0bb41b44c81876e143c64083f0992703043264c17856a17ac1498c170c5130be2808c2e9923129422384d489bf11fc61544dd89be118426e4c8f89ea0f241e98b79055d06560e6819495bb2b7457882c515cd32362458c8b87c6157a270c1dd04ad117e22f84e08963125423c837d0961322621782430965321e2878560990b079c1504c8389de09f2302cc830c5512260d08489042117a62f4860498af315c314440988761022309c5e90c25320e2f184b299032e042b04c1b8912306a2bec57d111d14f629e853309ed31fe5d985b481b3088c0d640d781e6036406b84f68b2b16dc2ca436f898a15da1b3c46108d60da21b1c36f08ca0d9a1abc36306ae11d23dec26b03f60ab22dac11301c9166620d81ae898b166407644b9898a12e423a45a38b6e168a123c5810b6a091a21ec2b705661ef20cac03d005a06140ca81af0b0e16942bb843d032d31f6198832f00d601a4150829b0a0a152263dc0bf072131e6076800d035931de08c818098df12ac6374c75864e0c1a639c11b18e21bb603281808db31bb41db83b50db11bb637083af0dd931c608d83c4887301a40c04195805a10e4218819498df030412f8067030131b605d864c98d703141c8806b04bd31a623284730421319e24685090abd0d561aa835f08e9319619d836a98c707540db4c61819e039262fc079011d317614581850361316e0c5806709d210440db805300b6019c0f681f9034609a40134c5983ba069a5e5c0371795003e2c2804f0b3e16dc078800f05f517861d385e10c25315e2ef852898ab0c6c4d94c53822a0a0a4d3c9a712da106c4dc4c51814e16ae2d58580989f01a403582a0989b018c03082a0989701a41504bb786422eda0c9c1850325312610381a497a72f4c623cb8107e5311608b80ea988707c41554c4189d20ab261fc1bb047530f605d8092987709941574c3986ee20da61bc57907e130d60e68584881711ec2054c3389461cf2618c7e906ee1f72617c48d0ab130b603080e4985714242ac4c2983da0852613c1ed047930960f6847488170b94205452b852614aa611c4871843142c5c34c1f80ee009a60ec2650559306e0d08410983309941544c178bbe14aa60ac20104f5304e2c18590982301ac03383c6981f02ec1b44c0d83b206f220fc12d02560a9420f4c0b80ca0bca604c11905410e4e0308392980f099413f4c058342122420a4c0380c20f1a600c517075e15945ffcb8107e12ff613284f697f707c45d84bf980f602325fbc19b04212fce1da83f08857109c215846109522f145f981b697eb12a42134bf3830e10425f2c2d90601179623d83af09fe0e541ed82e5074e0d342ec85e4979f2ecc13880e685cf0b9c2e0804e979b2c3458083ab151d187e242861e974f077c1504b9b83ce11525bdc5810b5e06b2349c23d047e07d40dd458f85ca0ebc1ca84ff16f50046008858e8cf703c4310c5990aed187e2838b868c3b122c2ab461789160f8c2ab437386ee0dca30ac5010a9518460f284548a4f13f41db85268c1f0ec4293460984961a4a303c3ff0cf5)) (q (ReplayFast.packedGroup 6 0x156408f85690abe1394275838105ae11c462c84f309ca085c0e58d0901d2039414c827c870311c462c84f309ca150c65780e504fe0e5a16bc38105ad0e5e06f81cb1a110e0607480e504ea0bae08b854e85af0f34684428d92620fb449741eb826624d20e5cd131961037e23880de8333028c471406f891a13942ac811f0ad211c4279806f033222043a5827e833311c462c8cb881bf085c448821480df123427284710abe0ffc20180df042e01bc43d894280df037c49c848d09ca15642388c59023e15a41088217017a072c4a681cd048622c4291855f09e60fe42008405080e0c641c081e30a8a097c4a4821b0ac60a0c0cc81bb0b4a16b449d858d0b0e17542e08185035e11042cc81ad092610644a280471a1a251c256806f178e023c066834312120ba4175828d00160e5c16b83a103d6117a037c21b00de01dc46c80a7012d158e148847109e60ffc20087a10f4e1d7415382b105a6170c2b14381929a0c6449c8407039a00b4238821718b213ac27983ff09ca24fc13e854f188a1e8c32d8797033223bc2d381010eba15fc5ca8381106d072e49c802d07fe100420285430c22150465781e5173e24fc18583311292097c4a281cb128e042401f82bf128217cc118893b11b231440c940df891a13942ac811f0f52081c49e80df129a150c3d240df9066250c3d48207127a12342728559023e11c462c855f01be1e96165893e8b2f12bc4a340df863207440178401111e1514435827512922e6447783a3127604e401e891f00f21e9406f85970b0a027c058808f106f0d744a348338f52081c49e848d09ca156408f856907fe100420182f5065a0ca4190894d128e25145cc84af1276106c2be47a9891a11c410a88bb11221ea413a88ea8f5312342388215048622ec2728559023e15a4275846f09e60ffc200827f0f5225242a7842f0c220c9c1968331128a250c4a38369068e20cc41ac10b121120ce1d58835107220cc41b84931996126a3d4c1170f5121ae13a854511de040c4a44861886e21823d2c0c701922f1c02189088eff03dc06480ec862b346c4d083151365143668f850d12b916ae26784508373041c07f88fe823f1dfc0dc8b070f4a11c4246811f0b56085c0ee82148b57123408f805509ca06e42ac8cb30b56077447a45ab88e208441298572823f1234272855f0efe047c02885ab07c6317a2d5c05300321234272847109e60ffc202821710d6069a08fc3ff091a13943bf847109e610144c6811f00c202f410b81a718c209fa08fc48d0efe16ac0dc817b08e231640368cf500f232cc5e380d504ba047a67ac77f03720b340a388c298b300d401882168b5731640dc877f091a13942af805700ca01ac1858cf5131a051c0a185ab059a230a2d5c4f307fe13941038c5f196609f4478836106ba346448188f711fa23e40e58407020a02bc32d85aa931b11c427983ff080a139410a82111966263267ac1b90efe0b3467a47a5837231643bf848d09ca157c67a8d0909e60ffc20184e5028e04cc45c8935040e21ec13e89211256311420389310a4a1e9267ac133124d31660dc877f091a13942ac83ff080211442678b07859a0b3c4ba489187fe101462c4883822e0f1a435c0e504fd1ea607280cf027a247a376c0690dd906e612e81b88f0702c405288e283731dfc24684e50abe0ffc2008405080606e43c182f500ca01a4035832d06421ea42f98181127e25244a6893b128a149420d886b11220ebc44147a988060ffc0dc82f500d201943bf87a9030224fa3d4c7a90371263613f81a68f530ffc20182f500ca01a43d4483f87fe100c43d47a983020afc4a0478388e20ffc201887b04291d2e6938113176a08520dcc48d09ca15640dc85728e5f0304389c1130301181e0b18240837334843bf848d09ca156427983ff08021014267825309a6095412681b90e5e0604086811304fe069c3038989130623dc4c683a312aa1e0a303c4f309ca09fc1ff860712b226e44ce896d122e101c145874a8c0f181c389874d12ce0a2c48846078a4a181c1db897112360a2c3a3471388021e1c3a687a90e260e8c0d588f28e5f101420081b908de0ffc49f8949128625344a38b071276042401781d30a4a00f467a8c4911760da405683470b0a20fc39785bf03560a5267ac4f307fe139449c827d19e934863bf848d08e208546908d151a4f044c692c0bb03013486246847104221dfc27284f307fe101413f81a700c6019c0c08d15927e0b2c49e477f8efe312e20083ff03ce312c22b4cfb86ba023a3bfc48d08e213942af85591102345467d877f1a42134c1ae80bf0422317c44782751a47247c09c88ee9a43123423884e5110233ec3bf846909e6348268accfb091a13942ac84710abe22043bf846909e63454690c4d903c6081c629c29d18a60a8268fc1cd039225422d5c5ab03313476017802d12ad346e18e831913352fae0c28bea9a2b11c4269835d017e084462f888f04ea34260a1813311d933ee2468471042e220444782751a0d337605480af119523ae0a688ee910304640c080c1017608523bfc48d09ca157c2388d091a2a084410b81e30efe0454150487b86c20bda3bfc4f307fe100c272828319f60a8c08e810f0efe0d84179477f87fe1dfc0a188fb120623ac47c88ff11e20eac203888110fa10dc43d477f89ca13cc14188ef128a) (ReplayFast.packedGroup 6 0xab415882630a46097427e879f0f1a15542878d3d17820e541d88627130e182a142c1f117aa129c1268d4d0682329c10a87a10c0608ec05f8b99050a136c69c8d329077148c2b785e10e920f9441d8b5e8dcf1b9c3b545e18d6e35846bf86b718ce0f643a487db0f6e1fe41ca83b11b0617826a6c24d1a991b9e3cc83790eed1ade27e86b70dce35e437c483b87c220ea5afc523053a33cc5af4bdb8ab62f6c2af4d8385c60b9460288068d4b1a943794d81817631da6a5c1ed090609346a54c8b82521c0a3a4cc8b09fa36043a48c1707621e326c0cc8b0f3d1d26645874896bb148c1d8825d16b9322e6458d7f9afa358437b4c8b891614246454d7d89fa20443db8d790ff135ee2508bc09af30ec460b4d3d894634f25d2c4a7174934f6250873097ab129c5ea412d894e34f2095c12d02562f1a6bbc5090c2d35d61e6894a9ae7110c26c45e189fa17842894d7185ca201a352c2450d4935be62681809adb05344f34d6b989a31da612c48d00de3092208c245082114ae2f185f0882b00dc01a84148a27144c2954d6980a2009a6b1c4031161183e1d8860f074f358c1d34d6780fa02426b2cd2109ed2cd65708b349ac710bc1718b869ac304a42854d5f83ee0aec1554d5d84ca35126adc6fb08621bfa213c51f084d356627484ef0a9d10b60228047085916ce0d685b30b3d2b865708b409aaf0b141688af49aab0d0419f8d21004e066c13e40e78a62039a570c2c715c1183e27e860e9aa7006c072460f8a22183a6a6c1ed1a9a352c5dc8210831f099c0f7818e9aa300d4018820e8c2713f41728d370c2610226a7c2cf05822bd223bc2e508ed2e8e2408ba297af019c0308256966729d455c813714212a9608a8c608a1707c460e4497892e2f5a0cec50b033917a603e808e89672cbc1678ae488ef11dc21d84090bd212ca243c0bd0125104624c84b2833b121c5c3819d082127ee552813d13f52ba605f8cfa95bf2ba416282c715bd10de21b88a095d32ccc1648ae89a9b08543d182369a9708543d18c269a9303141304d4785420a0214fc06703b20394140419d833a0a7a6a2c1f705760aba6a1c0790121320e24184da89c7138c6414bf783de2fda302c2450c09350619d8481083d34de21d85131a6d34fe629827c831f066c0c74c578c0a143c1658c56994f120c0f8821098af10ec62b8ca68c0b125423b8ca70876181269ec1ed090611d2430c43b10c10b9e18682e6998b03ec66240e7822a039a4c6c4631319305e2878c1685bf011c16f4d35863e34d262dc46718b5001607e80049a3f0f8c68f45d5814e1752043c0ab010d170e18c85c28ac703f42b141cb8062072a667c483199d16660e485988b1302f42c440f183c203c267ac33d19e91e8605987a091eb076c47a41938386064a176c33905d9102623b84089893077462445f781ee17da2f9c1d70be516b603b85ac9a77044c6304081816e0202650c3211941342e0598d0a980b142c6024be586422f925dcc187177134e622284430ae534861348d209a6f0a4c2944c2f849a30a25f3c569185d17f60f18be68b1307741038260801f0454007440d817e024a196c5890bf9047e191830681e30cb4206400f823e09da002c3ab019603c2000c03f0756003c00280010b3e03c2610c03b01fa160a0d1c1a3184206920cbc1c9080e065a69ac1d30212160a699c48309b134c605e8cfa9a5f030c0c04d2d817e0d7462f4d2b88c211b41084d29818619321fcc1e507f12f165e281ba9a43099c0134c63830e318a05cc0b907190d3619b834c9807139c276854c847f01946014237847e11b411b4d1f8676122c66d84e70abd32a62428ca886c70d8c1b24d1b8226039463080d307ad33ee03c808c99eb02240f9808286c7123c046836299b705641eb45e78b0a179c1dd4ccb8a4a1e42662c295098a16f265cc06b00ce0efa656c067195932c6102847498a306140d64c3586aa023a5d9c32500d9175603a85d4972b02fc67d421982360efa107c20f08ce08622d1c0f10b460bfa5c8c11b05b5103620684569717105c0dd49cf803602324aec023060523d621281ba91d7047415048b1865a0bd2440c361011d0f0e08e854706660f0a435c0bb01190b6616c832105e120e61ad838c906f0cac1df483383ce01b23d4c1d905351e96225847d09ad1e8e03b80b3011d1e8615d8d0a8f2f033465143c5865e0f123aec0cf0925005600a801900d9004e009801700d91d2e3a580e484ef2ecc072426f84ee09bc27b474b96162eca173c03f05aa0b9a13cc1e708ad039e073827104f213da03ec07b00fa11d232dc223012d17561b880988b870b5420d82fc8b83120c66d45ad8166023216dc031017601b211ac2db05ed08ae115823508e9158e1d580ee836316bc0d844ad805a03f401d831f1869124e08b80e488bf01945c544418386065e0c28196800b17442c2800505f50206040822b01390fe60628b90872f01d404b411f84f2331206fc1430266273a037c06f023e0fe406780df05af051c09988b881bf0fe4246811f00360e5c06f8471083209d416b806e8833084410b80bd011d037e23883ff080a037c0478063017a069c10843f9823e01bc1fc80d51a110fe608f848d09ca157c27884f307430f3406d4397891a139464543818756246a16bc207160d047e24684e50abe0f8c037848d09ca))) (q (q (ReplayFast.packedGroup 6 0x95414d470588d211c420080411b0a194212ac46308e23164234806d04aa34cc6b28210883f19a4234846f08e213cc23187050066207c15382ad0d3e107a382c64f1372268448183a30dc919a632789c103d613cc1ff840509ca01bc2b481a518a519463348699035619420f5c40507fe07ac0ef81a500de10045cc80350c9e11c42798571138225cc40f82ad115a106c4d68047025510ee1d18740886f078c6a441eb886e1c140f5857100de10ea0f5c4370c9e26840f587418f9a1b920f5c64f0ae615144dc83a312062a940f58935129a04f469388d08e0b10dc2b8806f0e0910de32783ff086e228c348c9c11346101c4af4437886e100420281e30376193c1ff89c11346257c4b98431080e1a3c450841b1a0a26b2304c8ab129910de32784eb08d20ffc2318401080627044d1895f12fe101c34888a3114210dc25782450d1e26d437d8741023a31f43048ba912e6106c18189ac8f9b01bc43a473f92ce0d1c45f473b88e213cc1e082bc8c9f193c37c864f00de226a327c73b1896150c2a38401080a079c0dd873f08d211c411c8cab0c9d1cfe39d8401080a079c0dd846908e21cfc3e684d11a791f3662585430a8e0594669473f8e76312c2a18547080210140f381bb09d611a423883ff173631f4327c60719a5049623884f3080a100c32786510e520494157473b8f9a221c39b873f1896150c2a389bb0e751f3662585430a8e1f343e289bb0f95221e62585430a8e100420281e7037636844b981ab10de221c4ddc3af13753686231879f1856226a5f6c54303ce13ac1ff840109ca2e6c5f68d968acf159c0a0813111d932f6234846309ae136c65e81e71781356e1ff84011ab61bea6cfc3ff080a35026cec065070e023a6cdc47109e632cc6ccc2ad103d365e234846309b2150c26d4cdf99be24126b4c405080601646b445678ace23ba6cac06500c622626c9c4eb09ca153c266854c912b05fc44a4d65806a11c42318215033e02fc036435b86b60bca4a8c951080e259a6adc70908661bfa676c86f086621ca455cced127122961ff840100ca018c22a4431880210c221dc3ff0802356a218c437087610c4455443787fe100421b88a49a8f12bc4bf4d1589d613942b8854a960f2c1c68a4d4183ba06922cbc94d0b2e24f24adc95b080e267a1b5c36b05ed321e4a188c7026224aa620c54d06661842617c33308a92f0619888989767119c23684d696ef0a1422e4b75856e09145a14b73961e2ddc1f68b74915f0fac1f48b72889b1134227806c901b1284643461d8a021872213c447084d1eb60478093090601f2380c04717650f6e1ed87008deb12342af43db915e15cc37a434d87b60d322dbc5b7009d1bd66bc87ac8a3712340f88c410abd117637a880c87fb146c1fe435189f211bc1a08d64869f0d4422e834e913310041ff84568f3707840d2426b84d607ec15746f58f361bd2438c1d918a5127627c828304fe077c60443fd893a0ff23cdcd610f3521a62b98d788e0f01e4013461999e622641d788888beb13e401a8033050114a627c805d006a00cc02d8d46853f075414f4509890630ba27cc50909f2207c094850b0e15143e1018c9c88ef2d142038b1288130b9428784950876102423b85f50bf22dfc30c8bc1058a14a2371c129170914161da884489f313e428485050252142c35d45058a121eec27cc4f90a121fd4094850b0dc513e628284f919e6305a251c4a109461c6a2f5c2b50bd514162828509103604a4285870690cb120c69584da90c7129c5d144c7898e11d2430cd4107c9215e4318871086621a2419c86110c9179622584dc866f0ddc19b85e4902f0c941814497848a125a404c0c104c11ff619888328fcf1f9c40443ef86ee0fba3f8c51717b11f9e3f88b7f0ffa1f9c40b47f18fe20f743fe87f1075e17b442b47e797061f9a6c8c37707be0ef26c7c4d909ba11fc2b74beb83862faa63cc59d0b6231e26c6c071012d362e28085569b130b245ab4c37817a098230dc78b1b120a140bf83b70a2630dc30d4d8987ba0a126c3c0911a8607f41564ca7894e07b41268ca704291ade0b0823a84a7094c35b460387fe180a302c2b70c092e1e23e8b869af7145c6bd440b89fe102a1b7c03d06dd116e031845a8e8710cc451447b8e721d0c17c8732869b11ec1a64415890a1052293c05d006a00cc02d82a104f50d36172834c871b01841c6434d86ee0d321d3c4850a0e0edc27e85cd0bbe0e9c293449788f2125a6c2c24d047535ce11d82bc996f07bc0db451389fa0edc289460782ca181a644c483094e32da5c3c4a51ae5110e2528443170e0d6426c45b78b6e0bf2244cc1b191212222adc5090ab5360e1ef83f29aff35fc0a9814b13fd35fe57a8147143535f61ee83f08ecb0df43b24d79891a30aa2c1c31f0b0535360f684a7049a08e269ec177047533ce1db8284999f07b411d4ca78f4608ea104c201041211d2602c13d14112d7e0a58a648bc313f42f04b5d83e2095a4c3c16f0e0520ee0d08c0506c2083a3d0c48309ad1d26021804102f110ae5c382d908551ade0ef8d2b199d189e11b81db0d25183e198838c8c1707b42444603880211444e045e1872a183a1d8c4790d950aae2368214850b1784291829d19e60a142b98b5d0f190a166be81290e921adc2f08d7d107612340378523050a0a7467981f10556) (ReplayFast.packedGroup 6 0x1004095899a82bb02846c6412b86360c544ce854704f104160d6810512ee0b240af894282130ffc20084ab095e26842a18450820b268c0f182b1021e259c01e802b0802116435e89a10536107c0e4899d020615fc082899b09a610dc6868bfb1332106c3f34105815e029c4a1815b11bd028e0e281c912ee26841ff84011346150c2d540038006028c14581091221028e08285bd13421494051410982ba056c4c8812b11bd04160828109176a0a4427584f309ca046c089854f05021d32084c0c10006086c0f289a3099e097a082c0030436071c01e83ff080a077462488c7052a16fc4d180290182097c26784d313360c5405685848007268c00181050212250c051cc931339000e00189a1054e028c33d81c7007a0ffc20281671b3e312403788c7005215dc2c285870b7e06cc14a84330fa1059e01e89571a3a06145bd40a38cf61f5401981c7007a11bc23883ff080a0a2c14389111322010c0668bc710ea05c40b380831286237c4958c49020a028c1cb8d1d1825000e1ff84010b5607942de84cf0a82115465788a5133a0cc4084800305160a1c48881ad82ea2642001c99b052213cc1ff840509ca06b400180ad118e312413e467b87fe1004185867b1345028e051817111bd1f56148856d11f2255c0808d19007a0a9c4d18beb0d7b0ffc200830b0cf719ec21889a08cf70c2c1898cd7133115b627984e504fe22420d6c891035a19ec4a141ad933602bc0828957030a34740e3803d07fe10040d685870aee0c2c2b683148cf70a9c4cd8bb5038e00f427584f30802139403480f50236044c086899d11f23464488831b0516032433d83ab056516f629183ff080216ac4d140039336071c01e82950b7a16fc2c381ad000606142c28957062a0c3c01a81dd173e2662153c1c70d7a255c0c282cd0faa250c2c382a710de06b23eac5a50fa921d6145886f850e24440ae89908fab17d435ec6bd059625da35ec3ff080a312446382cd057e02844a1899102c2237a2fac19312ad15b64d1843183ca133c22a42b385be2662153c1c7051606b2125c2d11285092612087cd047908e615a871682571004202821b044606fc4b3412588d211c402080450481004e09280130ec5049609582b108e213cc15340138d7a04ac159801302560ac40924013802613cc2fa87d502560ac4234847107fe1004202886f173208e41208d9f049a09241258c4900822fec218856d195e0fe45e5846f08c60da409580130fc20afc4c2486f802613cc272827c90cf0a3c48747d580de04ac158847109e60a9c363412b82561af63ea806f0d79210e69484d88863004c1ff840110861144218484389d60ffc20084e51882152a3e6c401080a1f160eb81ba887710ec02287c48ca3194449f47c588d211c415d8be9087515b62b680131a2910ee279843a80ff00cc202840300fe033c013474382e2036a3a0c401080a1cde0ed81ba825704ac3d9806f0d651a5e486891b0836244a327c923120e0a2c493412b89ca004c279827d07fe10140958055034a01bc34f412b89e611c4327812b055a1004272801304fa2e642348729103e01bc6cf8b070476058411c412b802613cc2fa869702561ca234bc01309e617d4272827f019e2f1c03f840104fa2e642348471047609046cf806f0576207a328cccd1275193e2008405043606fc32882bd0c9e2592328c47109e60ab42008405043606fc009865112c625940ab82cd1275194610d84010ca206ac34b812a8c9f1f9c0d58728886310c44e0401380260ffc650874300de004c0f5864f08021f143a083290656225439b89a707da1be23e2c01319b21d0c037801303d6193c275840109ca0194034806b06520cac15085490ad2098463b86ff0b2e22a23a1c01303d6193c20088ad1136331c3a0806506520c844d3873707da31dc37f47378e6e269237fc6ff12891d0666c8012886310c41ff840107b61d0c454431f8e820c7c18e89ae8e8331544dc473f87fe100c66847379366106c4b5470582322ed237fc93b0836253235bc34305ed1aa635489c08cd301a466c441f823a151415041eb8802101464f41e991360f7443a401586062662009c41f03d6193c275846908c6139400980150cd204540f581e90ad211c42798c611b3119a60f581e90ad213cc272866905061eca34cc959074623c2334c01303d607a42b4846f07fe118c20084051732077c0d2869909a6312412683690cd221bc3e28737106206ac39f896a8cd311bc23183690cd21adc0a688f905ca210a35bc8c7119a0e8c45a469983d607a42b4840507fe077c0d2888f053200d4327846908e213cc23184d9042a02fc34f881f00da0ab403c8d9c8cd30ffc45341e9883e15bc0378d5a802b135c2a48d0f022a337c1ff840119da219a009c11d002615143344013823a107c0f5864f09d611a42318401080a100c27284d509ae156463e81e3018a343c0dd8015002607a401387010d321aa64b9841b1359107e32789c1083e151408e8669854201ac1e3443b8256351220fc6a9083e01a414d80570cd2193c4dc89a10d6e1bfc13a843b12051bfe23884f308c62e746cd82168d6f1aa4334870a8d53193c234847108c610040ef81e303b225f44b882110d7a1bfc16782c1035625344cb86b70d51107e0f5841f080210140dd864f12e21c143a08119022a25340a189028e83)) (q (ReplayFast.packedGroup 6 0x5403782f911250bde1188073020e0a44001873f07fe100c66c82f700d20d8466e8145009e16ec1c188cb0262050416f4145805600b40148145116908c60f58230819b027c0668cdd00ee220218ac31500050dae15988ca852b0dac14a88d086d7000c41f81348537000c09a83ff08060a6c1b5887b11a10dae0018135053613ac272854f00e61cfc1ff840305ee0d8446688cb118614941f6845c85370a6c14ac073000605040988903052a24d214dc07300060a6c0a0813111ee0a54493429b853601cc27584e50a9e000c159836b11fe3364034838198c204c4498436b8a4a117216fc8fd18c224ba14dc073000604d439f829b1a060ace0a08072853701cc00181350e7e33640348c6102620a3209ac00319e204d20dcc3ff080222646c98454826b000c1ff840308c604d4237836a828b22f468888c2826b01cc00182df026a02bc0a589b0826b000c1598cd900ca015c1ff8ca105360b7c0398037196a06e409a8933025e240209ac135028a23b20dcc36f03720c7c67083ff0802035467d8ce700de0e0443f88850d0610d421985e687030dbc67f814503310dbe4db814511fd0ace1598c6117c10ace334800285370acc0014231807e00f44b44199877626a20c9c4f309ca0a04275854f11d2239447388dd11a60e7c2928786819b02bc0cc40c793720e044d5409592c6219c4c0408789a615d2039c0030872025400183ff08062364458807280ff0ffc200843080e733c44a68563127210042028947063a11646638949018e24f42cb83ad00e616a464f8193127501ce058807f123e162c2ee8073019a252a039c3ff080621ec17b88bb068601cc04340cd998e25241f3838506860d243d188ba818f11646638949128e2534020803709d61004202840309ca028c49d80c7015a22ec03b8027019a2424118893f0a9e149414587d3176e1bfa118c4590082100c2028037128e031c05688bb00ee009c0668909198e25241ff887b12960f9c05180b70802078c5d78321128a1bfc1d58876818f158c49c80a3127602dc22c8cc7129225344a3831d039a00b40208037080a100c14d88bb00ee009c06380cd121203f41b7828f128208c4685429b927600f44a68947063a24e40e6802d0b0a16042d7829b127e24ec4a681cd07fe328408586ff18ba242214dc94d063a24e40e6893b007a00b42c285810b5e02140c2847103c62ebc19089450b320a6c10d8c9704ad1616663894901fa20d2262c9411272028c49d80c712120a3c26285a503250eb649f894d09d613941d685250a9e16122b1c94d0ac624fc67884eb07fe10142728cc71292153c29285850ada312403f83128b0b11a4231859709b20f6a2b1cd1108b323bc22c8d1706c21e8a22cc8ef02a2252a0adc1e7175d05562028403008201dc01384f109e6056c0aa80da835b06b422e44398dda336221bc3ff0802134430843bb936e0eac48c429b87fe100c17b4095800611bc278829b012a0c4c41f83d68627247c09e88ba812b0a6c0018313012a33640328712877327046a389b4812b000c04a846f08e2020c01b84eb09e213cc272815f01b61a746b4835b80a6060218ac3ff19410c4e14d800301760ffc2018be106c210e417942df87fe100c194835a854f0ffc201807906c2302c44040d580860354064429b800633c414d414f91de252c0a788ba853705640018cc7128e252414d800309d60ffc20084e5176e25141b882a70192035448483ab10962134159894d0dfe10cc42881eb0a9d0ace1ff8d62854f0a9c47788bb029e35d2153c003052b033c14a429b928e25240218047121219e44a2429599b201a4072424b851e191a084c041183d000e23784f10006267c0a58cdb1285000e084800311f20f3449581010266250a084c00311f204244a181131a4a092c1e6892b027a231a125c1091286052623784f119b5042600188f908de13c42318109133e0f5c1b28149019e072c4634109879a0422117c35d07c9075e08b83c4835b0ffc200888a82e3354c046412b899a1142084c133125504161ae840c8203044c697407f808201fa00ac3b919e60eea001c0151306000c4bb824b000625dc00a898302ca0b144c84003802a260c0808401080a041400187c512cd04160a189428193101420180310e0d028e0eb822f0d4d00560958943014600540a08145118e34b44cf40a39256028c09b88c68147340400a80bf18ed005600a85a701ba00ac27884f3080a100c0f58967007a03240828977038a04ac4a180ff05922644051821f11be01040848171006201dc3a1802682e304240958c86821304144bb81eb12ce00ac01e80150b4e03240e2812b128603fc16489910146087c0b588de8147266c08480a3048d042608489a2825731dc02c80510176231c09b8cbf1255041608283ff080a31240a688c6820b00542d381eb0bea259a064c99b07fe101405880ad12ee231c62485f481470c2c095401583d603740158967007a041448880f7014600542bf80c9133602b414a88c68193041448880c9035a166c197832302e2267214ac4f307fe101405880af12ee250c0f18c4902322e720d6c1051222166c06484eb09e610042728167133a0b7c0b8c5631331059e08e83be802b1004201830b0256059c0b889a1062600520b8c1e70a8e2f020b3c30b09d613cc20084e5133a0c44159412b87fe) (q (ReplayFast.packedGroup 6 0x2e24324405f8062191202dc4a5084d00c6018805b0a3a19cc051803100b6147431b405b8c66028c32f403788fe0322018c0310a4e028c3194031806e00c401a86770c8207b464b4037828a02b401b8109026a196201bc037014618fa01bc161024200dc02d84ff0812198a02dc613014618ea01bc16105ca017402d82a1006e017c112863505260f1c6798b5882c319ac09a8656828b19cc32f813584ca14a2090c66109f200cc01a8b890ce9042633680ad0ce503262b48d8a815b141c20a40a383da123462c4095808a0104239846b0481021e090826d1a8901365dd8c27036d012662284f904ed00561018bf8801b05f400a8909001a027c0248915014e23543d185ad0302044c043404982fa0054484800d00920d7404a4049802a05f40a48908802b012404f864d001a0054051840d06ba16b4056809f011a006c026804907fe10142da8d0d030201a403381a519c606e4146819302c202944ba40ad801a0054051840d06ba027c046801b19f6013402483ff080a312409587cd0c9a16d4686828d02c2193c4c5813b11ed028e05181490091028e037800d045e0052050c97b014a239a00ac00d002a027c00182e308de13c4231836518be0f5a00ac049001a005404acc3d00de0f9200ac049013e060400a87cd001a0254024808708d211c43038bd6810f014c279803109e202245e3812301b5005604a800d09e213cc04383a10029025602484f309ca013467c827d001a01241ff84051892058c043c78311b6029c4bc404d8092027c63b4049801a05f402483ff080a01340438947014e02c446c893d002a31240b584c4810f003404f804d19f601bc0be8d2d1296021c067815111dd021e0be84010192005402b8045008e1a5446c86ff014a10dc49e404d801a05f400182e307fe118c20284e5010e025400a88d9014a24f4624812b0c120134037840d06ba157a026c12b1a1a013204ac087001a11bc278801b0269021e0be800d08e213cc4a380a70162236449e80a30b5a24ec03782ad02ee250414787ba809b0ffc2008405113e05e42f986fe802b00c420284030211003600a800d0156028446d817d02c624f2006c0ad032a343400a80a102fa027c00182e307fe10040958087001a1f340a2890911b225244a6893b0dfe251414783ab128221e4455816b1a22159a006c087002a02840be809f001a028c63b88d8801b021c056812b032a34340be8049009a012c04f8003012a05144a4893b0dfe251416a83ab05fe168c2e9800d036105160958119028a1a3c687414583c611a423884d30c0e097a04ac015014205f4484816311a9021e056812b032a343400a80a102fa13ac20084e50a9e1f3404a8261010e245c48d890f0d2e0512130c4eb09ca153c130893e810f1f340958d0d010e04041464261880225244a686ff028b14943e940879b3e01bc3e684eb025613942a78d0d0802021c4c787d30f92269c1d5816311c102563e684eb025613942a78d0d0ca202540a28d9f00de021c48e828b12e5051627584e50a9e0ffc2008161122e246c34b82610289058627584e50a9e0a6c14a40958f9a23740b080948537000c17183ff051625a44b889510756149443e429593120a2c4b6428d80061394275854f07fe100414d8699052a269c14689b8853713cc27282810e8d0a5600183a319e633fc3e440ad802a0284056817d128e058c4714195802a0654056817d128e02ac6498978851b101c3e74195813e19340ca426180060b8c203895112aa0a2c4854195865e0054055817d013e24f41c884d3129d005600a88c902fa22ec0b188b3014e3434465401582fa22ec00a81631165005600a88b702fa22ec04f80a7014a232c4608195030204ac46884eb09e6139408c811b0ada230c140854f199623320cac0a5118205f445d83ab1926233200ac8b702fa22ec0898015075623340ca88b3014e232c0f5c32f077d005600a88cb014e0654459401582fa22ec00182d5116e0124026819511660294460812b11a2056445c80cb01de167c2e882ff083600520cac17d02c622ea0a2c525113904d65ca83d682570cc421b40cd85aa0bea05bc5b301d901ce1ff84010255013e2668390802b1f3445f40038006331c00183ff080622c400a829b009e005414a81c9016e01cc06681eb053503364798141117d013e02783ff080a31240f58960816f005414d8d11009f07ac28640158536000c09a807307fe100c00a804f10f604541c088cc809f005447f8073000604d40978931009e0a9c466404f802a01cc0a088fe802b01cc00a83ed000604d439f83ff0806013c05b82f300ca04bc146814118be232a05bc003026a1cfc03983ed06c20daa027c073002a0fb414d8003026a1cfc1ff84031a0621ec08a82df0262232a00ac00307fe100c35b8003026a1cfc03980cd026a000c39f831f05360a5418a82f7046201cc0838291016e09840a28015009e16ec098819511f62a9449641958e7e0acc688811519b20b7c630806500d60e141b8892111ae12ac25789250146097c491821b03290ace47e88ed06e205b44694015846201cc0838291028a013c2dd85c90029098641f8002816f04d4001873f063e0a6c14a831505ee08c4039810707fe100c015804f0b761724159887b002b01cc08380030e7e100446588c9070a0dc425584af1166230405b81e304c2) (ReplayFast.packedGroup 6 0x50c30a41538c42052c0a945ff9a6216fa03ec35f00f9062e00e818b0bfd16de67785b48ac705440a58a6c8163029c0588a42800f16dc003449f974e0a0a1a4c49f0ac61904531434586920d1450045b795462cb41458b5a86ff0dec1bf85b6828305045094653879a16fa328caed151e0a2c56b464f831606da31fc63f169d01f603e808c858f2b8c1638b388c93139427984f10619191e0a689f08c8b29840a689f68c8305044fc463f963a106c5a3400796922cb45ad8aa3000e293207dc28b051e2cba003c0a501f6001a31dc28f05162d5a143caa115260a1c54c45958b2a2b8c1668b3882a7054c5014639961e04cc56645f58bfa17d231bc10b02f112be5098a2b095e289a31ac477169d0586509816114f118165888ae28b3703ec302403388ce00ca168cadd05a2166a041c33d010518ce1328d868c6304fc0a989e68bfb04cc0a585fc831b2e640c6814486cb118c237836486db118c237836c886309fc218827a8c432c140a38a24849311c4124461582722aba309cd091a4518461c0827e8c13015c02983be8c0f09fc13d84f3041918161458006807300ec01c456784ce0512164c2c916a9037e06f85671ada29522d5c2cf0b5517f60a389f48beb281c09e8aae8be729dc09c8aba807f00fc57382bf15e10d8e044808b06c5179e2318471042d177650185d3827a2aaa2e8c46308e208522e4c363011d0aae23082aa8b7f17242df89d102a629aa2e4c1470286052c4ee45bf82a2053450342d185a20b245a8420d841a32c2226c245089914ae29584b4807f0b341618b50807300fc01c45bd89561b9c1bd8764838b07040de81c48b77091439545b38006083c4be844312a516a601d85a88b570b3453945a9807e00f454845a588ce07d40f681a28b470114036459b96620b1c59e4597848a1a8a2cac2cf05962bb207bc0ff01ed0b161628a7c889b12ac395844d0e59162e1878b6e807300e451940f7820603dc546458781f2041c5294585848a18c2162c2c514fd160610e8221145908b611682bc819b0dc42ea8595019909ce502813d1559073e27c827309ed07262968572838b073c0e481d1038a2c820e4c1cf162e072459b41cf838e074c0e78b1a81bf051c06f4567827204f44e84007843e001a2b1c131025e2782294c45f0c99149e4e48a2f026e28da292ca4306e22d1a28ecb0f02a6282228ac4371019017628f805c89f70464061809885fb0dc42ea859505f90ca605f83291071013e198804e898b0f340bc44a194b22aa40a089ec831b06340dd434b95f60d2c501445987da2b22224c37d08910ae615c86c688ab04dc0988a64884f109c4ff814d14c9109e0a18426889b1cf41bc873088930de43684443880e10b202fc05f1862202a02fc05f0fb60dec3eb443b957a2b242578ace85731a8415c86b488731e6c13e44378c5a15e45c6443586fa311a218c267034910b635c86dd0de21bec15a83dd02fe30043744351867e0d42213ca65028e27521c9c0690725108e0f081e7028910765bf87f0862307b465b40b783c6077c1074097817e081403e8c34800b00ec00283110c4100261ee8b76800f071463c8591012e001c00480b683bb077413e405d8a02111c20e8c91085a18542a4832f023a017220ac4a508fe11d2207c42317310ce619c82e08813306c1fe836118450ff60488093003630b21fcc52f00910fbe22584d483570ae40d543bd86f60ef21ddc1bd037e01ac0128302806300c421d43ad80622fb20aac03102a90e86018844c86a300c41a8439f80621c021c7c03110c10e16018838e870700c46aa419d806206721c0c0311a410dae01885fc863f00c465f43158062323a186c0310d390bfe0188b7885f700c428a42f780622df2172c0311751009e018802680db00c403641ab83560b92179c1c5039e2c7a173c72505721ee2172c3fd177e35ea16fc1bd181a076c2a842b38942145c2b08b8107dd0a9e07d80ec82930f640a44285850a1fba14fc483194d0a6e27c829e819b0c340664059864a01620e1c1c318a10a5627c8c06851b13e45fe427d89f209f2141c4f9050509fe27c827e8503045408b855084c31204221425f9aae2b82120c4fb18ad089627d8d3683cb00bc17341b980620ccc0f28bee8363081c69841958a02157a0c9ca07160a0d1c57e417d849a16b20b5c117077d051627c8280826b04d45118311143d04d6187831b1441048600188c5068e264a084c449081d026601887fc8017164c2e8809900160bea077c117106d012608b80488193032457c82c515d903261688d88815b03f4077405f86fa0de43f2405d806203141fc85fd0a9501664ae8ca2806b28bc537822314e900ce2398368806304840198135006214740648636806300c402c805d026a097c6a886328067017c0a2805f0062016402e813504be00cc01a8bbd0c75017e0b5803100b2017409a825f006602b402f80350c0a04245de863882d700cc018805900ba04d412f80350ce22ef431f4145826a19ba019c1450cbe00c402c805d026a097c019805f0d362dd401a84f917120af20b0c137157905162b8813582c2051423f813502d631640f8865282d705840a281350c6505860518641090631640f88672814711fc28080a2826b11fc27c8527014715a42ac405f8146017a064c03100b2017412f8d50814713e40188033006a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc41be83f70be217bc11385cd0bbe163c3d384850a0e17840fa87b0883b0f8c30b833b0c3a139c332825d19b62c32151c37302fe107424583e30c2e0cec6c584e704ba336c58683af05450dce2b984350ec507d60fa877d06e61eaa21ac17f086a10761f0841c886b1404646442f8a560fca20ec42f075e0fc42f6841d0ebd10be3c28767086a1fc2215c17f0d6610465c1862d0af20fcc5c685bd0ed9102e0ac85be87f70fec411837d109d0fee1bd8c38866f0cdc216405d8ad2129402e43ef875e14121f0c3dd07be1d9a1d8c3dd07be20c21d4c47d07dd0aa64fd8133028e27a2131c4a9047907d624285010a3e111421541b583ea06d211cc10f01ad083615b82388323123c1068368812b13bc2a6403f807e037437c81290a161e7a01fc03f03220374094850b0dee028c043cb770db500c60188087057602545ea41918d621e7401f8be716ee1e0204ac26b012904be01881f710c500fe06e8191007e04a428586f2807f037409781910bb6166c13284f90252323428582a907621a9401f82b1178618ac2f184b508921b2a0c8c78d0f3203740948517025e06446af8262812b0d0419f809484c704bc3c08b770a0212542b0862b0bc632341314095812a009a131c3b1092a1a9437384b4832304a428b8c430e06357c1588bc30c56178c3b58711092e1dda097c12f01bb203c06e87ef01462dda06ec811101e1fbc5bb880b092a14043fc83950a2e1554646875b0d861f6c23c83e10f6e2f4431586290bf2178c06e8c1b091210bc0f684110e4103762e687db100e19641fd84ff081618341d4819104c60374141467983ee2d7233bc4a71a150d4e1a986608ceb129c1268c828b57129c61f412f8dee35843ce40e78b5604bc073467389de035a2cdc495186512866858455894211544ff812f13a90296052859a8cdf13e413f84ef0a9519b65a18aa114962d5c2cd8b2a8c03329430045ff843a2cca1dbc845076e21421ebc42501ee29a218ac31507ad073e2e881cf041d1416282884685471fcc1da87ec816f02dc10782750545116622c8ab08baf1394275854e8ac706246a0455d96ce2c542218b60815702ac05289ca8a7303f40818a508a3b14fc29a84f68a330aac69944a388ce11b426c42cd8796020423a40e7859e0b3455b40d181ce034464a446589a615c2153c289054d05460a88b5e80fb02fc03e840c88b70eac00543eb8a3a051c0a58a288713158c587814315110d3629c852d09ed0ace05f8c5e8467019422d4221846608820c9c2b303260f9c1f48af085871e2c1d78794853f212414f87348567064c5b183eb15e50a7e42e87c3035621b20dac1b5047508d60ec864e83272da45b283ed15e900260048153863e2f8201fc5170a321f1a004c2c300120a7c654803f050a065405184650916054c1eb839b046a18541fe80e50bfa0e4c0c986ca82a70a7c004803f050a028c0ca848b1a8616fc06780e50726017c0a9403f8dea1404142400985860a7c6548009100a00fc64684f90ec500fe3fb88150fc20cdc3f5400980120acc64687030916261c27c850119ee15742ff85bf19f60e2467e803e8567002415986c101460e2c02f86bf075e0f745b842b399522f6c27c82b2801332a437a8c67091a14042ae82b3174a128c0bf87570ec2002464042b384be1f8c3ec87fb0fda200440685d70699097e3ab875505661d4a01fc03f04bd15762ae81950ae5186630c885f0ccb0ed41d78872853f0b0c14f880e8cc708cc44b429f85861b1414f857109820e2c19d848f0cca2c3c33682cf169a08a463544c18cc62dca14fc2c3053e203a248c1f510c50cf614c833c88d70a6414b8386883308dc0ff429f85860a7a1c3c389070e01b214fc29f0d890e36034838c85ef06243cd429f853e0b0e09482f6853f1994241829f0cda2dcc0b782c308e611ac19d83410832025c2fa42c396e60dd4336816f0562120c17d881f092213045e982cf16990a7e2b78665090619bc239846b06760d0420c82c3049a142414f80970ce334cc2238b988cdf199409682c3903e19bc15e8d4f05862bd2337c2b70e4d0b0e1618b6916820fb42698b6483df07bc013466d961e0b0c5b6466b856e1c72334cb6b07d22be2332c3dd0fe912ce25982c1057e2b62259c4b305962b6a331c8af161a0f9c584403f807e0fac1f38adf15e5198625e86608b032ffc406435586aa136a1a5ca83158a04dc50d422190820ddc42d421d8b020d2c10e8221138d0d2e1a589ca8b030b2409b821f843e08741108a34843f28e410f8ab485931604538821f1461097e12f82c915d5198626484748593097c1648b348cbf0ccc19784d886cf045c19583c684a312041b3424f849e094403646599ae21f6a1b3c36709b50cf614b806c858f0cf404e42338cb20b1c1bd8824845308a411984748cb30df416346578cca08741108a3e85fb0c3c17e4641950a287409b8ac68bef2b0450b813714fd05060a08a788b6f2bfc0668b00826304c455e400b8bee002c2cf405d88fe01722c3c0bb0b6d09262348248884b03fc2c34415880210521c1c4ed00910de627c8382858f21541bc883c850b0a1422e40c981920b1c5a143bb884a0eea310c4ab0ae506b60bf81ac8697087c50643458446282a173c2e71039064e0c983450695185630a862114d604cc52f4621829604fc52a461582a2) (ReplayFast.packedGroup 6 0x2642a685d7009e11c427983ff080a0ab4018827d18921e6c08583e50112022c3a0852b19d610942b840f784fa3124583409997c2039c04c804f08d211c42798401080a03dc03785690b5a0ab40748013052e327c61b823b0e7608344a08133125103de04c804f1a2211c423180f7020a119410840f7809e02642a1847109e60ab408a800305c611a423184010806042c0ad857106120e4c26c8335049d02660738be1009e13ac2728549022a159c1ae80bf1a260262027c04f02b2013c07b812589d613c427984e502be0c3207bc04f09e6360406ac27f0061013e027822f03e2051c0a78be101aa03dc08780d50802047c67382b302da166c037800d00060c5c01784f1002615c425584d302de00fc371831f024a011410681f507d22652027c22f028e053c0f880bf009d08be0f88147029e2f8415984f1002605bc01f86e3024a0834334899483e3051c0a78be10b36000c171807908de17240f883631a2602f40378469045e34cc2b8422f817a018c2a1898c83e313ac23484e50a9217044524175845e01bc0824147879a184a087c36f1291039e16b8312816f02dc0738087006205a408584f90c2a051c23084bf0ab21582073c0870216021c0b4803102ea039c08785c5093d02de04381690216037a043c087006213e405b828504ca142c3de82ad08da01ec0f8807d193a018462684a3052a09f43cd8b870a4209da142c0b706aa021c1428147094e0e4a21ac20709c10e4e6858ce886ab0a14043839306ba120405b83e306a90e4e14280b7010e1e8c1f2817908fe0f2c15e84a7025a359a1aac56f09b61214253835519d10a1605b86150726056e00c805301c9051e05e80150f5902e605f835d0f5902de1e6803109f202dc630875d00a6002205bcbdb0ade0e22043c58b0062021c2c580b7017213fc26584bf0b7a0f5a05cc4ff07ae132c15e83cb045102de05b858b0062021e12e81470a161b6404340b78b16037c21a80b701ca045414240b7886a00c427c858b09fe15bc1eb83e30796037c0108019003609a4070828504ea02dc6268c4f10e2056c05c8d8f094e33aa142c4b3050910d62c5825d028e10d436c8284886b162c1eb84ff0ade11fc1e582ab0869162e1e6803109f22f6c2c5445d88361a02219c45d0d0a10cc34345e98d2210b2186c2b702c60c322f0c17f007d06b62ba894f035a180a2eec05700aa22622e6c00305c611bc231836907c9159e669803e8a5711a423881771ae50f9e253869286970d2c2fb83e70a5514166318567036d131e25d84c6850f0a1c14485048b8b13e433945bd859a05e21f7c11f060e0c9c25143b787de0eda1a4c3cd069103c607884a5190516de15e86368b37000c1718d4315d20d922c7ca8702722b2a2c5c56f07d5160667b814f9992053a2b2c0c31741116622c8aca8ac315bc25a44e7965618ec55044b382fe12ca25ac4e7096a29b22abc65301bd10662e28556817302e420c86608aab0d74661452b9586286409b8a808a3712046324273863a0c6c2c5414784e6051c09989f286072eb4181418b8316013228ac06908ad141e55f813914f514161478b2289ff13fc6028ab089ff04cc0a389f883e307c45fc43558f4619dc1aa44e7828604e455844b58266298a066c0cd16911076652841c89332ac42db8a3c892f2a745238b53164e029459f44898cae2d0c58e8223148503c624280f0819b2d1c5218b45019a2af2242c4670c4509464e58a0d13ca029450a40f189ba120c12880f10425112605e844888fb11f409e814d14ad11f64e9813913d511e63228139027a277a0bec17d1a15112600a85e881d303ac0748061139d10be224842f13f91126099814713d510de65686ed017622643d64435984a2eac15e442f827a2a9a212c2371a9a16b207bc42501ed10760f6841d042510ae5a08a4916aa2a7c0528b2887af17d42fe863081ef03dc1eb80fd149d10766138bb9046d0b1e163836888232b0409e8a1687c317cc16281390c8d0ae615c855c86e71774099814713e1062e0c3818a86b707645dd40e781ce12ca110c2210cc50d5e1ab81330286296a1abcaab0272299a00ac0bd002a0d5a0facadb14762b4c56a8cd4806300c40fa87b28587129c6a541f5806200fc3c9817f0f120f7460082b50e9d0496201840517c204941c24031807e00c40fa82c30f62186c3a842c397ce1aca15bc05106b5097e5eb8bb4806307d412f842b08fe05fc0188411056e1da43c882c30ee90ade0bf83e106e610741da82b70b021c3a208c47f00622f9c21784110d5d10be15b82b50e1910ae645825e883b145c2b2862d0af22fcc1b944118a2e1594316857902fe00dc1ec8c0107e61d9c1bb877284bf104412f875886e71dbc1b9877a882307d41f1803707c6347c32a839384ba0022018c12900610dce21b8b8285870f7c28a41f585861e54161878f058607d4094817f19161da41ef837d092a2f4c1588c430d5d0b0e0fa82c30f5e07d4161817f06e61dc41ef847906fa0e4c15d871509320914217439385861dc41ef8129188610ac3be4373991607d2161c17f05860dcc3b683df08221de21b9c65d02520f8c19d8785062a0f741588c00858705fc3f8862d0af2322c16185bd07e50b0e09483d907be146c35642a3872634ba0fac1f50eb1089e15a87b483eb0dcc0bf82a3083a0ec43d7878b0586)) (q (ReplayFast.packedGroup 6 0x59e0018c9481a3000c0684155800608a20a9c0031acd035e00180d6812f000c04b414f80060fe20a4c0030411051e00183828093000c024412d80061eb2095c003174904960018ba28247000c096400f8006003a090c00305190476001822a821f000c137410580061d2a081c00318fd03de001853c81d3000c5d540e7800611d2071c00309ed031e233846d09a9031608a827517bd02860018115179e147204cc41d041902561fe84fe8117000c29a800e8113076c0c6407f8a1618ca039c4e9012901be1058486802712a40da400d8402158a002c0fd0009000e03f814900fe000c009846908c600344de80891926210c03f8c93045e01fc1ff840500de32b463681a501d10036001807f01161932001c01300fe000c17180c506ca00340808013137a000c171836d06ca0d0c4db807f08de118c2008403120202641d18103060626a404484d301c60554050400d80060b8c0098365001a01ca062c01300fe03dc062858701ce233a062c013137a000c4db807f001a240404c83a3018a031c46783471362030c04484d318ee22342e886e081ef004c03f808b01ee1c4c480407380e626fa07bc01301ee053446740f7801a10041ff845100fe11a421b40e7802601fc69d813d1265031e00980f700ff003400182e307fe100420280e700aa011402385dd00fe1bfc4a6868d11560694037869480ff039c0ad80e700a6015c009800d078e031c03f810f07d219f2074c01300060b8c4ad812281cf004c0a940e38026000c09581e509a607444bd40c7801a177402380450086004c20089bd12de26a40cc845c818b00341ff840110510266006840107fe11440098003136e26f448083a3025502264df801381120adc0094089811201bc0098051002e023404c40898026005c0448b9501310226044800d0add022600680130bba015c0628883011206b2062c00d0bba011c02183ff0802334c33f8433018d022e0068d94802700c4062801301161c14279810104fd0316018801301161c14279827d1b3e01bc00983ff080a13cc045870504fa31242e64099879a039a045c00d0062004c27983ff080a13941e680e71892053c13e404f818a013a044c4f307fe10140188d0718920a0a027c32f06d5004e009804f0202022a027c0990026013c037808b020a2c1c1ff8d110111022e04c804f08c613942ac846308d213640068572809f00341ff84010242004c04c800d08020ffc074811d009e022c28a80e281d3004c04c80e901cd04760068115190903a6037800d07fe1004074804f022a09e403281708133004c08e810101320494006846908c613642ba409980260474080812500260474006825d08c611a426b800d07720f6c4c78d111b020262092c11d001a07c2090ccad0dda115a08ec00d0ade0034234846303ea05d2009c121002631b409240138026118c037846907fe051c0e584d9023a08ea0a3c00d07fe1004228811d0425004e0908013001a11a423181470cbe31c20a3c013001a05642b58905027224da08ec4f307fe10140b381a8802704840a3800d09e60ffc20281ad002609fc2ba82491822069a009c121028e11a4231811d0462197c1248013111e077c12a424988c611a426c847107fe084411dc105011108c60d6822f801a15d2109c4f3050600c20d6c00d08d2118c0bac4d70359051e090800d07fe10041998279160d04960ac8124824313cc06a800d09e60484037814700260a0c14e4121828e04841e6847109e60ab4006846908c615d426c8175042a1b120a3c00d028e07c63768cad1131072e03781cb160d0486231846903e2118c1e6800d08d20ffc200845109b605d409081f483e3135c0f841f5801a10041ff8cbd08a107c6006800305c6337c09586028397003427983ff080a1e6c1418cc0825700341ff8401106604aa0b3c01304fd053e0f18c52825700341ff840110ad04862758120824711c41ff8463042610b2090c16302be192203fc07f000503de05d8ce4813311c4231821300060b8c1ff85e8811713cc033814e8113022416785b28113179c00183ff011101fe1ce83a511fd004e00182e308c610140ef81a2801b004c294801300fe045c0f5800c80ff341c006861315d2004c19784eb09ca182465c8167131a04ac2a584d318f50036009808b013200c4009800d0a8a13cc1ff840501ed003620084030026205c045807f09d611a4231840509ca13542a58d11046200fc0858c9f0a1a1aa40068003005e10042be891d135a26d44a780f905aa0dfa04cc75d01cd022e683861300060b8c1e6812306ca072a03fc01300fe045c19983be80ff004c2a0854708d213cc1ff8463080200c42118145185e15b426d404f89e60ffc2028098802701fc027810100fe004c2eb800305c6022c237846306d200c40278d1b09e60ffc20283e5013301bc21c408b80fe349c027401380fe013c00182e308de11c427983ff08c6344463b806500a202d405d80c30182303c1d68d97042605640b282af049216cc352800305c60ffc00982b9041a16ec09086cc811324e4221894c80ff013c27584e50112022c04c854d0bae0f3403f414f83c209f4071407f819e13cc1ff84050b02056c072827d00d2019c3cd807f131902660278aa50111022e0ad8cb28113039c5f080990bae013c27983ff080a0224037879b04fa03a2044c4e509d6) (ReplayFast.packedGroup 6 0x1660b2801d1685002e0ac8abd02c6290c03a815f152e032c0b28b4300162d2c056859f0b2601645a480b10baa196c1cb8b47163a086c1dd8159157a057c54b80cb00162d2c056859f0b26058c5218059169202c40b28b4300ea196c58e839704362d3c2568c63162501660ac80628017057c54b815902ca2d0c0b18a43007a046c038800b018601aa005c11b007a002c22f839e8017058c5a480b102be2a5c0ac8a43168e033402c830f001603bc53c4071865e0cac19280cc80d7168c0368b1d046e088c12540638dda040409a403d807a32b4571403d807a154c060806b0aaa2d2401f83ed19722d2a01ec03d02b22b8a01ec16f02f600f414880c880b3058c292403d80ce018c0358b3905ca077c0f38b1d16262d3c0c28cad15c6016403880a9169203e45a3803d068603041b08b450c6a0b5417485cb0b8e16bc2e785990b86086c6858524807b2d240f3807103be2c4c031806b00ce0b9458e81c100c6317c55e80d9015e00b401e85770b1a175407640f9967232b457180a9169202bc0f3805900e2077c589802d00c601ac03382e5163a00f40e080d90afe169c07c82d9169e2c4c0cb8b4481f32ce46568ae303be079c02c80c1169e03e41b0847681f32ce40f3805900e2077c589802d00c601ac03382e5163a00f46568ae301522d2405781c101b215fc2d3844081b303e408380ff152e2d2c3cb8a7881532ce40f3805900e2077c031806b00ce0b940e08329168a18d46618c7b0aaa0d0c1af84ab0212114c5a78b470c7e0b5421f832d05d101c65a7831d06322d241948b4480b32ce46568ae3142601640b7813080b332b45718a1303be2c4c016806300d6019c1728b1d030a079c0e08b4300b2290c0388173152d01c60e0806300d6019c17281e703be2c4c58e8185005a32b45718a131686016452180a9169e03e40388b4b095a167c037816d157901c607c8a130152079c5a7806300d6019c1728b1d03be07040a08b13005a00f40778b45063215fc2d3819680b302a458e803d169e01c4111865b0b2216c406c81af051e105c31f8a9700b22d2c0838582826b2af453c813b02c215545a640f384ea2c4a076c7a3148503060a58b4c817b02f421a406f81960a3c0764015836a0054037409782ae142a049c44d0d4a1b341bb86d280370004018816502b230640b1801b00be0a8c0498705176a044c13d858908220afc23e4093856e32b43768c190126025c05d82db022617cc0c582c5012204e456040979832083c208819b009a0242049c2b7195a1bb460c811905b60aac2088c270039024611b801c8037006c000803102ca056460c8cad101230f415186ed09f21b1402f83e10226039408180230042138c17881a50c3e07245c9401b800200c40b28159183232b44048c3d05461bb40b181191ad6006c00e805f194a1b140f28531001e0b042f9401b983213e400d827501ca008c178808b0826017c2ae401b80be17da000c031003605940ac816302be02440008093090603045fb8cad0dda0b0c60c8c09003a06dc09682db0226025c165850681830b0c60c8705176a044c13d827f0342066c6248269003a190425f83790291025e53a81391571024e15b801a8003006c0008119012235ba000c01b006205940ac8c190d8a006c65686ed012630f4048815f02c605640b2803109f211fc2ac803f012e2ed406082570e5e133c26980f5086209fc23e84790c3e073c0e98bb701e604d4000813913e227bc4e289f313c6029c1b8845a800304d44ec89cd13ae276c4ea89c3014e0a241b8800081e704f40a686d914b9025e00d816502b230f404b80f3027a0afc1658a1081e70afc0794097987a11f404b8113030207cc1608ab683e704f41608a0e839f13bc23f8d3908522fd464d8c5b05ba1052096c097025a28444f289cb014a2832096c13d01e70b2c55c4097942a04f455f4093803631cc048c01b02b2059401886ed195a0adc04884830126025c14c833d05b6030c10a85190a86121204bc0310036024c0b281590122025c079827f1ab234a4636851881e70adc65686ed0202044c16d8518812f006c0b2803102b20244656809309060adc37684f9012e09fc080811305b60854242852d0205025e00d8165006205640488cad01260adc37684ef09ea025c08982db039d025e00d8cad0062024c0b2815901223064161801d056e1bb428380f305b6025a079c16502b2018408d8073096e04b404bc2cb1665024e6498705176a044c13f8d59099e01ca048cc1901461b1200ec43d03e5006e1048097012601840318065012201ec00d801d003e350c243820b0f4602dc18080f300b616ac1c94097816e028c1f2848304121e8c05b820d0246129c1268ccf18d2025c338420d841a1854104820b0f4616da106c0b70412028c0b782c302de082c689881f041a00243ae815182a22f72105c0311ac218ca104c209016e028c362881f0a120f941eb816f041a35fa104c0b7014604a41f283d683e7083439441ef83e607ba100c4f91a7d07d60aa84da81d3120c07441f180e609fa0f2cc2b0d5502e642c82450e65000e00180b883b7000c25c41d18006131a043c003010d072e0018352816f000c05b4015800600520dac003089106b600182388323000c0c841a980060b320d3c00309210666001886282eb000c1a6407d800601f20b8c0030cc1))) (q (q (ReplayFast.packedGroup 6 0x50c07385730062156c00d83cd012a12d204dc0e70135050e073857309160f8c19d8d77083204a435540e7806213e46468000814700fc0bf803109f2050c64680a3071608840a4814d01ce1b1c50181290ba505360bf803109f232340a180a3071608840a483b1160a35e46b083cd100a1fdc1ab83af029e2c0a0a4c03109f2323400d4143806213e464680310286052436741438062050c0a486d6828718641d8817f06ee0fdc2f785df0286222442f85130f95050e1d8861902fe0ddc1fb85ef0062050c0a4c00110d1050e3728709072a0cdc28883a682830f3c02a4095816e15cc4348094827713bc29b827e82730fb406d411182ce09fa06bc11101ad03b60468bf880fb01f40764135894e07d2017c259005d04c61288a108233099c0c7819b04fa0764100410984ca1272083c57100b615ba07fc0c30c1d039e61e8d43081a0ff41ab40c595e604cc561408b81be0d741ab407d843e2acc1118a3680df12dc26180e680a7013c029848501fd014e037807d04ca013c02982ad08da031c1d4800d011609f2029c06f00fa099408384df0eba318403082810cf212ec0048053176101f6132807d018a142c15683d703fa3272062c07d04ca041c1f581b1040101f60378265020e01f40628200817b0f34285407d84ca0bbc132827d00fa07dc15280bd09fd01f61e68c1880df0994141827f020e013c037850b055a11b40fb800d17ae01f2037c265050609fc083804f00de2fec5d885b917ae11b4006807d87520a82037c2a501fd013e037804f016d01be13280c3020231dc13f404f80de0a6414a826504fa013c6b0806700fa112c0d28c9902de1ef203ec11300ce0a04264838d0012072c1ac81fb034501be027826500de041c14b844f052a09f42a8819f097a01f40808c6105520b2c217406f80da0002027c129065e099428582ad0f7a11b40b5832f04fe0a0c037804f03be0694626841f0f49041e0f181dc81ff09941e0406f84fe0a0c0ef806f11d503f608b800881f306240d140f389f2153c28f818c81db087c55c40e389020da206dcaf315160eac577402d84b200b206cc4cb02a903361cc82e081930a1c273405980e613a427780590a9503065638139150902a650e814d150901960328218803302fc00c4083815204cc0a18a58806700cc04140b182de064a057c023061102b61cd802680bb036c01340378e4200dc38f87290e3a0ed427e8c170e2d00de38f80310e4e00dc1ec8c670d4100de3948721006e1c8c3f8862d0af205fc1f9837b0e3500de39087250e4e05fc394803700ba0f643f3849b0c5a15e41f883af0e39026e2b9809a81532aa409c8a64813735e4018408f811e18a431685df0af21efc364803f015220bc04d84ab105a15cc1128b93104d02a6417848d013606541ec83bd1041023e04d808f1061026e000882a811f2f443df4087890a021c5d9402f848a002a00bc017005d023600b81ee809f005c0274087802e13ea03ac017062901c600b846a80df005c19e4009802e0022036c017070d01ae00b824e80c7005c3084059802e06e202bc0170741015600b835080a7005c1c74051802e0e12025c0170339011e00b8380808b005c16d4043802e0bfa020c01705f5009e00b8026803301b400bc2b7003205bc00b815b0969006600b803f00ae1d241e686090981005e018801904ca0adc2fd80310032358402a804500a2096c00b808d008205bc02c82a88083012c00cc04100a20adc00b808d00a60064023404180c600c4022804100860adc2b8848d18ce0f340bc806b07960552035c48d1852261c68940638062011415b857118ce0af41e6874880b301140314057808a014402b8390808f03942ab4045808a00c40358047057a3584321404780d6011402c82bb0d89011603582b70086021c333804700b61a54345817f008a1a7c15a8af915de2b4c545841b05162bdc2a18ae480d7014400b806b07c60adc047815b00de15a41a4406f8086021a035c03109f211fc2af40638b0a18f202cc1ed049a129c344404b82521d2201ec4cb01cd00ee010829a805f13e41c080e2805b0c140054011884231d2005c011157a002c57183cd01810046005813315c5002e0af8a9702b2058c0b28abd14862d0c0658011163a088c147800b0b2216742d882a70efe070c59c8a791626004e13a80308017057c54b816302b22af40b28b430016004458e80131696046c5218223046e01d401e839702ba026c04f80b114260e7c5a48b47065e0e441e282f91722140c3254013851e290c11180fd075601bc5a385a10b3e16bc2c98397009602c40d98b49082e047a008c00b02be2a5c0ac8abd0196058c521803b00b200bc01281830026061c5898309005a2d1c1d58b4b00220862017c02f00c608645a540638016057c54b83ab168e00f401f83b302ca058c02c8ca50436290c0ac8abd007606ec0268bbb11ea098c26b8b4f03f215944358b49142602c4014815d0b2234d461081371672073453c811901e61ea2017c0590436002c0af8a9702b22af40b18a4302ca00ec01e830b00c62d2c1d58b4706460c9c1908b49169e2d14058802f072e164469a8c21167207341ad8b130b4a08f2031c163007a056455e8a43065e0cac1928b49168a2d1c16a8b8b05f9016601e81b702b205941358058802301d4197832b16922d142ea82d50021) (ReplayFast.packedGroup 6 0x9403483270a92147c184802301ca12d2012c4f9060e147c2a6800f0969007e0cc806b0369006e09182bc800b02e43768219007e05640b183c902ca001400d837b035e1bb410c803f02f60f6400f87e300ea1fc40c3401f806204846ae80930a3e31bc16f8488803700140b2816302b202e4018833b06ea006c0dc81b718760074060401b82ca05643768219006200fc382801b018600b413d858f01fe081c08380a8803701cc2a88145034600340e54005879202e43768219006205cc0bc8027000a065c00f400582f2009c0b983c902c6056405c86ed043200c419d83750036060407a8005003e05d40d1806f04d2011c17a80ed006500160bc802700621bb410c8005003f35640884005804a007c0af803102ca05e4013817302c6056419d837502ea01bc0ad819d011209940e786270b5202440ff8497000a181c18d8097043a00a4098401b82be00c40b2817902e6050c01383c902c6056405c86ed043232b419d8375013e02ec6078be50072006c0e9818d01a205d41328091092e001429c81310bfe0c6c014c029048e061417940d1831a074c01c8375036a35640e28273055e024424b80050a7204c42ff8029048d02e601884f90dda32b41ba85b51a76040c0898269176a01140b280b902e605e42968143036a034415782ab005902e619d85b5004600840b28113030202d465686ed008a2ed401884f9020634ec01f837501e2147c0dd80b901c603340d888b0817308dc1bd80b9001503c601880c3005a20ec07881b3027901d6316857900ea0fc20d7c3b70b1d010619d848f008104f621d813d095d058631083ea80eb01d41d78160825704941c640a595362c945228b3d014a2d42083c2e719e619ac30c402f820e05cc0178092820f0aec01640ff83a204ac07f81ae8057041c0154019803200aa017c4ab005d01ee03d802a810f021c015404f809e00aa037c06f0055038e071802a80a7014c01541d387ce00aa063c0c70055036606c802a81d303a40154135826a00aa000c001005502e625580b883a319d401541cf87de00aa001c003005507360ed802a8397074401541c98a3600aa0e1ccbb005507060e5802a816f02dc01541b9890a00aa078c0f1005505f60be802a836f1804015412f825e00aa0dac4a30055069e0d3802a8333066401541b3895608ca038c071005501b6036802a80d701ac01541b18bca00aa02bc0570055016e02d802a835f322401541ad84c200aa095c12b00550496092802a8247048c01541ab9a6600aa0d4c503005506965e4802a8347112c0154173895605ca0cec4470055066e268802a832f133c0154195899a00aa0b8c4bf0055059e25d802a82b712dc0154157894e00aa0a5c4a500550526241802a828712040154141889e00aa09fc24d0055043e269802a81fb136c01540d189b200aa066c4dd0055030e01881291831024e0b3814902ae00fc0bf85eb0c5a15e4049815a805f086c0174035859200d2050c53f014102ae19f80cc81230ac404840a18a6a0282053cd61006100ae07e8031025235846ae802a8147099413e409782c602aa040c639027e052c55840658a9e009c2a44043812e2fea01ec0650e250066695820f10ca094c3d083310031009e298853b0062009c05381ad01460f2408783cd0a1600f402182bd02e613142418d0b042e020410740a781460f240688531006204841e680270532150c07d80a702e602b40cc81f90946005c64e82ed00d502b615e801d0105029e1ba805e814715140138008813702b400b4027804e00c414c854318ee2ed406184a302e5009e0188531004e00f61e88054804f00f4018817302e205640b2802702c60a64298853b0a8a31dc5da8103007e02ec5f1801d069500f60188531028200f41e48121021e31dc05d820f005900f60b984bf0079022e0458143014e026c0d580a2820f12fc26581a88037006c08341938036206a05cc01b0171062e00d829e8313006c0f441878036207a0c2c01b08f5060e00d8bf082f3006c2b74173803615c20b5c01b0f75059e00d873882c3006c429415d8036200a0adc01b0e69055e00d8718829b006c3e0414980361d120a1c01b0e1503f600d881881f7006c1f240e780361f7a053c01b0ddd028e00d86d48137006c37e40958036204a03ac01b1091010e00d81230ae1009e021826b00ea0abc19f834104da009a047c11301f901ee242807b0a1d022e00d86ba80ff006c5f8881e805b006c362402b803615c4016400595722a5453a8b1914822cec59e8b2f0056071c07d80a70009017e0458614803700c427c805f01ce00fc03f808f025209946468d8700360e2c1fd8372811f01fc02f86c080ff00c46b080e700be00fc63383e307f6028c1ec807f092a05fc1138bd280ff00c402f80e70ffe04a428586ea80bf023c03f805f014600fc0738b830c5a15e40bf86df01270ebc6be408f814601fc0188b830c5a15e463383e3011e017c073803f02fe2e3c3ee408f8252023c2858030811f04a404a850101ce00c413285db191a361c00d825907160aa4049837280ff017c07380310fd204a428586d280bf02542808c8d011e028c01f851717b218b42bc80e702fe01fc02f8d830fad01fe01880e70252176c03f850b04b2165c04d408f814600fc28b8bd90c5a15e46c8837b02fe0fd41d7808e8137006c15440958136)) (q (ReplayFast.packedGroup 6 0x561e680b0802300c4007800b027e00445cb818f001a0a6408d81170cde002c09f801d038600c400581710006014419f80138c0e109a008c00d00620a6403384f9001606a40ce851f05d61412007c00b001a019c00781a9033a052c188812b0355003e00680310532019c001800b02de05b40b481a5003a06f41e6842b031200fc1ee818a801b00bc003c159000500161e68003802a000c0058013001a003c0188cad0dda00440a48007024a0cec0a581bd060e063c0028c0f015606040868163079233d400c4005801a003c01880430022007415e801500260014003836106b217da00cc04700b90056009800f00620044006800b00822e140a5816309ea13b41cc803b19ea063c04d4011801e000c0058157001a04fc0b181650479003e018800d0a16002c007833b0001003e005800d000e048c056400d800600c460e802c8007001c233846d001e000c06f803902a5000e005847308da00c4007800d000e185406f8203040a181c001829900420062007c00f005a003c00d800702ca058c65681f70126193c12f821d00fa00d42ff8527026e0d12007c00b001a001c007847308da03a4091801d195a0c440b2816302be00c40008011002a01c4010c54303550056239846d000e181c09640118e0a3052007c031001e1c1402c827e801f002c0dc80871a5207c2006c4730016003c0068015001e0044018401b81762fe200ac0a702460072007c00702f200c400784b5021200b2007c4730016029c00d400d82f20304003c02b0016008405b83c90062042c003811504e20a5c00780270142000403685370052031c01b8372800f00ac07d800b0056008405b8031000e045c0f58024800f042c01583cb0016008405b83c9006200340a081a3033a31d4003819506b2073403680730672038404682f704f9001e002800b000e059c00a8372800f002c05b8141033a00f41e580310046131401982bd04ca05d40034033801600c46ae8032807b002c0de81a70e6d008e0bb82d0801b00ac002800b0216008405b8d590046003201dc1bd007606fa006c0310056002c13e8373081200dc00681b4806f002c0cc82ad1a160af426240238056002c01080b7006213e42a7851f0aa235640a183c906b2070408f83390046019c070808d01f209f2011c00b00da00c46ac800b009e09f40cf802c804300ac1e48113176a00840808d6b0016009c05080cc804300dc693816502c6057c0808cad0dda002c0a18113176a00c427c802b067600141b485b50046008417a81ad178a074c0528c19003900de07d802b8056349c017803109f2004c015800b170a0cec276814701a60e64082800f00ca300c03080ed00dd00be00580b680570f5c009800b02020722009c001001700ac018801302b205940058c1902c61884656802d0232013411b8489006d00ae0058031002605640b28c190c422ed40c3811303060302009c013005600b2009c00b0c4200fc0188013017a061c0c9807f008a09040b5809505260684029402b805e030a009c0090026002c01580790c420e241b383d5047e075c2e4402b80160582009c00b0c420202005c02b007a002c08a8aa501d6012460c400b807a009c01e802b00260a44005804501ba014e568816b005a00c40c3818317a22be4315862f057a17642f1857b03da0b4c121860b041e084404a8085091e039c1ef837d0962101c1a7403d801600ac0b9810b007a014c5768595057e05ac57c822d0ca1014e01e804582fe037201ec02b0216002c29185e10062176c0518c6302e62a3c576865115ae071c66280cb02522ac2005c045007a00ac0898181016a027c5da81730216059400582c10cd9011601e802b0226060405a86ed195a01145da8013041e05cc0178489046e024a01ec6ed0056044c656804500622ed401e8013041e00bc0168bb10bb608d201ec02b022600c45858173007a01cc2a68551081e09f2015c03100b600ac018805300861bb4656805f03022ed402280b502e6061c0b280990151017e018811b053209fc0b9807280b70564029c053079a05cc1c440538c2a03ec01cc615000a017a015c02f002330640164005802209740188011079a001419d8375004a05cc01c8049005a0af4247802b007e0554299817f0c090126285802e80730dd40028011004a05cc015851f0a6e32e409d8493021600840dd803f01920dec0a6402b879a012425a4025879213e401285410a5e053c0908039079a035c262802b036a066400e84a080730cec15e819901b206d2012c14306760094029845f0072016c26281350579016e27c810b0276035a01cc143067605f408e82c701de155a012c143079213e41e680cd01fa03dc299815704ca012400e82bd08aa342c06b84c480230f34002803f004a0044014817300620f3419d805b007230640ae802d0246007404180c5021604e201cc031067600cc0978d610116024a019c01b005900a61ba803f000a0f3422c8025002200c427f84b502660d84085802900a601ec0cc815d003a0af406d402986ea116409984ff00620dec5e684990fc601dc05985db013900961ba80b70c420dec22c83b702662c32008cbe500620f241e6800506760dd401280270052044413d8d5903c2004463a8445032210c2014c03109f200cc034802880670394082851f015d00a6183851f00ca05cc0ce402589f2) (q (ReplayFast.packedGroup 3 0x1c01f80130022000c007800d0016024400c8057084e02fc00a4019800a00340188d5904fd004e0b7800280230034018800b002205040ea8d59028900460068031001606340ce80f2800b000c002840b006209fc27a800f000601e403183d50c4a0efa007c00d0062000c005806700c20a640078cfb002210c413f81a304d2356408d85bf01f6049c025401180060f34047400f8016003c09f801d0386003401882990022059c00c811b022e14cc13f84f500aa004a00cc00b001a003c0088197000600c40cd813f003a0a6403980188023002c007813f003a00340188299000600446ac8551021e006613f8113007e) (ReplayFast.packedGroup 2 0x409480028003000c00080cf001e0392000c00302d205b40b78159006200340028297001e002c09383d3098a0f5400385370786005c0a880010c4a0074036801e800f000c0ac816f02d205b42628008800b00340058005000e035403981971ab1001e001816d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18819 : (runProg 6 (evenMask 217) (s18819,get4 s18819 0) p18819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h14 h30 h32 h64 h78 h79 h91 h96 h106 h109 h111
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u14 Z1503 14) 30) 32)
  have u26 := (R u32 (R u30 (R u14 Z1512 14) 30) 32)
  have u22 := (R u32 (R u30 (R u14 Z1514 14) 30) 32)
  have u62 := (R u32 (R u30 (R u14 Z1516 14) 30) 32)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u79 Z2431 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2440 79) 109) 111)
  have u103 := (R u111 (R u109 (R u79 Z2442 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2443 79) 109) 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s18819 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5556 u29 29) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1103,Z6785,Z1103,Z1103⟩,(R u121 (R u117 Z2544 117) 121),Z3806⟩,⟨⟨(R u65 Z213 65),(R Z5807 u107 107),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1338,Z7140,Z1338,Z1338⟩,(R u117 Z2782 117),(R Z4604 u107 107)⟩,⟨⟨(R u4 Z560 4),Z6154,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z7473 u64 64),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u121 Z2973 121),(R Z5187 u22 22)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z6498,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,Z2050,Z3352,(R (R (R Z5375 u26 26) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5653 u103 103) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,Z6864,Z1137,Z1137⟩,Z2645,Z3875⟩,⟨⟨(R u4 Z335 4),(R Z5856 u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z7264 u64 64),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R u53 Z2820 53),(R (R Z5059 u22 22) u29 29)⟩,⟨⟨(R u79 Z637 79),Z6238,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u68 Z1848 68),Z7586,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R (R Z3050 u91 91) u107 107) u127 127),(R (R Z5228 u29 29) u112 112)⟩,⟨⟨Z908,Z6622,Z908,Z908⟩,Z2150,Z3428,(R Z5403 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5704 u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1181,Z6973,Z1181,Z1181⟩,Z2692,(R (R Z4182 u22 22) u62 62)⟩,⟨⟨(R u68 Z377 68),Z5982,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z7364,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,Z2895,(R (R (R Z5106 u22 22) u29 29) u107 107)⟩,⟨⟨(R u14 Z663 14),Z6314,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z7656,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,Z3095,(R Z5302 u127 127)⟩,⟨⟨Z970,(R Z6710 u64 64),Z970,Z970⟩,(R (R (R Z2291 u106 106) u107 107) u112 112),Z3613,(R (R (R Z5462 u62 62) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5774 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1234 u96 96),Z7066,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u117 Z2737 117),(R (R Z4310 u26 26) u127 127)⟩,⟨⟨Z469,Z6074,Z469,Z469⟩,⟨Z1706,Z7430,Z1706,Z1706⟩,(R u57 Z2929 57),(R (R Z5154 u22 22) u106 106)⟩,⟨⟨(R u79 Z739 79),Z6402,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1968,Z7770,Z1968,Z1968⟩,(R (R Z3232 u47 47) u64 64),(R (R Z5337 u26 26) u29 29)⟩,⟨⟨(R u68 Z1012 68),(R Z6747 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u14 Z2366 14),Z3708,(R (R Z5531 u29 29) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5567 u29 29) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1115,(R Z6792 u64 64),Z1115,Z1115⟩,Z2581,Z3830⟩,⟨⟨Z264,(R (R Z5815 u107 107) u127 127),Z264,Z264⟩,⟨Z1347,(R Z7169 u64 64),Z1347,Z1347⟩,(R u117 Z2786 117),(R (R Z4666 u62 62) u112 112)⟩,⟨⟨(R u4 Z566 4),Z6174,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z7478 u64 64),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u121 Z2979 121),(R (R Z5191 u22 22) u127 127)⟩,⟨⟨(R u65 Z843 65),Z6514,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2072,Z3359,(R (R (R Z5380 u26 26) u62 62) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5667 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1157,(R Z6880 u64 64),Z1157,Z1157⟩,Z2661,Z3883⟩,⟨⟨(R u4 Z345 4),(R Z5865 u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7298,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u117 Z2845 117),(R (R Z5072 u22 22) u127 127)⟩,⟨⟨(R u109 (R u79 Z641 79) 109),Z6258,(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R u68 Z1857 68),Z7601,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z3074 u64 64),(R (R Z5234 u29 29) u127 127)⟩,⟨⟨Z915,Z6638,Z915,Z915⟩,Z2161,Z3491,(R Z5409 u26 26)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5715 u62 62) u103 103) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1209,Z7005,Z1209,Z1209⟩,Z2699,(R Z4198 u29 29)⟩,⟨⟨(R u1 Z389 1),Z6002,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1614 32),(R Z7387 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2899,(R (R Z5128 u22 22) u106 106)⟩,⟨⟨(R u14 Z667 14),Z6330,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1939,(R Z7677 u64 64),Z1939,Z1939⟩,Z3099,(R (R (R Z5320 u26 26) u91 91) u112 112)⟩,⟨⟨(R u4 Z980 4),Z6719,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u111 (R u109 Z2322 109) 111),Z3633,(R (R Z5478 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5779 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1271 121),Z7077,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u117 Z2742 117),(R (R Z4368 u91 91) u127 127)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z6094,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1735,Z7439,Z1735,Z1735⟩,(R u121 Z2934 121),(R (R Z5159 u22 22) u107 107)⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z6422,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1973,Z7787,Z1973,Z1973⟩,Z3301,(R (R Z5354 u26 26) u107 107)⟩,⟨⟨Z1023,Z6767,Z1023,Z1023⟩,Z2467,Z3732,(R (R Z5538 u29 29) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5571 u29 29) u112 112) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1124 u94 94),Z6820,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2608,Z3854⟩,⟨⟨(R Z279 u78 78),(R Z5844 u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1394,Z7220,Z1394,Z1394⟩,Z2806,(R Z4690 u127 127)⟩,⟨⟨(R u68 Z581 68),Z6202,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1827 4),(R Z7488 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z3002 57),(R (R Z5201 u26 26) u112 112)⟩,⟨⟨Z864,Z6570,Z864,Z864⟩,(R (R Z2081 u103 103) u112 112),Z3385,(R (R Z5387 u26 26) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5671 u106 106) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1163,Z6892,Z1163,Z1163⟩,Z2667,(R Z4124 u22 22)⟩,⟨⟨(R u4 Z353 4),Z5895,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1553,(R Z7306 u64 64),Z1553,Z1553⟩,(R Z2880 u64 64),(R (R (R Z5081 u22 22) u26 26) u112 112)⟩,⟨⟨(R u14 Z654 14),Z6274,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u68 Z1863 68),Z7637,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3085,(R (R Z5261 u103 103) u112 112)⟩,⟨⟨Z941,Z6658,Z941,Z941⟩,Z2245,Z3501,(R (R Z5416 u26 26) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5722 u103 103) u107 107),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1218,Z7044,Z1218,Z1218⟩,Z2713,(R Z4252 u127 127)⟩,⟨⟨(R u65 Z421 65),Z6022,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1623 32),(R Z7410 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2904,(R (R (R Z5141 u22 22) u103 103) u112 112)⟩,⟨⟨(R u30 (R u14 Z671 14) 30),Z6350,(R u30 (R u14 Z671 14) 30),(R u30 (R u14 Z671 14) 30)⟩,⟨Z1950,Z7699,Z1950,Z1950⟩,Z3103,(R (R (R Z5326 u26 26) u91 91) u127 127)⟩,⟨⟨(R u4 Z989 4),Z6733,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u111 (R u109 Z2332 109) 111),Z3647,(R (R Z5497 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5783 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1317,Z7098,Z1317,Z1317⟩,(R u117 Z2748 117),(R Z4410 u29 29)⟩,⟨⟨Z517,Z6114,Z517,Z517⟩,⟨(R Z1760 u106 106),Z7455,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u121 Z2942 121),(R (R Z5172 u22 22) u112 112)⟩,⟨⟨(R u79 Z748 79),Z6442,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1984,Z7833,Z1984,Z1984⟩,(R (R (R Z3314 u96 96) u112 112) u127 127),(R (R Z5362 u26 26) u127 127)⟩,⟨⟨(R u117 Z1058 117),Z6773,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R Z2477 u47 47) u64 64),Z3761,(R (R Z5546 u29 29) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5582 u29 29) u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1128 u94 94),Z6851,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2622,Z3862⟩,⟨⟨(R Z303 u15 15),(R (R Z5851 u112 112) u127 127),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1436,(R Z7247 u64 64),Z1436,Z1436⟩,(R u53 Z2810 53),(R Z4708 u127 127)⟩,⟨⟨(R u68 Z589 68),Z6218,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1834 4),Z7569,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z3012 57),(R (R Z5220 u62 62) u91 91)⟩,⟨⟨(R (R Z890 u22 22) u26 26),Z6602,(R (R Z890 u22 22) u26 26),(R (R Z890 u22 22) u26 26)⟩,(R u121 (R u109 Z2126 109) 121),Z3422,(R (R Z5399 u26 26) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5679 u107 107) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1177,Z6923,Z1177,Z1177⟩,Z2672,(R Z4166 u22 22)⟩,⟨⟨(R u68 Z367 68),Z5966,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1571,Z7334,Z1571,Z1571⟩,Z2891,(R (R Z5096 u22 22) u91 91)⟩,⟨⟨(R u30 (R u14 Z658 14) 30),Z6294,(R u30 (R u14 Z658 14) 30),(R u30 (R u14 Z658 14) 30)⟩,⟨(R u117 Z1903 117),(R Z7642 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3089,(R (R Z5283 u62 62) u107 107)⟩,⟨⟨Z966,Z6682,Z966,Z966⟩,Z2264,Z3539,(R (R Z5428 u29 29) u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5748 u62 62) u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1230 u96 96),Z7059,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2717,(R Z4290 u26 26)⟩,⟨⟨(R u65 Z428 65),Z6042,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1689 65),Z7423,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2908,(R (R (R Z5148 u22 22) u106 106) u107 107)⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z6382,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1961,Z7707,Z1961,Z1961⟩,(R (R Z3206 u94 94) u125 125),(R (R (R Z5331 u26 26) u29 29) u107 107)⟩,⟨⟨(R u68 Z1004 68),Z6742,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2348,Z3675,(R (R Z5523 u29 29) u107 107)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5802 u107 107),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1330,(R Z7117 u64 64),Z1330,Z1330⟩,(R u53 Z2756 53),(R (R Z4520 u103 103) u107 107)⟩,⟨⟨(R u4 Z551 4),Z6138,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1782,(R Z7460 u64 64),Z1782,Z1782⟩,Z2946,(R (R (R Z5177 u22 22) u112 112) u127 127)⟩,⟨⟨(R u79 Z752 79),Z6470,(R u79 Z752 79),(R u79 Z752 79)⟩,Z2033,Z3337,(R (R Z5369 u26 26) u103 103)⟩,⟨⟨(R u117 Z1065 117),(R Z6778 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2507,Z3780,(R (R (R Z5552 u29 29) u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5557 u29 29) u62 62) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1105,Z6787,Z1105,Z1105⟩,(R u121 (R u117 Z2550 117) 121),Z3823⟩,⟨⟨Z225,(R Z5808 u107 107),Z225,Z225⟩,⟨(R Z1339 u94 94),Z7141,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u117 Z2783 117),(R (R Z4613 u62 62) u107 107)⟩,⟨⟨(R u4 Z561 4),Z6162,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1814 u103 103),Z7474,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2974 121),(R (R Z5188 u22 22) u62 62)⟩,⟨⟨Z811,Z6502,Z811,Z811⟩,Z2052,Z3353,(R (R Z5376 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5654 u103 103) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,Z6869,Z1146,Z1146⟩,Z2648,Z3880⟩,⟨⟨(R u4 Z339 4),(R Z5859 u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1446 u96 96),(R Z7282 u64 64),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u53 Z2821 53),(R (R Z5062 u22 22) u103 103)⟩,⟨⟨(R u109 (R u79 Z638 79) 109),Z6242,(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨(R u68 Z1851 68),(R Z7587 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3052,(R Z5231 u29 29)⟩,⟨⟨Z911,(R Z6626 u64 64),Z911,Z911⟩,Z2151,Z3430,(R Z5404 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5707 u62 62) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1182,(R Z6981 u64 64),Z1182,Z1182⟩,Z2693,(R (R Z4184 u22 22) u62 62)⟩,⟨⟨(R u68 Z378 68),Z5986,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z7365,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,Z2896,(R (R (R Z5108 u22 22) u29 29) u112 112)⟩,⟨⟨(R u30 (R u14 Z664 14) 30),Z6318,(R u30 (R u14 Z664 14) 30),(R u30 (R u14 Z664 14) 30)⟩,⟨Z1924,(R Z7659 u64 64),Z1924,Z1924⟩,Z3096,(R Z5305 u62 62)⟩,⟨⟨(R u4 Z973 4),Z6713,(R u4 Z973 4),(R u4 Z973 4)⟩,(R (R Z2292 u106 106) u107 107),Z3614,(R (R (R Z5471 u62 62) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5775 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1235,(R Z7067 u64 64),Z1235,Z1235⟩,(R u117 Z2738 117),(R Z4354 u91 91)⟩,⟨⟨(R Z487 u78 78),Z6078,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1712,(R Z7433 u64 64),Z1712,Z1712⟩,(R u121 Z2930 121),(R (R (R Z5155 u22 22) u62 62) u106 106)⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z6406,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1970,Z7782,Z1970,Z1970⟩,(R Z3233 u64 64),(R (R (R Z5339 u26 26) u29 29) u127 127)⟩,⟨⟨(R u68 Z1013 68),Z6748,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u109 Z2382 109),Z3710,(R (R (R Z5533 u29 29) u103 103) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5568 u29 29) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1118,Z6806,Z1118,Z1118⟩,Z2585,Z3835⟩,⟨⟨Z270,(R Z5838 u112 112),Z270,Z270⟩,⟨Z1349,Z7193,Z1349,Z1349⟩,(R u117 Z2787 117),(R (R Z4668 u62 62) u112 112)⟩,⟨⟨(R u68 Z574 68),Z6178,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1818,Z7481,Z1818,Z1818⟩,(R u121 Z2981 121),(R (R (R Z5192 u22 22) u62 62) u127 127)⟩,⟨⟨(R u65 Z849 65),Z6518,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2077 u103 103) u112 112),Z3375,(R (R (R Z5381 u26 26) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5668 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1158,(R Z6883 u64 64),Z1158,Z1158⟩,Z2663,Z3884⟩,⟨⟨(R u4 Z346 4),(R Z5867 u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7301,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2859,(R (R (R Z5074 u22 22) u26 26) u29 29)⟩,⟨⟨(R u109 Z644 109),Z6262,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u68 Z1859 68),(R Z7604 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z3075 u64 64),(R Z5247 u103 103)⟩,⟨⟨Z935,Z6646,Z935,Z935⟩,Z2198,Z3495,(R (R Z5411 u26 26) u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5719 u103 103) u107 107),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1211,(R Z7008 u64 64),Z1211,Z1211⟩,Z2703,Z4236⟩,⟨⟨(R u1 Z398 1),Z6006,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z7391 u64 64),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,Z2900,(R (R Z5131 u22 22) u112 112)⟩,⟨⟨(R u30 (R u14 Z668 14) 30),Z6334,(R u30 (R u14 Z668 14) 30),(R u30 (R u14 Z668 14) 30)⟩,⟨Z1942,(R Z7681 u64 64),Z1942,Z1942⟩,Z3100,(R (R Z5321 u26 26) u91 91)⟩,⟨⟨(R u4 Z984 4),Z6722,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u111 (R u109 Z2323 109) 111),Z3639,(R (R (R Z5480 u91 91) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5780 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1279 121),Z7078,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u117 Z2744 117),(R (R Z4382 u29 29) u106 106)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z6102,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1738,Z7440,Z1738,Z1738⟩,(R u121 Z2936 121),(R (R Z5161 u22 22) u107 107)⟩,⟨⟨(R u79 Z745 79),Z6426,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1974,(R Z7790 u64 64),Z1974,Z1974⟩,(R (R Z3311 u112 112) u127 127),(R (R Z5356 u26 26) u112 112)⟩,⟨⟨(R (R Z1044 u22 22) u29 29),Z6768,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,Z2469,Z3756,(R (R (R Z5541 u29 29) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5575 u29 29) u62 62),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,(R Z6828 u64 64),Z1125,Z1125⟩,Z2610,Z3859⟩,⟨⟨(R Z280 u78 78),(R (R Z5845 u62 62) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 Z1401 32),(R Z7226 u64 64),(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u53 Z2807 53),(R Z4702 u62 62)⟩,⟨⟨(R u68 Z583 68),Z6206,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1828 4),(R Z7511 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z3003 57),(R Z5205 u26 26)⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z6578,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,(R Z2082 u112 112),Z3386,(R (R (R Z5388 u26 26) u62 62) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5674 u107 107),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1164,Z6910,Z1164,Z1164⟩,Z2668,(R (R Z4126 u22 22) u26 26)⟩,⟨⟨(R u68 Z361 68),Z5954,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1558 32),Z7320,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R Z2881 u64 64),(R (R (R Z5087 u22 22) u26 26) u127 127)⟩,⟨⟨(R u30 (R u14 Z655 14) 30),Z6278,(R u30 (R u14 Z655 14) 30),(R u30 (R u14 Z655 14) 30)⟩,⟨(R u68 Z1864 68),Z7638,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3086,(R (R Z5266 u62 62) u103 103)⟩,⟨⟨Z942,Z6666,Z942,Z942⟩,Z2247,Z3503,(R (R (R Z5417 u26 26) u62 62) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5723 u62 62) u103 103) u107 107),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1221,Z7048,Z1221,Z1221⟩,Z2714,(R (R Z4258 u26 26) u29 29)⟩,⟨⟨(R u65 Z422 65),Z6030,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u32 Z1631 32) u64 64),Z7414,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,Z2905,(R (R Z5144 u22 22) u103 103)⟩,⟨⟨(R u30 (R u14 Z672 14) 30),Z6354,(R u30 (R u14 Z672 14) 30),(R u30 (R u14 Z672 14) 30)⟩,⟨Z1952,Z7700,Z1952,Z1952⟩,Z3104,(R (R Z5328 u26 26) u29 29)⟩,⟨⟨(R u4 Z990 4),Z6737,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u111 (R u109 Z2334 109) 111),Z3649,(R Z5500 u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5787 u106 106) u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1322,Z7107,Z1322,Z1322⟩,(R u117 Z2751 117),(R (R Z4414 u29 29) u62 62)⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z6118,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1761,Z7456,Z1761,Z1761⟩,(R u121 Z2943 121),(R (R Z5174 u22 22) u112 112)⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z6446 u64 64),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R Z1998 u47 47),(R Z7836 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R (R (R Z3315 u96 96) u112 112) u127 127),(R (R (R Z5363 u26 26) u103 103) u106 106)⟩,⟨⟨(R u117 Z1059 117),Z6774,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R (R Z2478 u47 47) u64 64),Z3762,(R (R Z5548 u29 29) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5584 u29 29) u62 62),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,Z6852,Z1129,Z1129⟩,Z2623,Z3863⟩,⟨⟨(R Z307 u15 15),(R (R (R Z5852 u62 62) u112 112) u127 127),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R (R Z1441 u91 91) u96 96),Z7259,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u53 Z2817 53),(R Z4714 u62 62)⟩,⟨⟨(R u68 Z590 68),Z6226,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1836 4),Z7576,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z3013 57),(R (R Z5224 u29 29) u103 103)⟩,⟨⟨Z895,Z6606,Z895,Z895⟩,(R u121 (R u109 Z2128 109) 121),Z3424,(R (R Z5400 u26 26) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5691 u62 62) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1178,Z6937,Z1178,Z1178⟩,Z2677,(R Z4174 u22 22)⟩,⟨⟨(R u68 Z371 68),Z5970,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u79 Z1593 79),Z7337,(R u79 Z1593 79),(R u79 Z1593 79)⟩,Z2892,(R (R (R Z5100 u22 22) u62 62) u91 91)⟩,⟨⟨(R u14 Z659 14),Z6298,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z7653,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,Z3091,(R (R Z5284 u107 107) u127 127)⟩,⟨⟨(R Z967 u91 91),(R Z6686 u64 64),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2267,Z3550,(R (R (R Z5429 u29 29) u62 62) u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5749 u103 103) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1231,Z7062,Z1231,Z1231⟩,Z2718,(R Z4291 u26 26)⟩,⟨⟨Z436,Z6054,Z436,Z436⟩,⟨(R u65 Z1694 65),Z7425,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2909,(R (R (R Z5150 u22 22) u106 106) u112 112)⟩,⟨⟨(R u79 Z736 79),Z6386,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1963,(R Z7722 u64 64),Z1963,Z1963⟩,(R (R Z3207 u94 94) u125 125),(R (R (R Z5333 u26 26) u29 29) u112 112)⟩,⟨⟨(R u68 Z1006 68),Z6743,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2359,Z3684,(R (R Z5525 u29 29) u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5803 u107 107),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1335 u94 94),Z7119,(R Z1335 u94 94),(R Z1335 u94 94)⟩,(R u53 Z2759 53),(R (R Z4546 u62 62) u103 103)⟩,⟨⟨(R u4 Z554 4),Z6142,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1787,Z7462,Z1787,Z1787⟩,(R u57 Z2948 57),(R (R Z5182 u22 22) u127 127)⟩,⟨⟨Z758,Z6478,Z758,Z758⟩,Z2038,Z3339,(R (R Z5370 u26 26) u103 103)⟩,⟨⟨(R u117 Z1067 117),Z6781,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u57 (R u53 Z2512 53) 57),Z3787,(R (R Z5553 u29 29) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5558 u29 29) u107 107) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,Z6788,Z1108,Z1108⟩,(R u121 (R u117 Z2551 117) 121),Z3827⟩,⟨⟨Z228,(R (R Z5809 u62 62) u107 107),Z228,Z228⟩,⟨(R Z1340 u94 94),(R Z7144 u64 64),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u117 Z2784 117),(R Z4652 u112 112)⟩,⟨⟨(R u4 Z563 4),(R Z6166 u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1815 u107 107),Z7475,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u121 Z2976 121),(R (R Z5189 u22 22) u127 127)⟩,⟨⟨(R u1 Z814 1),Z6510,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2056,Z3355,(R (R Z5378 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5662 u103 103) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1151,Z6870,Z1151,Z1151⟩,Z2649,Z3881⟩,⟨⟨(R u4 Z340 4),(R Z5861 u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1487,Z7295,Z1487,Z1487⟩,(R u117 Z2833 117),(R (R Z5066 u22 22) u112 112)⟩,⟨⟨(R u79 Z639 79),Z6246,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u68 Z1853 68),Z7599,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3072,(R Z5232 u29 29)⟩,⟨⟨Z913,Z6630,Z913,Z913⟩,Z2154,Z3488,(R Z5405 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5708 u103 103) u106 106) u107 107),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1191 32),Z7003,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2694,(R Z4190 u26 26)⟩,⟨⟨(R u68 Z379 68),Z5994,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1611 32),Z7366,(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2897,(R (R (R Z5113 u22 22) u29 29) u62 62)⟩,⟨⟨(R u14 Z665 14),Z6322,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1935,(R Z7666 u64 64),Z1935,Z1935⟩,Z3097,(R (R Z5312 u62 62) u127 127)⟩,⟨⟨(R u4 Z976 4),Z6715,(R u4 Z976 4),(R u4 Z976 4)⟩,(R (R Z2293 u107 107) u112 112),Z3619,(R (R (R Z5472 u91 91) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5776 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1268 121),Z7073,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u117 Z2740 117),(R (R Z4362 u62 62) u91 91)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z6082,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1729,Z7435,Z1729,Z1729⟩,(R u121 Z2932 121),(R (R (R Z5156 u22 22) u106 106) u127 127)⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z6414,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1971,Z7783,Z1971,Z1971⟩,(R (R Z3234 u47 47) u64 64),(R (R Z5352 u26 26) u103 103)⟩,⟨⟨(R u68 Z1015 68),Z6755,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R (R Z2400 u78 78) u106 106) u112 112),Z3712,(R (R (R Z5535 u29 29) u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5569 u29 29) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1121,Z6809,Z1121,Z1121⟩,Z2602,Z3837⟩,⟨⟨(R Z275 u78 78),(R Z5839 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1355,Z7197,Z1355,Z1355⟩,(R u117 Z2788 117),Z4676⟩,⟨⟨(R u68 Z577 68),Z6182,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1822 4),(R Z7482 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2999,(R (R Z5193 u26 26) u91 91)⟩,⟨⟨(R u65 Z851 65),Z6526,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2078 u103 103) u112 112),Z3382,(R (R (R Z5383 u26 26) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5669 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1160,Z6888,Z1160,Z1160⟩,Z2665,Z3885⟩,⟨⟨(R u4 Z347 4),(R (R Z5868 u62 62) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7302,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2871,(R (R Z5076 u22 22) u26 26)⟩,⟨⟨(R u109 Z645 109),Z6266,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u68 Z1860 68),(R Z7622 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3083,(R Z5251 u112 112)⟩,⟨⟨Z938,(R Z6650 u64 64),Z938,Z938⟩,Z2242,Z3496,(R Z5412 u26 26)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5720 u103 103) u107 107),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1212,(R Z7026 u64 64),Z1212,Z1212⟩,Z2709,(R Z4246 u62 62)⟩,⟨⟨(R u65 Z415 65),Z6010,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z7394 u64 64),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,Z2902,(R Z5134 u22 22)⟩,⟨⟨(R u30 (R u14 Z669 14) 30),Z6342,(R u30 (R u14 Z669 14) 30),(R u30 (R u14 Z669 14) 30)⟩,⟨Z1945,(R Z7684 u64 64),Z1945,Z1945⟩,Z3101,(R (R Z5324 u26 26) u91 91)⟩,⟨⟨(R u4 Z986 4),Z6731,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u111 (R u109 Z2325 109) 111),Z3641,(R (R (R Z5493 u91 91) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5781 u62 62) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1280 121),(R Z7081 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u117 Z2745 117),(R Z4398 u29 29)⟩,⟨⟨(R Z514 u15 15),Z6106,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1739,(R Z7443 u64 64),Z1739,Z1739⟩,(R u121 Z2937 121),(R (R Z5162 u22 22) u107 107)⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z6430,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1975,(R Z7793 u64 64),Z1975,Z1975⟩,(R (R Z3312 u96 96) u127 127),(R Z5359 u26 26)⟩,⟨⟨(R u117 Z1053 117),Z6770,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2472,Z3758,(R (R (R Z5542 u29 29) u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5576 u29 29) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1126 u94 94),Z6830,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2611,Z3860⟩,⟨⟨Z281,(R (R Z5846 u112 112) u127 127),Z281,Z281⟩,⟨(R Z1418 u26 26),Z7229,(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u53 Z2808 53),(R Z4704 u62 62)⟩,⟨⟨(R u68 Z586 68),Z6210,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1831 4),Z7533,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z3010 57),(R (R Z5207 u26 26) u127 127)⟩,⟨⟨(R Z887 u22 22),Z6586,(R Z887 u22 22),(R Z887 u22 22)⟩,(R u57 Z2086 57),Z3390,(R (R (R Z5389 u26 26) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5675 u107 107),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1165,Z6919,Z1165,Z1165⟩,Z2670,(R (R Z4130 u22 22) u91 91)⟩,⟨⟨(R u68 Z365 68),Z5958,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1560 32),Z7323,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R Z2883 u64 64),(R (R (R Z5088 u22 22) u29 29) u91 91)⟩,⟨⟨(R u14 Z656 14),Z6286,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1865,Z7639,Z1865,Z1865⟩,Z3087,(R (R Z5275 u62 62) u106 106)⟩,⟨⟨Z956,(R Z6670 u64 64),Z956,Z956⟩,Z2248,Z3505,(R (R (R Z5422 u29 29) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5737 u103 103) u112 112) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1224,Z7053,Z1224,Z1224⟩,Z2715,(R (R Z4260 u26 26) u29 29)⟩,⟨⟨(R u65 Z424 65),Z6034,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),Z7421,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2906,(R (R (R Z5146 u22 22) u62 62) u103 103)⟩,⟨⟨(R u79 Z733 79),Z6358,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1954,Z7701,Z1954,Z1954⟩,(R u57 (R u53 Z3116 53) 57),(R (R (R Z5329 u26 26) u29 29) u103 103)⟩,⟨⟨(R u68 Z999 68),Z6739,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u111 (R u109 Z2336 109) 111),Z3651,(R (R (R Z5508 u62 62) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5788 u62 62) u106 106) u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1328,Z7109,Z1328,Z1328⟩,(R (R u117 Z2752 117) u125 125),(R (R Z4418 u29 29) u127 127)⟩,⟨⟨Z546,Z6122,Z546,Z546⟩,⟨(R Z1762 u106 106),Z7457,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u121 Z2944 121),(R (R Z5175 u22 22) u112 112)⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z6450,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z2030,(R Z7839 u64 64),Z2030,Z2030⟩,(R (R Z3316 u96 96) u112 112),(R (R (R Z5364 u26 26) u103 103) u107 107)⟩,⟨⟨(R u117 Z1062 117),Z6775,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R Z2479 u47 47) u64 64),Z3775,(R (R (R Z5549 u29 29) u62 62) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5585 u29 29) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,(R Z6855 u64 64),Z1134,Z1134⟩,Z2635,Z3866⟩,⟨⟨(R Z330 u103 103),Z5854,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R (R Z1442 u91 91) u96 96),Z7260,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R u53 Z2818 53),(R (R Z4730 u62 62) u127 127)⟩,⟨⟨(R u68 Z592 68),(R Z6230 u64 64),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1837 4),(R Z7577 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z3014 57),(R (R Z5225 u29 29) u106 106)⟩,⟨⟨Z899,Z6610,Z899,Z899⟩,Z2147,Z3425,(R (R (R Z5401 u26 26) u62 62) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5692 u112 112) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1179,(R Z6945 u64 64),Z1179,Z1179⟩,Z2678,(R Z4176 u22 22)⟩,⟨⟨(R u68 Z372 68),Z5974,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z7342 u64 64),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,Z2893,(R (R (R Z5101 u22 22) u91 91) u127 127)⟩,⟨⟨(R u30 (R u14 Z660 14) 30),Z6302,(R u30 (R u14 Z660 14) 30),(R u30 (R u14 Z660 14) 30)⟩,⟨(R u117 Z1907 117),Z7654,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z3092,(R Z5294 u112 112)⟩,⟨⟨(R Z968 u91 91),Z6694,(R Z968 u91 91),(R Z968 u91 91)⟩,(R (R (R Z2289 u106 106) u107 107) u112 112),Z3581,(R (R (R Z5430 u29 29) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5759 u62 62) u106 106) u107 107),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1232 u96 96),Z7063,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u53 Z2724 53),(R Z4300 u26 26)⟩,⟨⟨Z440,Z6058,Z440,Z440⟩,⟨(R u65 Z1698 65),Z7428,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2910,(R (R Z5151 u22 22) u106 106)⟩,⟨⟨(R u79 Z737 79),Z6394,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1965,(R Z7726 u64 64),Z1965,Z1965⟩,(R (R Z3208 u94 94) u125 125),(R (R Z5334 u26 26) u29 29)⟩,⟨⟨(R u68 Z1008 68),Z6744,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u14 Z2361 14),Z3691,(R Z5528 u29 29)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5804 u107 107),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1336 u94 94),Z7122,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u117 Z2780 117),(R (R Z4564 u106 106) u112 112)⟩,⟨⟨(R u4 Z555 4),Z6146,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1788,Z7464,Z1788,Z1788⟩,(R u57 Z2949 57),(R (R Z5185 u22 22) u62 62)⟩,⟨⟨(R u32 (R u14 Z772 14) 32),Z6486,(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,Z2044,Z3341,(R (R (R Z5372 u26 26) u103 103) u127 127)⟩,⟨⟨(R u117 Z1069 117),Z6782,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u57 (R u53 Z2518 53) 57),Z3794,(R (R Z5554 u29 29) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5566 u29 29) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,Z6789,Z1114,Z1114⟩,Z2576,Z3829⟩,⟨⟨(R Z251 u22 22),(R (R Z5810 u107 107) u127 127),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1346,(R Z7166 u64 64),Z1346,Z1346⟩,(R u117 Z2785 117),(R Z4656 u112 112)⟩,⟨⟨(R u4 Z564 4),Z6170,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1816 u103 103) u107 107),Z7477,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,(R u121 Z2977 121),(R (R Z5190 u22 22) u62 62)⟩,⟨⟨(R u65 Z840 65),Z6513,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2068,Z3357,(R (R Z5379 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5666 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1156,(R Z6873 u64 64),Z1156,Z1156⟩,Z2660,Z3882⟩,⟨⟨(R u4 Z341 4),(R (R Z5862 u62 62) u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7296,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u117 Z2836 117),(R (R Z5071 u22 22) u62 62)⟩,⟨⟨(R u109 (R u79 Z640 79) 109),Z6250,(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨(R u68 Z1854 68),Z7600,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z3073 u64 64),(R (R Z5233 u29 29) u62 62)⟩,⟨⟨Z914,Z6634,Z914,Z914⟩,Z2157,Z3489,(R (R Z5407 u26 26) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5714 u103 103) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1205 u22 22),Z7004,(R Z1205 u22 22),(R Z1205 u22 22)⟩,Z2697,(R Z4196 u91 91)⟩,⟨⟨Z387,Z5998,Z387,Z387⟩,⟨(R u32 Z1612 32),(R Z7369 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2898,(R (R (R Z5114 u22 22) u29 29) u127 127)⟩,⟨⟨(R u30 (R u14 Z666 14) 30),Z6326,(R u30 (R u14 Z666 14) 30),(R u30 (R u14 Z666 14) 30)⟩,⟨Z1937,(R Z7672 u64 64),Z1937,Z1937⟩,Z3098,(R (R (R Z5317 u26 26) u91 91) u106 106)⟩,⟨⟨(R u4 Z978 4),Z6718,(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R Z2294 u106 106) u112 112),Z3632,(R (R (R Z5474 u91 91) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5778 u106 106) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1270 121),Z7076,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u117 Z2741 117),(R (R Z4364 u62 62) u91 91)⟩,⟨⟨(R Z490 u106 106),Z6086,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1734,Z7438,Z1734,Z1734⟩,(R u121 Z2933 121),(R (R (R Z5158 u22 22) u107 107) u112 112)⟩,⟨⟨(R u79 Z743 79),Z6418,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1972,Z7785,Z1972,Z1972⟩,(R (R Z3235 u47 47) u64 64),(R (R Z5353 u26 26) u106 106)⟩,⟨⟨(R u68 Z1016 68),Z6764,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2465,Z3729,(R (R Z5537 u29 29) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5570 u29 29) u62 62) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1123 u94 94),Z6818,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2607,Z3839⟩,⟨⟨(R Z276 u78 78),(R Z5843 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1358,(R Z7201 u64 64),Z1358,Z1358⟩,(R u117 Z2789 117),(R Z4686 u62 62)⟩,⟨⟨(R u68 Z580 68),Z6190,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1825 4),(R Z7485 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z3000 57),(R (R Z5197 u26 26) u103 103)⟩,⟨⟨Z859,(R Z6530 u64 64),Z859,Z859⟩,(R (R Z2080 u103 103) u112 112),Z3384,(R (R Z5386 u26 26) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5670 u62 62) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1161,Z6889,Z1161,Z1161⟩,Z2666,Z3886⟩,⟨⟨(R u4 Z352 4),(R Z5869 u62 62),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1499 u125 125),Z7303,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2878,(R (R (R Z5079 u22 22) u26 26) u107 107)⟩,⟨⟨(R u14 Z653 14),Z6270,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u68 Z1862 68),Z7634,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3084,Z5255⟩,⟨⟨Z940,Z6654,Z940,Z940⟩,Z2243,Z3498,(R (R Z5414 u26 26) u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5721 u103 103) u107 107),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1215,Z7038,Z1215,Z1215⟩,Z2710,(R Z4250 u127 127)⟩,⟨⟨(R u65 Z418 65),Z6014,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z7397 u64 64),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,Z2903,(R (R Z5137 u22 22) u127 127)⟩,⟨⟨(R u14 Z670 14),(R Z6346 u64 64),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1946,(R Z7687 u64 64),Z1946,Z1946⟩,Z3102,(R (R (R Z5325 u26 26) u62 62) u91 91)⟩,⟨⟨(R u4 Z987 4),Z6732,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u109 Z2326 109),Z3642,(R Z5494 u91 91)⟩⟩,⟨⟨⟨Z175,(R (R Z5782 u106 106) u127 127),Z175,Z175⟩,⟨Z1316,Z7095,Z1316,Z1316⟩,(R u117 Z2747 117),(R Z4406 u29 29)⟩,⟨⟨(R Z515 u15 15),Z6110,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1744,Z7454,Z1744,Z1744⟩,(R u121 Z2938 121),(R (R (R Z5163 u22 22) u62 62) u107 107)⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z6434,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1976,Z7825,Z1976,Z1976⟩,(R (R (R Z3313 u96 96) u112 112) u127 127),(R Z5360 u26 26)⟩,⟨⟨(R u117 Z1056 117),Z6772,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R Z2475 u47 47) u64 64),Z3760,(R (R (R Z5544 u29 29) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5580 u29 29) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1127 u94 94),Z6850,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2613,Z3861⟩,⟨⟨(R Z302 u15 15),(R (R Z5849 u112 112) u127 127),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1435,(R Z7237 u64 64),Z1435,Z1435⟩,(R u53 Z2809 53),(R Z4706 u127 127)⟩,⟨⟨(R u68 Z587 68),Z6214,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1833 4),Z7567,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z3011 57),(R (R Z5208 u29 29) u91 91)⟩,⟨⟨(R Z888 u26 26),Z6594,(R Z888 u26 26),(R Z888 u26 26)⟩,(R u57 Z2091 57),Z3417,(R (R Z5397 u26 26) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5676 u107 107),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1176,Z6920,Z1176,Z1176⟩,Z2671,(R (R Z4134 u22 22) u29 29)⟩,⟨⟨(R u68 Z366 68),Z5962,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1562 32),Z7332,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2890,(R (R (R Z5095 u22 22) u91 91) u112 112)⟩,⟨⟨(R u14 Z657 14),(R Z6290 u64 64),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u53 Z1874 53),Z7641,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3088,(R (R Z5276 u106 106) u127 127)⟩,⟨⟨(R Z964 u91 91),Z6674,(R Z964 u91 91),(R Z964 u91 91)⟩,Z2254,Z3517,(R (R (R Z5424 u29 29) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5743 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1229 u96 96),Z7057,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2716,(R (R Z4274 u26 26) u106 106)⟩,⟨⟨(R u65 Z427 65),Z6038,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1666 1),(R Z7422 u64 64),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2907,(R (R (R Z5147 u22 22) u103 103) u127 127)⟩,⟨⟨(R u79 Z734 79),Z6370,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1959,(R Z7704 u64 64),Z1959,Z1959⟩,(R Z3205 u125 125),(R (R (R Z5330 u26 26) u29 29) u106 106)⟩,⟨⟨(R u68 Z1002 68),Z6741,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R u109 Z2346 109) u125 125),Z3671,(R (R Z5521 u29 29) u103 103)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5797 u107 107) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1329,Z7112,Z1329,Z1329⟩,(R u53 Z2754 53),(R Z4506 u62 62)⟩,⟨⟨(R u4 Z548 4),Z6126,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1763 u106 106),Z7459,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R (R u121 Z2945 121) u125 125),(R (R (R Z5176 u22 22) u62 62) u112 112)⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z6462,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z2032,(R Z7845 u64 64),Z2032,Z2032⟩,Z3319,(R (R (R Z5366 u26 26) u103 103) u112 112)⟩,⟨⟨(R u117 Z1064 117),Z6777,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2480 u64 64),Z3776,(R (R (R Z5550 u29 29) u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5586 u29 29) u62 62) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,Z6863,Z1135,Z1135⟩,Z2639,Z3868⟩,⟨⟨Z334,(R Z5855 u62 62),Z334,Z334⟩,⟨(R (R Z1443 u91 91) u96 96),Z7261,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,(R u53 Z2819 53),(R (R Z4732 u62 62) u127 127)⟩,⟨⟨Z595,Z6234,Z595,Z595⟩,⟨(R u4 Z1838 4),Z7581,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z3027 121),(R (R Z5226 u29 29) u107 107)⟩,⟨⟨Z901,Z6614,Z901,Z901⟩,Z2149,Z3427,(R (R (R Z5402 u26 26) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5699,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1180,(R Z6970 u64 64),Z1180,Z1180⟩,Z2689,(R Z4178 u22 22)⟩,⟨⟨(R u68 Z373 68),Z5978,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z7344,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,Z2894,(R (R (R Z5105 u22 22) u29 29) u106 106)⟩,⟨⟨(R u30 (R u14 Z662 14) 30),Z6306,(R u30 (R u14 Z662 14) 30),(R u30 (R u14 Z662 14) 30)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z7655,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,Z3093,(R (R Z5297 u112 112) u127 127)⟩,⟨⟨(R Z969 u91 91),(R Z6698 u64 64),(R Z969 u91 91),(R Z969 u91 91)⟩,(R (R (R Z2290 u106 106) u107 107) u112 112),Z3585,(R (R Z5444 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1233 u96 96),Z7064,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u53 Z2736 53),(R (R Z4306 u26 26) u62 62)⟩,⟨⟨(R Z464 u26 26),Z6070,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u65 Z1700 65),Z7429,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2911,(R (R Z5153 u22 22) u106 106)⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z6398 u64 64),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1966,(R Z7729 u64 64),Z1966,Z1966⟩,(R (R Z3209 u94 94) u125 125),(R (R Z5336 u26 26) u29 29)⟩,⟨⟨(R u68 Z1010 68),Z6746,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u14 Z2363 14),Z3696,(R (R Z5530 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5805 u62 62) u107 107),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1337 u94 94),Z7139,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u117 Z2781 117),(R (R Z4596 u107 107) u112 112)⟩,⟨⟨(R u4 Z557 4),Z6150,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1789,(R Z7467 u64 64),Z1789,Z1789⟩,(R u57 Z2954 57),(R (R Z5186 u22 22) u127 127)⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R Z6490 u64 64),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,Z2047,Z3351,(R (R (R Z5373 u26 26) u106 106) u107 107)⟩,⟨⟨Z1070,Z6784,Z1070,Z1070⟩,(R u121 (R u117 Z2538 117) 121),Z3800,(R (R Z5555 u29 29) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18819 ok18819)
