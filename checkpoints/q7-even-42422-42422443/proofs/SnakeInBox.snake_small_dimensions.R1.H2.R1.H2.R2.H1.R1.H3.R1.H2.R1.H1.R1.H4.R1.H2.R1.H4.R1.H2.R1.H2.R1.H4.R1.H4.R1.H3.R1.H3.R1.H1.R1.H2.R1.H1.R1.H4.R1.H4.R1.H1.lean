import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s30640 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260753) (lf 90117) (lf 90117)) (node (lf 1035920284480454790) (lf 126452763705446) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858267791) (lf 125352782102586) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958115) (lf 81373255860236) (lf 1958115) (lf 1958115))) (node (node (lf 1384581) (lf 3359103) (lf 1384581) (lf 1384581)) (node (lf 62125695688721) (lf 737338) (lf 62125695688721) (lf 62125695688721)) (node (lf 134154915823812) (lf 9298194964217533874272) (lf 134154915823812) (lf 134154915823812)) (node (lf 958515) (lf 87971265249306) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 1008900883457245228) (lf 1812111379) (lf 1812111379)) (node (lf 1116994424494424216) (lf 94564040163372) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510305357) (lf 1130491477466808342) (lf 6510305357) (lf 6510305357)) (node (lf 1121531563521933528) (lf 108863999754296) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1319063) (lf 138547525812282) (lf 1319063) (lf 1319063)) (node (lf 1646665) (lf 963869282344288308) (lf 1646665) (lf 1646665)) (node (lf 8707908163813707907236) (lf 11140882470) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3162395))) (node (node (node (lf 1597573) (lf 3244381) (lf 1597573) (lf 1597573)) (node (lf 12416524455) (lf 125355869110316) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434573) (lf 9150611993433217990732) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315693613) (lf 122055186694156) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476770955) (lf 12080021511) (lf 11476770955) (lf 11476770955)) (node (lf 98968060313746) (lf 138552156323916) (lf 98968060313746) (lf 98968060313746)) (node (lf 119311441748167) (lf 1022408384273760268) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056371) (lf 8191237162221244547104) (lf 2056371) (lf 2056371))) (node (node (lf 10182836929063844724740) (lf 125353251864622) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138551150149804) (lf 1116987273641410604) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825364418639) (lf 1022408385213284378) (lf 69825364418639) (lf 69825364418639)) (node (lf 139105000128700) (lf 8560181070686570725444) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1318945) (lf 113258623877198) (lf 1318945) (lf 1318945)) (node (lf 14564270277) (lf 1035926878798266420) (lf 14564270277) (lf 14564270277)) (node (lf 8781695141208057757862) (lf 1022420481854636088) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227943))) (node (node (node (lf 1155205) (lf 3228009) (lf 1155205) (lf 1155205)) (node (lf 24741897609229) (lf 16107044910) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595529) (lf 1135020364117262414) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211023) (lf 108861181181966) (lf 7584211023) (lf 7584211023))) (node (node (lf 774698310208405636) (lf 1089626) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103916265447573) (lf 136353804124246) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 1022407284896333838) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 103365099356196) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910037) (lf 1026919680147488820) (lf 1677910037) (lf 1677910037)) (node (lf 13624729795) (lf 1135001672554086444) (lf 13624729795) (lf 13624729795)) (node (lf 6510223393) (lf 1130511269347491872) (lf 6510223393) (lf 6510223393)) (lf 3514795)) (node (node (lf 11208532131) (lf 117656670683222) (lf 11208532131) (lf 11208532131)) (node (lf 5436448843) (lf 113258154016822) (lf 5436448843) (lf 5436448843)) (node (lf 108807751456828358694338600) (lf 12617277500) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473719))) (node (node (node (lf 598023) (lf 3424627) (lf 598023) (lf 598023)) (node (lf 130304007577765) (lf 12080627764) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 9298276023513268551766) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 127553281785876) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435957261) (lf 16644087928) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 126459138850916) (lf 1515577) (lf 1515577)) (node (lf 136903762043033) (lf 1130491477332590612) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986667575) (lf 118758396592166) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877013) (lf 126452897726518) (lf 14563877013) (lf 14563877013)) (node (lf 56630687899719) (lf 138546921832494) (lf 56630687899719) (lf 56630687899719)) (node (lf 811043) (lf 1022431475628900388) (lf 811043) (lf 811043)) (lf 3211535)) (node (node (lf 125906229469349) (lf 1035951068658057312) (lf 125906229469349) (lf 125906229469349)) (node (lf 1062963875027697804) (lf 136347898544182) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9150666052579048063144) (lf 1022439175163199568) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3547567)))) (node (node (node (node (lf 286727) (lf 3408215) (lf 286727) (lf 286727)) (node (lf 2751782949) (lf 136347898544135) (lf 2751782949) (lf 2751782949)) (node (lf 113813078204559) (lf 927853681880711244) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859787) (lf 87970325725196) (lf 1859787) (lf 1859787))) (node (node (lf 1646737) (lf 3473791) (lf 1646737) (lf 1646737)) (node (lf 11879686289) (lf 16107044922) (lf 11879686289) (lf 11879686289)) (node (lf 134154513055892) (lf 1080989263351119972) (lf 134154513055892) (lf 134154513055892)) (node (lf 111830139851395718072385586) (lf 101165404979226) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 1116987274514333740) (lf 10134659219) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 810742494819418156) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 191321466421324) (lf 1022418280549646358) (lf 191321466421324) (lf 191321466421324)) (node (lf 1121531562716496056) (lf 127555697705016) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1826977) (lf 112159112249420) (lf 1826977) (lf 1826977)) (node (lf 7047028807) (lf 1135006070466101300) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 1022418282294476848) (lf 57731273252903) (lf 57731273252903)) (lf 3178785))) (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 138550008840236) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192781) (lf 9150621000632472748108) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177957) (lf 82472901722126) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624270987) (lf 475141) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286629) (lf 123159127523406) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881943) (lf 1022431474018287628) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 7969930276531855818784) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147925139) (lf 138547525812270) (lf 12147925139) (lf 12147925139)) (node (lf 1515697) (lf 963864884297777196) (lf 1515697) (lf 1515697)) (node (lf 15101321423) (lf 1022425977399590938) (lf 15101321423) (lf 15101321423)) (node (lf 1720444884832141422) (lf 8560226107782356140102) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 158336117121040) (lf 1117005965339246599) (lf 158336117121040) (lf 158336117121040)) (node (lf 15638143177) (lf 112155286782006) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243941) (lf 1130517868027969592) (lf 62129454243941) (lf 62129454243941)) (lf 3440941))) (node (node (node (lf 1105927) (lf 3441003) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 12080037940) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085556937) (lf 1135020364251758670) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927727) (lf 127552879132686) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 15033171975) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 15301640282) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792317210438467608) (lf 1022425976594284558) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443547829) (lf 114360215797796) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797333) (lf 1116991672560844852) (lf 2214797333) (lf 2214797333)) (node (lf 11953832472922519257092) (lf 1135020364117164078) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025179297) (lf 1022439171941974048) (lf 123710025179297) (lf 123710025179297)) (lf 3211529)) (node (node (lf 8338730055520019054755) (lf 125353251864666) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 1135024762163740726) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 1022425980218163268) (lf 136905372803303) (lf 136905372803303)) (lf 3227961))) (node (node (node (lf 598033) (lf 3375481) (lf 598033) (lf 598033)) (node (lf 8707709976289488486564) (lf 14362001462) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761491) (lf 1135030259721961562) (lf 1761491) (lf 1761491)) (node (lf 132507057856721) (lf 91269531746326) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9731956877) (lf 16912523388) (lf 9731956877) (lf 9731956877)) (node (lf 66524279119897) (lf 15301853284) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711885001) (lf 1022420479438716948) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 101166881374256) (lf 2039929) (lf 2039929))) (node (node (lf 7969822190145161576596) (lf 138547525812278) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 98531217821732469624815622) (lf 1008905279020384308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 1044959919126413348) (lf 1859747) (lf 1859747)) (lf 3178773)) (node (node (lf 8412526037914533249156) (lf 123154363039840) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535523139599) (lf 1026932871938015290) (lf 44535523139599) (lf 44535523139599)) (node (lf 9150666052578913616040) (lf 16846028880) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260741)))) (node (node (node (node (lf 548875) (lf 3211609) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 98967589650476) (lf 3288670245) (lf 3288670245)) (node (lf 8191291231262545068174) (lf 1080976068271882316) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1663147) (lf 91268860657676) (lf 1663147) (lf 1663147))) (node (node (lf 7379454317793767374980) (lf 136348368306183) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686353) (lf 113263388508236) (lf 16174686353) (lf 16174686353)) (node (lf 48934106587159) (lf 1117019159881777254) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007251) (lf 118757591285786) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 98964972404782) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860077) (lf 810742499382820908) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034767) (lf 1130517865746268182) (lf 53332690034767) (lf 53332690034767)) (node (lf 1040507) (lf 8191291220809935880252) (lf 1040507) (lf 1040507))) (node (node (lf 1269903) (lf 1035940073541779532) (lf 1269903) (lf 1269903)) (node (lf 5973352521) (lf 8486529193584326639668) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777095) (lf 1022435874480783408) (lf 131407277777095) (lf 131407277777095)) (lf 3326241))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 475182) (lf 1400875) (lf 1400875)) (node (lf 101553901283135817486237712) (lf 8265105228598277226574) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980484325) (lf 8191093037137563779086) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 13690830853) (lf 1155085) (lf 1155085)) (node (lf 33538661720085) (lf 136353267253326) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 1044959917515800588) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 118757993938976) (lf 8121131061) (lf 8121131061))) (node (node (lf 47832447000599) (lf 98964972453940) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685090977) (lf 9298167914032467279916) (lf 12685090977) (lf 12685090977)) (node (lf 6510338137) (lf 15234973722) (lf 6510338137) (lf 6510338137)) (node (lf 3162371) (lf 118761215164496) (lf 3162371) (lf 3162371))) (node (node (lf 15100813465) (lf 113258758389838) (lf 15100813465) (lf 15100813465)) (node (lf 6107537483) (lf 927853678659469366) (lf 6107537483) (lf 6107537483)) (node (lf 66527500754985) (lf 12348842040) (lf 66527500754985) (lf 66527500754985)) (lf 3522863))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 59927477723149) (lf 117659824472116) (lf 59927477723149) (lf 59927477723149)) (node (lf 132506252353737) (lf 1117010363385856086) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 8560027921910960783380) (lf 16175194343) (lf 16175194343))) (node (node (lf 927820697673220230) (lf 15301640199) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857884217955877012) (lf 16912449626) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691900407449987383320) (lf 1044959917650018318) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8121147495) (lf 8560081975002093977638) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959257) (lf 98964973010996) (lf 5972959257) (lf 5972959257)) (node (lf 13758931139) (lf 138546787336238) (lf 13758931139) (lf 13758931139)) (node (lf 1013431976446263456) (lf 15235022880) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326217)) (node (node (lf 88255274378863047984037892) (lf 131950321729626) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724082829) (lf 123153758814262) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803301) (lf 16845930564) (lf 136905372803301) (lf 136905372803301)) (lf 3391803))) (node (node (node (lf 79791760605869320014184452) (lf 3187075) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488437388) (lf 15435874358) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 125352782102618) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587536) (lf 103364159832086) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10805715085) (lf 1106046) (lf 10805715085) (lf 10805715085)) (node (lf 11511308765289616048152) (lf 15436071014) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9150593986187843141784) (lf 1022435872601735188) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543863466033208) (lf 108863462883376) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1270046982567772170) (lf 9060728886) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 118211393151171) (lf 1008905279020417076) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280644) (lf 1022418281623388198) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293461)) (node (node (lf 56628540153895) (lf 1117018060839911524) (lf 56628540153895) (lf 56628540153895)) (node (lf 43435743043599) (lf 113255738097722) (lf 43435743043599) (lf 43435743043599)) (node (lf 909355) (lf 16846094424) (lf 909355) (lf 909355)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 113261241024556) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092016033906830) (lf 9298167931624653324364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389533805) (lf 103363488743436) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812062219) (lf 1089582) (lf 1812062219) (lf 1812062219)) (node (lf 3959857203) (lf 125358016593996) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1022399588180606988) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 96767761055776) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 112159112134702) (lf 14161240211) (lf 14161240211)) (node (lf 12685058221) (lf 94566456148012) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701903) (lf 15234940950) (lf 69825498701903) (lf 69825498701903)) (node (lf 2072701) (lf 8560289152679581302844) (lf 2072701) (lf 2072701))) (node (node (lf 14966513807) (lf 1135019265209892940) (lf 14966513807) (lf 14966513807)) (node (lf 14027399367) (lf 1026919679543509044) (lf 14027399367) (lf 14027399367)) (node (lf 131407143297191) (lf 11811971120) (lf 131407143297191) (lf 131407143297191)) (lf 3260709))) (node (node (node (lf 106501) (lf 3408231) (lf 106501) (lf 106501)) (node (lf 11611234467) (lf 737326) (lf 11611234467) (lf 11611234467)) (node (lf 123709085573325) (lf 9298122896727891165262) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980484269) (lf 101164599672846) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887797121270329483268) (lf 13825064965) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103916265447603) (lf 123159664394326) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571222) (lf 1022399588314824718) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980582645) (lf 91270471270436) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 98964972716084) (lf 14429659287) (lf 14429659287)) (node (lf 1597507) (lf 9298194935630231552044) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 1022413883174158368) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293443) (lf 127558247841886) (lf 3293443) (lf 3293443))) (node (node (lf 15100813465) (lf 1026938371710943318) (lf 15100813465) (lf 15100813465)) (node (lf 13758980235) (lf 1135019264605519926) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738601) (lf 1130517868296405052) (lf 66527500738601) (lf 66527500738601)) (lf 3424565))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 126455917625396) (lf 97318390292621) (lf 97318390292621)) (node (lf 8855378520966094717072) (lf 8855446079352376918102) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 101165002326036) (lf 1974385) (lf 1974385))) (node (node (lf 3288473615) (lf 16107217008) (lf 3288473615) (lf 3288473615)) (node (lf 65424633159703) (lf 131956428636256) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 1022399588717477908) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800663) (lf 8191201136722760400934) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 9060433974) (lf 12416393367) (lf 12416393367)) (node (lf 15369609413) (lf 1135033558256893998) (lf 15369609413) (lf 15369609413)) (node (lf 123709555343520) (lf 1022418281489170468) (lf 123709555343520) (lf 123709555343520)) (lf 3260685)) (node (node (lf 125905692565667) (lf 138547525812314) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323533) (lf 1135033558256894006) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899561) (lf 1044959921408114758) (lf 136904835899561) (lf 136904835899561)) (lf 3522875))) (node (node (node (lf 1384583) (lf 3416479) (lf 1384583) (lf 1384583)) (node (lf 11142328842320922066958) (lf 1032246) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16443449541) (lf 8855464099248444571744) (lf 16443449541) (lf 16443449541)) (node (lf 1085498367650955440) (lf 118757322850326) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14027071633) (lf 94566925910060) (lf 14027071633) (lf 14027071633)) (node (lf 136901614280873) (lf 138555109113976) (lf 136901614280873) (lf 136901614280873)) (node (lf 6107521051) (lf 15234924564) (lf 6107521051) (lf 6107521051)) (node (lf 136905641238745) (lf 127555160834096) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805797007) (lf 125353386082362) (lf 10805797007) (lf 10805797007)) (node (lf 8486430125394151096454) (lf 8855355988668131672116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644005) (lf 1130517866820010022) (lf 134705812644005) (lf 134705812644005)) (lf 3227927)) (node (node (lf 88859811120682653817520134) (lf 125353252077668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 122609573945547) (lf 1135024762163740730) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941731) (lf 16846143582) (lf 1941731) (lf 1941731)) (lf 3457359))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 155653) (lf 155653)) (node (lf 126455112851590) (lf 126452897923174) (lf 126455112851590) (lf 126455112851590)) (node (lf 122609573945487) (lf 138546921832506) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056431) (lf 82472767504396) (lf 2056431) (lf 2056431))) (node (node (lf 1646725) (lf 3383707) (lf 1646725) (lf 1646725)) (node (lf 11216124826914660876304) (lf 15033172026) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 118761350267028) (lf 1080987064327864416) (lf 118761350267028) (lf 118761350267028)) (node (lf 974947) (lf 90170288537626) (lf 974947) (lf 974947))) (node (node (lf 3422724115) (lf 1026915281966759980) (lf 3422724115) (lf 3422724115)) (node (lf 33539064422427) (lf 1080958476085477420) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389402715) (lf 1022407285433204758) (lf 8389402715) (lf 8389402715)) (node (lf 1121531563521933496) (lf 114361557975096) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966595735) (lf 8926511162) (lf 14966595735) (lf 14966595735)) (node (lf 4899528773) (lf 8265105214304626065460) (lf 4899528773) (lf 4899528773)) (node (lf 9003056068993060733092) (lf 15235072038) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195163))) (node (node (node (lf 1138823) (lf 3342685) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 126455380754476) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412361) (lf 9298185946023162839116) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389501005) (lf 127552744914956) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 12080701492) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 13691240524) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 1022413881831981068) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 107762877497376) (lf 1859795) (lf 1859795))) (node (node (lf 1243022085866012676) (lf 126452763508782) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1548473) (lf 1135001672419328044) (lf 1548473) (lf 1548473)) (node (lf 12913153249393756520526) (lf 1022413882771505178) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 139105000063164) (lf 8560226106682844512324) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 158331889188880) (lf 1008919575289135182) (lf 158331889188880) (lf 158331889188880)) (node (lf 15638012101) (lf 9150666023434607001652) (lf 15638012101) (lf 15638012101)) (node (lf 9076843046387410583718) (lf 1022424879901212728) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260711))) (node (node (node (lf 1220741) (lf 3260777) (lf 1220741) (lf 1220741)) (node (lf 33538124898317) (lf 16643981358) (lf 33538124898317) (lf 33538124898317)) (node (lf 132506252353743) (lf 113258154115150) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584210991) (lf 114358739402766) (lf 7584210991) (lf 7584210991))) (node (node (lf 918813498284261508) (lf 737287) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973625493) (lf 138552827412566) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 1022408384407977998) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072821) (lf 8191237164420267802660) (lf 2072821) (lf 2072821))) (node (node (lf 2214797335) (lf 1035926879268028468) (lf 2214797335) (lf 2214797335)) (node (lf 14161600707) (lf 1026919677798285358) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 1022425977802244128) (lf 53332287299617) (lf 53332287299617)) (lf 3547567)) (node (node (lf 11476967587) (lf 117656804900950) (lf 11476967587) (lf 11476967587)) (node (lf 5167996997) (lf 117653784674358) (lf 5167996997) (lf 5167996997)) (node (lf 108807751488355205353373736) (lf 15235252284) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522871))) (node (node (node (lf 139269) (lf 3473779) (lf 139269) (lf 139269)) (node (lf 103915728511117) (lf 475190) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107619411) (lf 1135024762298269782) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074449) (lf 84672461881366) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288604689) (lf 16643981319) (lf 3288604689) (lf 3288604689)) (node (lf 66524279136309) (lf 131956697071716) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272265) (lf 1022407285298987028) (lf 15101272265) (lf 15101272265)) (node (lf 16712130791) (lf 122056931524646) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458905) (lf 131950321729590) (lf 12416458905) (lf 12416458905)) (node (lf 56630687948871) (lf 98959939256372) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876195) (lf 1130517866685792292) (lf 1876195) (lf 1876195)) (lf 3244303)) (node (node (lf 125906229502117) (lf 1080987064931844192) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062962225558880396) (lf 138546921832502) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8855486620552901755048) (lf 1044959922079203408) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178821)))) (node (node (node (node (lf 548871) (lf 3424599) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 138547391611004) (lf 3288670247) (lf 3288670247)) (node (lf 122609439662223) (lf 8486466156383682871372) (lf 122609439662223) (lf 122609439662223)) (node (lf 1859755) (lf 8191093036038052151308) (lf 1859755) (lf 1859755))) (node (node (lf 1384601) (lf 3506559) (lf 1384601) (lf 1384601)) (node (lf 16174686381) (lf 16643981370) (lf 16174686381) (lf 16174686381)) (node (lf 134154915709076) (lf 1117018060370149476) (lf 134154915709076) (lf 134154915709076)) (node (lf 2023669) (lf 8191201130125690634266) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 1135001673023848492) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 7527082324569524437036) (lf 1548349) (lf 1548349)) (node (lf 191323345518668) (lf 1022420479572934678) (lf 191323345518668) (lf 191323345518668)) (node (lf 1121530463204868280) (lf 107764756545596) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10403111055) (lf 1026932874152804428) (lf 10403111055) (lf 10403111055)) (node (lf 5436416069) (lf 98964502954036) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798918) (lf 1022420481317765168) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211553))) (node (node (node (lf 1335435) (lf 3490145) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 11543756844) (lf 12416589993) (lf 12416589993)) (node (lf 62127843418129) (lf 1035940072937799756) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980517101) (lf 8191075022739054264334) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476885643) (lf 1089594) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286613) (lf 125358150811726) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 1022435872064864268) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 8191291205416773091360) (lf 2007157) (lf 2007157))) (node (node (lf 12147957909) (lf 8926511150) (lf 12147957909) (lf 12147957909)) (node (lf 1515681) (lf 963864886713696300) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 1022431474957811738) (lf 14967038159) (lf 14967038159)) (node (lf 1720444884832141406) (lf 114362497499206) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1297089471455625232) (lf 1135020364721520718) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1663051) (lf 123151745237046) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 1022435875017654328) (lf 66527500755045) (lf 66527500755045)) (lf 3457325))) (node (node (node (lf 122887) (lf 3457387) (lf 122887) (lf 122887)) (node (lf 59926672416781) (lf 12080070708) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353741) (lf 1008923970718351446) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735119) (lf 82473304375316) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961448974183116652550) (lf 15033491552) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759972) (lf 15435874394) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449987498008) (lf 1022431474152505358) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2007221) (lf 122056797306916) (lf 2007221) (lf 2007221))) (node (node (lf 3825410069) (lf 1116991671687872519) (lf 3825410069) (lf 3825410069)) (node (lf 97926681079912863791333380) (lf 1008923970718318638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025113761) (lf 1130525562998865952) (lf 123710025113761) (lf 123710025113761)) (lf 3227913)) (node (node (lf 1351717) (lf 125353386082394) (lf 1351717) (lf 1351717)) (node (lf 5436448781) (lf 117656200593462) (lf 5436448781) (lf 5436448781)) (node (lf 132506789404841) (lf 1022431477776384068) (lf 132506789404841) (lf 132506789404841)) (lf 3277113))) (node (node (node (lf 335897) (lf 3408249) (lf 335897) (lf 335897)) (node (lf 8707655931444491223180) (lf 737334) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 123153758814298) (lf 1728707) (lf 1728707)) (node (lf 132507057856689) (lf 96767089967126) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805715087) (lf 16912449543) (lf 10805715087) (lf 10805715087)) (node (lf 11511025036863824265240) (lf 131956831289446) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16711884953) (lf 1022425976996937748) (lf 16711884953) (lf 16711884953)) (node (lf 66527500640313) (lf 8191201142220318539824) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1269787) (lf 8456159237) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848774) (lf 1135006070465806388) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876069) (lf 15235055652) (lf 1876069) (lf 1876069)) (lf 3195157)) (node (node (lf 8412526040113556504708) (lf 1035953267547095140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 52232238784583) (lf 1080976068271767610) (lf 52232238784583) (lf 52232238784583)) (node (lf 909421) (lf 1022439175700070488) (lf 909421) (lf 909421)) (lf 3293509)))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 11543167020) (lf 3825541157) (lf 3825541157)) (node (lf 8781587041621250719886) (lf 8412724216084984234060) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9224444023323630321834) (lf 96766418878476) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1138699) (lf 138547391594503) (lf 1138699) (lf 1138699)) (node (lf 1080961228892078224) (lf 117661435084876) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775721031) (lf 1135033558391292006) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007219) (lf 127553684439066) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 8925921326) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810925) (lf 94561892745260) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701915) (lf 1022435872735952918) (lf 69825498701915) (lf 69825498701915)) (node (lf 1007707) (lf 114361826410556) (lf 1007707) (lf 1007707))) (node (node (lf 14966546575) (lf 1080976069681348684) (lf 14966546575) (lf 14966546575)) (node (lf 7047094345) (lf 8855464075059188760628) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777063) (lf 1022439173015715888) (lf 131407277777063) (lf 131407277777063)) (lf 3178789))) (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 3154485291) (lf 13690830894) (lf 3154485291) (lf 3154485291)) (node (lf 101553901350691461298454544) (lf 8412679181188222074958) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906676941) (lf 90169483231246) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887652990688889487364) (lf 13691297868) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568025198314593337380) (lf 138552290541646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 15234859020) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566565) (lf 122056528871456) (lf 8389566565) (lf 8389566565))) (node (node (lf 10256632912558071889926) (lf 918833288956182580) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685025441) (lf 1008900882987483180) (lf 12685025441) (lf 12685025441)) (node (lf 6510338129) (lf 16845586458) (lf 6510338129) (lf 6510338129)) (node (lf 3195139) (lf 122059750096976) (lf 3195139) (lf 3195139))) (node (node (lf 1319057) (lf 117656670388310) (lf 1319057) (lf 1319057)) (node (lf 6107553867) (lf 112156226453558) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642341) (lf 15235219512) (lf 66528037642341) (lf 66528037642341)) (lf 3211569))) (node (node (node (lf 1171591) (lf 3375473) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 12080332852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353681) (lf 1135024762163773526) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194319) (lf 90169885884436) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 15301927012) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 1032282) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272279) (lf 9530269710) (lf 15101272279) (lf 15101272279)) (node (lf 8121147479) (lf 96768163708966) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155865) (lf 113258757996598) (lf 5973155865) (lf 5973155865)) (node (lf 15369543875) (lf 1035951066443415598) (lf 15369543875) (lf 15369543875)) (node (lf 123709958062240) (lf 16845635616) (lf 123709958062240) (lf 123709958062240)) (lf 3178765)) (node (node (lf 88255274414891845003001860) (lf 136348368306266) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713566560397) (lf 1035953265466703926) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 1022431477910601798) (lf 132506789388489) (lf 132506789388489)) (lf 3440955))) (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 16107044918) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352197) (lf 136347898544218) (lf 14564352197) (lf 14564352197)) (node (lf 1085498367919587504) (lf 107762206408726) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456909) (lf 94566925844524) (lf 11879456909) (lf 11879456909)) (node (lf 12416622761) (lf 136355548954736) (lf 12416622761) (lf 12416622761)) (node (lf 6376087627) (lf 1022439171136667668) (lf 6376087627) (lf 6376087627)) (node (lf 136905775456473) (lf 114361021104176) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1270064574753816586) (lf 112159112134714) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 127007486173379) (lf 1026919677798334516) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280612) (lf 1022424878693253158) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326229)) (node (node (lf 30239724199971) (lf 1117018059967332359) (lf 30239724199971) (lf 30239724199971)) (node (lf 52232104501263) (lf 1135020364117164090) (lf 52232104501263) (lf 52232104501263)) (node (lf 811051) (lf 1044959923018727518) (lf 811051) (lf 811051)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 117659287601196) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 1008918475173527628) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 108861046964236) (lf 7584194637) (lf 7584194637))) (node (node (lf 5033385995) (lf 1105966) (lf 5033385995) (lf 5033385995)) (node (lf 3959873587) (lf 126457528238156) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1022401787203895308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023603) (lf 101165807632416) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 113258623778862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 918828887084318764) (lf 16980091061) (lf 16980091061)) (node (lf 52232909938767) (lf 16845553686) (lf 52232909938767) (lf 52232909938767)) (node (lf 14020088513050675347516) (lf 122058407919676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1826967) (lf 112159112544332) (lf 1826967) (lf 1826967)) (node (lf 14564270279) (lf 8855473082258443518004) (lf 14564270279) (lf 14564270279)) (node (lf 135805189808295) (lf 15235153968) (lf 135805189808295) (lf 135805189808295)) (lf 3309861))) (node (node (node (lf 172037) (lf 3424615) (lf 172037) (lf 172037)) (node (lf 11611234443) (lf 15033172014) (lf 11611234443) (lf 11611234443)) (node (lf 132505178595533) (lf 963883578411368526) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906480301) (lf 8191201123528620867598) (lf 15906480301) (lf 15906480301))) (node (node (lf 112709673787531) (lf 13825531982) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740197) (lf 125358687682646) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1022401787338113038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114405) (lf 96768029491236) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 1008905281503756340) (lf 14429642899) (lf 14429642899)) (node (lf 4765294659) (lf 1035922480751755308) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 1022418281220735008) (lf 53332689952801) (lf 53332689952801)) (lf 3326211)) (node (node (lf 15100813457) (lf 1117010364258517078) (lf 15100813457) (lf 15100813457)) (node (lf 13893198019) (lf 112158642372662) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642313) (lf 1022435875286089788) (lf 66528037642313) (lf 66528037642313)) (lf 3473717))) (node (node (node (lf 139271) (lf 3482023) (lf 139271) (lf 139271)) (node (lf 103915460059277) (lf 131953475846196) (lf 103915460059277) (lf 103915460059277)) (node (lf 8855446076609906966672) (lf 9298167937122211463254) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129454063665) (lf 8191201126827155750932) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957263) (lf 16107044871) (lf 5435957263) (lf 5435957263)) (node (lf 11437512781245968695334) (lf 136354475212896) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 136904298930391) (lf 1022401787740766228) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800631) (lf 103365233573926) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877015) (lf 123154362794038) (lf 14563877015) (lf 14563877015)) (node (lf 8412634141899923931268) (lf 126452293746734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827491) (lf 1022420480512458788) (lf 827491) (lf 827491)) (lf 3293453)) (node (node (lf 125906229436579) (lf 1026943869269082208) (lf 125906229436579) (lf 125906229436579)) (node (lf 1062963875027697860) (lf 126452293746742) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905372803273) (lf 15235334214) (lf 136905372803273) (lf 136905372803273)) (lf 3244349))) (node (node (node (lf 1646727) (lf 3441021) (lf 1646727) (lf 1646727)) (node (lf 1450033) (lf 13690830906) (lf 1450033) (lf 1450033)) (node (lf 14564237461) (lf 9298185957018279116896) (lf 14564237461) (lf 14564237461)) (node (lf 1085497268139327664) (lf 122055857782806) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14027202705) (lf 94566925942828) (lf 14027202705) (lf 14027202705)) (node (lf 136901614280857) (lf 16644030584) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232909905947) (lf 16845537300) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905641238713) (lf 8191201146618365050936) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319067) (lf 126452763508794) (lf 1319067) (lf 1319067)) (node (lf 8486466154191170060422) (lf 918833288486420532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 1022435873809694758) (lf 128108474179749) (lf 128108474179749)) (lf 3277079)) (node (node (lf 127004935774371) (lf 125353386295396) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912858300559) (lf 123151745499194) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056429) (lf 15571116136) (lf 2056429) (lf 2056429)) (lf 3490127))))) (node (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 126455045701766) (lf 1135039056419192944) (lf 126455045701766) (lf 126455045701766)) (node (lf 131405666967695) (lf 8265069198701746569292) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958091) (lf 6493947545257412608012) (lf 1958091) (lf 1958091))) (node (node (lf 1253521) (lf 3408255) (lf 1253521) (lf 1253521)) (node (lf 11879686313) (lf 15301640250) (lf 11879686313) (lf 11879686313)) (node (lf 134154915823764) (lf 1135030259856408672) (lf 134154915823764) (lf 134154915823764)) (node (lf 974899) (lf 91269800181786) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 1035922481221517356) (lf 1812127763) (lf 1812127763)) (node (lf 11585104750433446281258) (lf 94566456082476) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8389353549) (lf 1022408384944848918) (lf 8389353549) (lf 8389353549)) (node (lf 1121531563521802424) (lf 118759604551736) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1319055) (lf 927853682350473292) (lf 1319055) (lf 1319055)) (node (lf 5436416071) (lf 963869284760207412) (lf 5436416071) (lf 5436416071)) (node (lf 9003074083391570215076) (lf 11141079078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244315))) (node (node (node (lf 1204359) (lf 3244383) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 131952938975276) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192783) (lf 1026932873683042380) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389500973) (lf 81373390077966) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403045515) (lf 1089590) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286643) (lf 117661569302606) (lf 33538930286643) (lf 33538930286643)) (node (lf 122610110881991) (lf 1022418279878557708) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 8191246169420499304480) (lf 1859763) (lf 1859763))) (node (node (lf 1243022086067363844) (lf 131950321729582) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1548465) (lf 94566456180780) (lf 1548465) (lf 1548465)) (node (lf 123710025162959) (lf 1022418280818081818) (lf 123710025162959) (lf 123710025162959)) (node (lf 1139548161054703804) (lf 122058944790596) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1297089471455625232) (lf 1026933973664432206) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564335817) (lf 1080962875072053300) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 1022425979412856888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309863))) (node (node (node (lf 1351813) (lf 3359083) (lf 1351813) (lf 1351813)) (node (lf 33538393350181) (lf 16912449582) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085573265) (lf 1008919574685155406) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735143) (lf 118756785979406) (lf 8523735143) (lf 8523735143))) (node (node (lf 7527046280383705464964) (lf 1106010) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025317) (lf 14362329174) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769431) (lf 1022413881966198798) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549813) (lf 107763145932836) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410071) (lf 1035926879402246196) (lf 3825410071) (lf 3825410071)) (node (lf 8338874188302428700867) (lf 98964502642734) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738332016672) (lf 1022431475360464928) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3383707)) (node (node (lf 11476983971) (lf 123154228576346) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 1035945568885194806) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404901) (lf 12617474108) (lf 132506789404901) (lf 132506789404901)) (lf 3178809))) (node (node (node (lf 204817) (lf 3539315) (lf 204817) (lf 204817)) (node (lf 130304007577741) (lf 13690830902) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151171) (lf 1026943867054456922) (lf 5839151171) (lf 5839151171)) (node (lf 132507192074417) (lf 87970996813846) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5436088337) (lf 16644104312) (lf 5436088337) (lf 5436088337)) (node (lf 66524279136297) (lf 136354743648356) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711950553) (lf 1022408384810631188) (lf 16711950553) (lf 16711950553)) (node (lf 16712130775) (lf 127554489745446) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563942553) (lf 136348368306230) (lf 14563942553) (lf 14563942553)) (node (lf 98530627489893313900199942) (lf 918833285130797108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 1022435873675477028) (lf 1892579) (lf 1892579)) (lf 3260687)) (node (node (lf 6641602578041397330052) (lf 1135030260326170720) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1062963875027648652) (lf 927853678659469370) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9150634525732254580904) (lf 13959454800) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3473751) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 138547525828732) (lf 3825541159) (lf 3825541159)) (node (lf 131405532684431) (lf 1008918473160212556) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056395) (lf 90169349013516) (lf 2056395) (lf 2056395))) (node (node (lf 1646745) (lf 3539327) (lf 1646745) (lf 1646745)) (node (lf 132503030833297) (lf 16912449594) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 1135032458879664228) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 103364428267546) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 1135001673158066220) (lf 12013707411) (lf 12013707411)) (node (lf 33539064504365) (lf 7896017206044386557996) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 1022425977131155478) (lf 1826911) (lf 1826911)) (node (lf 2056315) (lf 8191246184813662093372) (lf 2056315) (lf 2056315))) (node (node (lf 1269911) (lf 1026932874287022156) (lf 1269911) (lf 1269911)) (node (lf 5973286981) (lf 8486511179185817124916) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798886) (lf 1022425978875985968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244321))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 12080021550) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192777) (lf 1080976069211586636) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177933) (lf 87970459942926) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624369291) (lf 475143) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 126457662455886) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 1022439170599796748) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599349) (lf 114359947362336) (lf 8389599349) (lf 8389599349))) (node (node (lf 810731505810817156) (lf 9060728878) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1450145) (lf 1135001672419590188) (lf 1450145) (lf 1450145)) (node (lf 123160269340878) (lf 1022435873004388378) (lf 123160269340878) (lf 123160269340878)) (node (lf 1720444884832075870) (lf 122059079008326) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1297089471455625232) (lf 1135020364855738446) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5302231115) (lf 138546787074102) (lf 5302231115) (lf 5302231115)) (node (lf 57731273498665) (lf 1022439173552586808) (lf 57731273498665) (lf 57731273498665)) (lf 3408175))) (node (node (node (lf 188423) (lf 3506539) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 112162266251316) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085556881) (lf 1026938369496268886) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735087) (lf 84672327663636) (lf 8523735087) (lf 8523735087))) (node (node (lf 9961593089371192508422) (lf 15301640197) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002857885867424759956) (lf 16107044954) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900403601495359512) (lf 1022435872199081998) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023543) (lf 127554355527716) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 1135006071070359604) (lf 5972893717) (lf 5972893717)) (node (lf 11953940559313576148996) (lf 1135024762163740718) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709622460577) (lf 1044959918857977888) (lf 123709622460577) (lf 123709622460577)) (lf 3260681)) (node (node (lf 55528894341157) (lf 126452763508826) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167947789) (lf 138546787336246) (lf 5167947789) (lf 5167947789)) (node (lf 136904835915977) (lf 1044959921273897028) (lf 136904835915977) (lf 136904835915977)) (lf 3309881))) (node (node (node (lf 598041) (lf 3424633) (lf 598041) (lf 598041)) (node (lf 8707709976289488486540) (lf 15033172022) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728659) (lf 1035953265466703962) (lf 1728659) (lf 1728659)) (node (lf 132507057660081) (lf 101165136543766) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456911) (lf 16912539772) (lf 11879456911) (lf 11879456911)) (node (lf 94300641405253634983526424) (lf 136354877866086) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136904298930377) (lf 1022431474555158548) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466164312) (lf 103365904662576) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738707987) (lf 8926511158) (lf 50031738707987) (lf 50031738707987)) (node (lf 118211393167559) (lf 98964502659124) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731139018789) (lf 16845668388) (lf 57731139018789) (lf 57731139018789)) (lf 3227925)) (node (node (lf 8412526040113757855876) (lf 1035953267681312868) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535523106831) (lf 1135019264605519930) (lf 44535523106831) (lf 44535523106831)) (node (lf 892971) (lf 1044959922616074328) (lf 892971) (lf 892971)) (lf 3342661)))) (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 7046766629) (lf 11543199788) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092566125297806) (lf 8486511192379956658252) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 101164465455116) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 11543814188) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 13690945612) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1022395190134030348) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056439) (lf 90170691190816) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 9060139054) (lf 14161207443) (lf 14161207443)) (node (lf 1423171021246464044) (lf 94564040228908) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332690001999) (lf 1022439171270885398) (lf 53332690001999) (lf 53332690001999)) (node (lf 1007675) (lf 8191327249606954909756) (lf 1007675) (lf 1007675))) (node (node (lf 1826971) (lf 1117004866700378188) (lf 1826971) (lf 1826971)) (node (lf 7047159881) (lf 9150611980239078457396) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288167) (lf 1130525564072607792) (lf 135805324288167) (lf 135805324288167)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 13825065006) (lf 3959791659) (lf 3959791659)) (node (lf 101553901350691461164236816) (lf 8486466157483194499150) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15906676909) (lf 91268994875406) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887797105876965343236) (lf 13690830855) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93091568025198314593337364) (lf 13825458254) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 16845471756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 127554087092256) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777027746147745798) (lf 927840488210939956) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416589985) (lf 9298185928430976794668) (lf 12416589985) (lf 12416589985)) (node (lf 6510338081) (lf 1022408385615937568) (lf 6510338081) (lf 6510338081)) (node (lf 3227907) (lf 127557308317776) (lf 3227907) (lf 3227907))) (node (node (lf 15100813457) (lf 1008923973201428566) (lf 15100813457) (lf 15100813457)) (node (lf 13893214411) (lf 1008918473160097846) (lf 13893214411) (lf 13893214411)) (node (lf 62129454227529) (lf 16845832248) (lf 62129454227529) (lf 62129454227529)) (lf 3309873))) (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 123157382692916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8855446076609906966728) (lf 117656200626262) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040911055) (lf 91269397528596) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973581) (lf 15435874311) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796951) (lf 125359358771296) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384969) (lf 15234875406) (lf 14564384969) (lf 14564384969)) (node (lf 8121147447) (lf 8560118003799113007142) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893333) (lf 117656670355510) (lf 10268893333) (lf 10268893333)) (node (lf 13758963909) (lf 1135030259721961518) (lf 13758963909) (lf 13758963909)) (node (lf 123709957996704) (lf 1022408385884373028) (lf 123709957996704) (lf 123709957996704)) (lf 3195149)) (node (node (lf 88255274414894044227608580) (lf 136347495645191) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 130306155323589) (lf 125352782102582) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388457) (lf 1022435875957178438) (lf 132506789388457) (lf 132506789388457)) (lf 3473723))) (node (node (node (lf 1187975) (lf 3375485) (lf 1187975) (lf 1187975)) (node (lf 11142328842871013457958) (lf 16643981366) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14564352149) (lf 138546921832538) (lf 14564352149) (lf 14564352149)) (node (lf 8892402629997261095088) (lf 108861718052886) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14026940557) (lf 810742499852582956) (lf 14026940557) (lf 14026940557)) (node (lf 12416622745) (lf 138554572243056) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 1130525562193559572) (lf 6376087579) (lf 6376087579)) (node (lf 136905775456441) (lf 118759067680816) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403070090) (lf 123154362794042) (lf 10403070090) (lf 10403070090)) (node (lf 127008023109831) (lf 1135006070465839156) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076771388835266596) (lf 1022425978204897318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162391)) (node (node (lf 56628540203047) (lf 1135032459349426276) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465414) (lf 117653784674362) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 109412288176133264657432618) (lf 14898978910) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 11543461932) (lf 11342766245) (lf 11342766245)) (node (lf 44535523156041) (lf 8486529206778466173004) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194605) (lf 114358605185036) (lf 7584194605) (lf 7584194605))) (node (node (lf 9597722763) (lf 12080021509) (lf 9597722763) (lf 9597722763)) (node (lf 12148170915) (lf 131955086458956) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215052822) (lf 1022405085738827788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056419) (lf 8191201133424225517600) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 117656804573230) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 94564040261676) (lf 16980091053) (lf 16980091053)) (node (lf 69825364451415) (lf 1022405086678351898) (lf 69825364451415) (lf 69825364451415)) (node (lf 139105000128748) (lf 127555966140476) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1826959) (lf 963883578881130574) (lf 1826959) (lf 1826959)) (node (lf 15638012103) (lf 9150620987438333214772) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 11812167728) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326245))) (node (node (node (lf 303109) (lf 3457383) (lf 303109) (lf 303109)) (node (lf 94569476931722) (lf 15301640238) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912858316945) (lf 1008919572671840334) (lf 114912858316945) (lf 114912858316945)) (node (lf 7584211047) (lf 103363622961166) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552835723) (lf 14362402902) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740181) (lf 126458199326806) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 1022405085873045518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2040053) (lf 101166076067876) (lf 2040053) (lf 2040053))) (node (node (lf 963853893275631750) (lf 1026919680013271092) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5570650179) (lf 1080958477025542188) (lf 5570650179) (lf 5570650179)) (node (lf 6510288977) (lf 1130504672277626912) (lf 6510288977) (lf 6510288977)) (lf 3416479)) (node (node (lf 1335331) (lf 1135024762768031830) (lf 1335331) (lf 1335331)) (node (lf 13893197963) (lf 113255738097718) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642281) (lf 999902478013808700) (lf 66528037642281) (lf 66528037642281)) (lf 3408183))) (node (node (node (lf 204807) (lf 3359091) (lf 204807) (lf 204807)) (node (lf 103915728511141) (lf 136351522422836) (lf 103915728511141) (lf 103915728511141)) (node (lf 8855446076609906933904) (lf 1008923972731666518) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510992464) (lf 103364025614356) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214731789) (lf 16107233392) (lf 2214731789) (lf 2214731789)) (node (lf 11437512781245968695318) (lf 138553498501216) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123709622509721) (lf 720657310883774484) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798679) (lf 107763280150566) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 125353251864630) (lf 10805780629) (lf 10805780629)) (node (lf 1630279) (lf 1135039055815114798) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 1130506871569350692) (lf 843875) (lf 843875)) (lf 3326221)) (node (node (lf 99517413531813) (lf 1026943869403299936) (lf 99517413531813) (lf 99517413531813)) (node (lf 936861435992506508) (lf 131949851967542) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905372803241) (lf 16845946950) (lf 136905372803241) (lf 136905372803241)) (lf 3309885))) (node (node (node (lf 1187973) (lf 3473789) (lf 1187973) (lf 1187973)) (node (lf 62125695688749) (lf 13825065018) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443449493) (lf 1026943868799320160) (lf 16443449493) (lf 16443449493)) (node (lf 974965) (lf 127553416003606) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 918828890909671468) (lf 1204243) (lf 1204243)) (node (lf 16711622825) (lf 16912466044) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 1022401787874983958) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641107641) (lf 103366441533496) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14966595739) (lf 131950321729594) (lf 14966595739) (lf 14966595739)) (node (lf 8486466157489772093574) (lf 8486430114392524308532) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074085041039229124) (lf 1022439172344627238) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293463)) (node (node (lf 92370185240710) (lf 1135033558861054054) (lf 92370185240710) (lf 92370185240710)) (node (lf 122609573945543) (lf 138546787336250) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941707) (lf 6936615359831718608908) (lf 1941707) (lf 1941707)) (lf 3178833))))) (node (node (node (node (node (lf 155655) (lf 3227987) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 1135043454465704056) (lf 1384489) (lf 1384489)) (node (lf 122609439695047) (lf 8855365009061525962828) (lf 122609439695047) (lf 122609439695047)) (node (lf 1958059) (lf 84671790792716) (lf 1958059) (lf 1958059))) (node (node (lf 1384593) (lf 3441023) (lf 1384593) (lf 1384593)) (node (lf 132503030833321) (lf 15435874362) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098997070428668052) (lf 1035953267077333092) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 811059) (lf 96767358402586) (lf 811059) (lf 811059))) (node (node (lf 5570256915) (lf 1080958477495304236) (lf 5570256915) (lf 5570256915)) (node (lf 94905178115550791936065562) (lf 810742494550982700) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389402701) (lf 1022413882503069718) (lf 8389402701) (lf 8389402701)) (node (lf 9187586568371679461560) (lf 122058139484216) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14966595727) (lf 963882479369502796) (lf 14966595727) (lf 14966595727)) (node (lf 5973286983) (lf 1008905279020679220) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 16845684774) (lf 1892455) (lf 1892455)) (lf 3277083))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 12416524453) (lf 136350985551916) (lf 12416524453) (lf 12416524453)) (node (lf 62127843418185) (lf 8855473095452583051340) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315497005) (lf 7305586271203111387150) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476787339) (lf 1105974) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 13825163342) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653084887) (lf 1022425976460066828) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 108862389141536) (lf 1728691) (lf 1728691))) (node (node (lf 10268876947) (lf 138547391594542) (lf 10268876947) (lf 10268876947)) (node (lf 1548449) (lf 9298086849239174463532) (lf 1548449) (lf 1548449)) (node (lf 15101321431) (lf 1022420479841370138) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529118) (lf 127556503011396) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 158336117121048) (lf 1026933973798649934) (lf 158336117121048) (lf 158336117121048)) (node (lf 15638077641) (lf 1135006070600597556) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 1022431476971077688) (lf 1908841) (lf 1908841)) (lf 3375405))) (node (node (node (lf 1613957) (lf 3391851) (lf 1613957) (lf 1613957)) (node (lf 26941055082509) (lf 1032238) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595473) (lf 1117005965742243918) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449927759) (lf 122055320911886) (lf 7449927759) (lf 7449927759))) (node (node (lf 918828891648401540) (lf 15033171973) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915996881045) (lf 15033172058) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900407449987498056) (lf 1022418280012775438) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2007269) (lf 108862657576996) (lf 2007269) (lf 2007269))) (node (node (lf 5972893719) (lf 1080962875541815348) (lf 5972893719) (lf 5972893719)) (node (lf 1613893) (lf 1008919572671741998) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 1022435873407041568) (lf 123710025179345) (lf 123710025179345)) (lf 3178761)) (node (node (lf 12013854883) (lf 123154362794074) (lf 12013854883) (lf 12013854883)) (node (lf 5436448837) (lf 1117010363385823286) (lf 5436448837) (lf 5436448837)) (node (lf 136904835916005) (lf 16845865020) (lf 136904835916005) (lf 136904835916005)) (lf 3211577))) (node (node (node (lf 335889) (lf 3252619) (lf 335889) (lf 335889)) (node (lf 6936768500368374268044) (lf 13825065014) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12470404365078690807826) (lf 1080987063388209242) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 132507191877809) (lf 90170020102166) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436219409) (lf 16912449541) (lf 5436219409) (lf 5436219409)) (node (lf 66524279136281) (lf 138553766936676) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272217) (lf 1022418280415428628) (lf 15101272217) (lf 15101272217)) (node (lf 16577781975) (lf 8560118009296671146032) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139161) (lf 138547391594550) (lf 14564139161) (lf 14564139161)) (node (lf 98531217785703672605851654) (lf 98962086740020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 1022439172210409508) (lf 1859779) (lf 1859779)) (lf 3326223)) (node (node (lf 8412490009117514285188) (lf 1135030260460388448) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695823) (lf 1008918473160097850) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 15235416144) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227973)))) (node (node (node (node (lf 286731) (lf 3178841) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 11543101484) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092566125297862) (lf 1026932871938129996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056363) (lf 6936723446222775697420) (lf 2056363) (lf 2056363))) (node (node (lf 1646761) (lf 1089543) (lf 1646761) (lf 1646761)) (node (lf 16174686377) (lf 1032250) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587207) (lf 1080990362862747750) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007267) (lf 114359544709146) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 94566926499884) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860085) (lf 8412526040109193527340) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034775) (lf 1022431474689376278) (lf 53332690034775) (lf 53332690034775)) (node (lf 1024123) (lf 108864268189756) (lf 1024123) (lf 1024123))) (node (node (lf 14966546583) (lf 1035940073407561804) (lf 14966546583) (lf 14966546583)) (node (lf 7047028805) (lf 1008905281033994292) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563297027211302) (lf 1022431476434206768) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277089))) (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 442414) (lf 15637881001) (lf 15637881001)) (node (lf 101553310987325458780586000) (lf 963883575995449422) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177901) (lf 6125057700878335901710) (lf 16175177901) (lf 16175177901))) (node (node (lf 7453250302387237781643) (lf 1105978) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 131955220676686) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 1130525561656688652) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131109) (lf 8191327234213792120864) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237015) (lf 98964972421172) (lf 1237015) (lf 1237015)) (node (lf 12685090993) (lf 94566456442924) (lf 12685090993) (lf 12685090993)) (node (lf 1843297) (lf 1044959918455324698) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529118) (lf 127556637229126) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1319065) (lf 113258624172110) (lf 1319065) (lf 1319065)) (node (lf 5167996995) (lf 8456192054) (lf 5167996995) (lf 5167996995)) (node (lf 66528037642343) (lf 1044959920468590648) (lf 66528037642343) (lf 66528037642343)) (lf 3457327))) (node (node (node (lf 319495) (lf 3539307) (lf 319495) (lf 319495)) (node (lf 59926403915789) (lf 113261777895476) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178579089) (lf 1080981565830021206) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449731119) (lf 87970862596116) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 15301910628) (lf 13892722831) (lf 13892722831)) (node (lf 9002839869819446395028) (lf 16643981402) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297584074776) (lf 1022439170734014478) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523817079) (lf 6789194543922755797030) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825475609) (lf 1135006071204577332) (lf 3825475609) (lf 3825475609)) (node (lf 11953940561512599404548) (lf 123151745499182) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709958062288) (lf 10738229280) (lf 123709958062288) (lf 123709958062288)) (lf 3293449)) (node (node (lf 88253503491431971867082756) (lf 126452897726554) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7315496973) (lf 1135030259721961526) (lf 7315496973) (lf 7315496973)) (node (lf 136904835915945) (lf 15235317828) (lf 136904835915945) (lf 136904835915945)) (lf 3359035))) (node (node (node (lf 598057) (lf 3449251) (lf 598057) (lf 598057)) (node (lf 8707709974640019669132) (lf 15301640246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 1135032458745249882) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 8191201127926667378710) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940559) (lf 1089662) (lf 14026940559) (lf 14026940559)) (node (lf 11511308765289750265880) (lf 138553901154406) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136904298930329) (lf 1130517865612050452) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466164280) (lf 107763951239216) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 50031738707979) (lf 8456159239) (lf 50031738707979) (lf 50031738707979)) (node (lf 127008023060679) (lf 918833285130829876) (lf 127008023060679) (lf 127008023060679)) (node (lf 64328745918533) (lf 1022413883576811558) (lf 64328745918533) (lf 64328745918533)) (lf 3277077)) (node (node (lf 1368103) (lf 1080989263820882020) (lf 1368103) (lf 1368103)) (node (lf 52232238784527) (lf 112158642372666) (lf 52232238784527) (lf 52232238784527)) (node (lf 909411) (lf 15235481688) (lf 909411) (lf 909411)) (lf 3211591)))) (node (node (node (node (lf 548899) (lf 3293529) (lf 548899) (lf 548899)) (node (lf 3825606697) (lf 112161729380396) (lf 3825606697) (lf 3825606697)) (node (lf 8781650092566125265038) (lf 8855446073854818779212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194661) (lf 8191201122429109239820) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812045835) (lf 11543830572) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 123158993305676) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1022398488668962828) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 91270202834976) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 8925954094) (lf 12013756563) (lf 12013756563)) (node (lf 1423205656064065580) (lf 1135001672419295276) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 69825498701911) (lf 1044959918186889238) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072827) (lf 118759872987196) (lf 2072827) (lf 2072827))) (node (node (lf 1237135) (lf 1117004866834595916) (lf 1237135) (lf 1237135)) (node (lf 13490512069) (lf 9298185932829023305780) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 1044959919931719728) (lf 128108608413863) (lf 128108608413863)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (node (lf 3959808043) (lf 14362001454) (lf 3959808043) (lf 3959808043)) (node (lf 114912858317001) (lf 9150548944137946316878) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980484301) (lf 96766553096206) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797121270128132100) (lf 13691314252) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93091568007182266614972436) (lf 14362034262) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8191327264458147414166) (lf 1022398488803180558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564533) (lf 7305658340891777351716) (lf 7852564533) (lf 7852564533))) (node (node (lf 10256777044238889312262) (lf 927840488345157684) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103366442483872) (lf 1026915281496997932) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332690018385) (lf 1130494776672829472) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260675) (lf 122060286967896) (lf 3260675) (lf 3260675))) (node (node (lf 1843361) (lf 1008923973335646294) (lf 1843361) (lf 1843361)) (node (lf 13758980291) (lf 1080976068271767606) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738633) (lf 1022431477239513148) (lf 66527500738633) (lf 66527500738633)) (lf 3375413))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 125356405981236) (lf 97318390292645) (lf 97318390292645)) (node (lf 8265082710607389065360) (lf 8412724221582542372950) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 131957436235982) (lf 96766955749396) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 2214731791) (lf 15436144742) (lf 2214731791) (lf 2214731791)) (node (lf 31339772698647) (lf 126458870415456) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885015) (lf 16845488142) (lf 16711885015) (lf 16711885015)) (node (lf 8523800679) (lf 101166210285606) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 117656804573238) (lf 10805780631) (lf 10805780631)) (node (lf 15369576645) (lf 125352782102574) (lf 15369576645) (lf 15369576645)) (node (lf 1013431976446263456) (lf 1022413883442593828) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244301)) (node (node (lf 99517413499043) (lf 138547391594586) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912724033677) (lf 1117019159478976566) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899593) (lf 1022439174492110918) (lf 136904835899593) (lf 136904835899593)) (lf 3506491))) (node (node (node (lf 1253511) (lf 3391869) (lf 1253511) (lf 1253511)) (node (lf 11142328842871013457934) (lf 16912449590) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14161584277) (lf 8486529217773582450784) (lf 14161584277) (lf 14161584277)) (node (lf 1085498367919390896) (lf 114359276273686) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879587985) (lf 810742494416699399) (lf 11879587985) (lf 11879587985)) (node (lf 16711622837) (lf 16107159664) (lf 16711622837) (lf 16711622837)) (node (lf 6107586587) (lf 1044959918052671508) (lf 6107586587) (lf 6107586587)) (node (lf 136905775325369) (lf 122057602613296) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805797015) (lf 125353251864634) (lf 10805797015) (lf 10805797015)) (node (lf 7896134315035445444742) (lf 98964502691892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307766132933) (lf 1022431475763118118) (lf 130307766132933) (lf 130307766132933)) (lf 3211543)) (node (node (lf 88858040197222780681601030) (lf 1135032459483644004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912858300615) (lf 1008923970718318650) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958125) (lf 15235530846) (lf 1958125) (lf 1958125)) (lf 3440975)))) (node (node (node (node (lf 1335429) (lf 3195229) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 123156845821996) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412365) (lf 8855464088253328293964) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389501029) (lf 118756651761676) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403029131) (lf 12080685108) (lf 10403029131) (lf 10403029131)) (node (lf 12148170899) (lf 136353133035596) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 1022407284762116108) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 103364830920736) (lf 2056403) (lf 2056403))) (node (node (lf 1243006692703223812) (lf 123154362794030) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 139100905971885) (lf 1026915279751823404) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451407) (lf 1022407285701640218) (lf 69825364451407) (lf 69825364451407)) (node (lf 1139548161054703804) (lf 7674737355146901635140) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 999887088542466190) (lf 963883579015348302) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14027399365) (lf 9298194940028278063156) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394278) (lf 16845766704) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162407))) (node (node (node (lf 565253) (lf 3211625) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 15435874350) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 1117005965339344974) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523751535) (lf 107761669537806) (lf 8523751535) (lf 8523751535))) (node (node (lf 112711552868493) (lf 737285) (lf 112711552868493) (lf 112711552868493)) (node (lf 103916265447589) (lf 131955757547606) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1130491476929937422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 8191201135623248773156) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 1026919677798285319) (lf 1253401) (lf 1253401)) (node (lf 13356277955) (lf 9298276000423524368428) (lf 13356277955) (lf 13356277955)) (node (lf 6510288929) (lf 882793494539173920) (lf 6510288929) (lf 6510288929)) (lf 3482023)) (node (node (lf 2617548835) (lf 1135024762902249558) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 1135020364117164086) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 1130525564877914172) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424567))) (node (node (node (lf 335879) (lf 3391859) (lf 335879) (lf 335879)) (node (lf 97318390243469) (lf 138550545711156) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609772716176) (lf 1026938371241181270) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992432) (lf 122055723565076) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473613) (lf 16643981317) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 15033417824) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762043081) (lf 1022405086275698708) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798647) (lf 114360350015526) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393365) (lf 126452763508790) (lf 12416393365) (lf 12416393365)) (node (lf 47834058006599) (lf 131949851967534) (lf 47834058006599) (lf 47834058006599)) (node (lf 811075) (lf 1022425978070679588) (lf 811075) (lf 811075)) (lf 3162383)) (node (node (lf 125905692598437) (lf 1035951068523839584) (lf 125905692598437) (lf 125905692598437)) (node (lf 8707800064226900869260) (lf 1135043453861691446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063176) (lf 1022435876628267088) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3350935))) (node (node (node (lf 1253509) (lf 3539325) (lf 1253509) (lf 1253509)) (node (lf 62125695688745) (lf 14362001466) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443285653) (lf 8855473106447699329120) (lf 16443285653) (lf 16443285653)) (node (lf 958563) (lf 8191075029336124031002) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 94566926204972) (lf 1543675923) (lf 1543675923)) (node (lf 16711622809) (lf 810742494416715820) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825607806998102042) (lf 1022405086409916438) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136904835801273) (lf 107764488110136) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805764239) (lf 138547391594554) (lf 10805764239) (lf 10805764239)) (node (lf 8486466157489704943750) (lf 9298086853637220974644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229092) (lf 1044959919260631078) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326231)) (node (node (lf 1035920284480454790) (lf 1135033558995271782) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131405666967751) (lf 1135030259721961530) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941675) (lf 78074720927756) (lf 1941675) (lf 1941675)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p30640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dce69e8cbf1a0234dc6708d41041a012c06d82d700760e2c7d44b358d421a341668db91b5234446bc8d6319de0ac416b8b6a963f13842454b0f82ca27de07b8090937f1834301840f033a104a4d6c51300a601644ff84130c8a1b5c4d6872f1112216c41e8fff09ae26fa4d3c603134e19ca4e5c311061e23d24d3c68d0d2a0ca4381494192f21a7434a86030d1a2c3c4a085d10ce619c42be87030afe08ac07d80470122009c11582f7051607924a0c9790c062c7c4a0822b0bba19ca4bcc6950c061a342ed8671074a1c024a0cb1f161e269c4bc8b351b8e0a444a04979963e2c3c4d3860f0c0619dc4fb8dc7128203d413682f712f2272c5b94979861e295a4a0c2f712823da44bb830f127925064bc830f128127de63789f513ee0244229844f18f614046114b1f961e269c34a868d0e0617742ed8b1e966b27d44fb848a963f36d46e38c4d172e0c3418782ab166a2c7c67d4c4d8c0625e44bb901f189a02425cbc6a10c061a3452b82cd00862e5c4fb80910916313633b80f9066d2e5e1888a21163f010c301828b0cee0cdc07c88d301212c3e4d386a10d2a1a3458f85d11b8e0bfc3828db502ca05841668cfb05562e5c5b9833706220a2c5874b1f8d2a1a3438081670e05272e1898b1e934f1a5434683230e0a31344d381651aa5269e626868d0d2a0c8c38185db0bba1c148098ae71aa6272c30686030cee37a465a80f701223de40298ddd0826335c1f689a6989b1a3434a83230e061c148098ae72052313481586950d1a1c142728ad4a05715046f4501b8eaa21cc3bb4c4d8bb617744e54c0f8a2631324e5c4e51396140c80d90209397272c632844f0a0e303a814c68d0d2a0c8c813c4eb0e0940962968df89397272c4e48090a047147428f8c32a043276c4ee8090a03f25e44bb848aa03b1e543a4501b889e114c609850518c91d36038874d102940661c881510a86134421a90179026219c3ff428d851a024265acde90c1a011c02083df1ba232d41e4898aa02b0cbc339479790ce1e5a4fdc9f913f60242809c6950c061a342e8867320230cbc381500f81de0242806c167012130e628f8c3889170a4414780908907120c348848a9f930d0c19f84809f671c5441548458e2e3eca405c86f101520b62fa865d1f9221123fdc82d0ff53f7631f851d0db23f72805c0fb012140263f087d8a00f216c41e4fb98bea3ee43ea4fb78e2a3eda440c3750b391ca644087cf0d0b1c443948685060940167b08874a0070d8c6ed4fbf8aba3efa800c6d70c8a1c9a7ffc3630b151c7e315871e9ffb10ec2094ffb876a0f6a7fcc3a301213fde3c4878190e21e027fac78f1fe71d340384ff18f1a1f2643387c8902f205c3e6c8270f993fb62698fec90ef18fc393484b909617d239ec73d10ed1d163a288750e353fbe1ac83da9fdb11a425c4feb89821212396c7110e5920ae36d872a8e831d044154fa780e23e9c17844bd88d611b401a44b7897a1a6425b4fe98c9a3f9e38886db0e513f961de83bb00693f8e38886d70c8a1ca22c7c55d0b1d3f862b2865506ea1b9c2d24fdf8aca15a40ff4fdd9e7a1c9a7edc745108a17d27ecc5270aad3f5e2fa88751106211240dc3b9076e00d222dc45b10353f567e288869fa7159c2b480349fa31b6429087269f9f22243934fcd8c6e1c8a7e5cf3b10a53f2644188529f8f18fc423c7110e511ec62b186c10c6215fa3d6cfb1110109e62ae85f5108e1cf43d68839110a09e42c783f30e5d1cfe2ae87d10faa1cf439f87ad1072212c13c858f07e217d23a1c7430f613f16437883a9f8708cc13e82749f83221c3934fbf86c6163a7dec83d10b620327ddc72f1f5b3eb413a4fb990b6212a7dbc29b06093ed611b829b06111c9e38887269f671b0c38e4fb1910621d27d7c85b0f5d3eb63d7885b11113eae020810f02593ea617780711f4f1f2c3a6c8510e993e9619f83788b27015c2c981fe85a7011410e81c103d10b26164869305a53e8e02b821f03f90306020826301813e863b58f9f90e61e2a7cec0dd0345043e087810d0d513e6e1cc83ff08b1127e24f84a70d513e66021815f01213e5e2cb839d1ef93e562b285990c253e4e0e081e69f2301641a083b506ed3e3e2b1856706b53e3610f821d04d1101e203834106ed3e267c48f8b06fa0dec1fe833f07b53e2e1cb839907b53e26203837e9f0f19541da86129f0b17940f486f905993df602b8f7c9f07015c11080909f03042c0964001801e000410981ce9eff042c0af812c9efb0804019837a9ef70e641fe845c9ef301641ce80909eef042c161812c9eeb3dcc061863b04d13dce02080c08f2b21cc3ca4f71843a015c0e082009edf015c10f82029edb11240484f6b8e2e18c4360871e9ed30bf417f80909ecf0e9c0484f6590c221bc3e94f6389ca154a7b0c8830f9d3d7e388829b0db60c247a5872888b71cf4442445588aa022422d4f5d86e200d27a2c55b0d6e18847a24f5b8e2e18e4361831d0e3d3d662b1857c9eaf1de443387629eab0bdc1664f538d721c8638b87209ea3078c7a7c56306b216127a6c6b50c4a0c4c38d4f4b910a3d2643c87d09e8f0a6418247258e2e1c927a2c1cd0ae93d0e2d386ee9e831d7c43887fc9e7f1c4432682330e523cf62fa888510f2211a79dc88311010dfe1a0837e8bc314541d6836307e9177e2ef808f0bc1) (ReplayFast.packedGroup 6 0x19c24bcc041008a19cc303826a84f308cc31081cd04f10fc635e83f0922b19442cf43f194160fc44d586530ce2110c21d899913ca14044eb43f187e2146429089e5137a1cbe37284db0e010fc632583f112ce1b6c145872e87e3011c2be89f500e6007c040890b07e227f4371865103fa167a1f8c62100360f9c039807d01a2249c00f80810b0e07fc1f88967010600841f380730b0e0de436b82330c961c44020804503ea09e47dd8245048e383a1f8c6d70c42249c119864b0e220c2c4b381f50e7e3edc4bf42798dae192c38881f51c5e3adc1f882788afb158c2be472f80820114138830b063225341358711046225fc3978299110a3d24182483b907621bc3fb457d8d7617442be44ef922a13ba4abc2f7059d250626b84b4922b010c023869f0d1a1222409c85b10691ef627284868ebf012c438875f01991e4638684328e97219c3a580708e1b20140d287df0f2113be277868d0d2a25e44d385dd0c06245433b89410f7a255c4fb85c90b4e15ac38686a10d3a183c32c86e91bd2354c07288130dfe0a4404884e102b6058467d803b166a37741c28b73051607b45068f6f03912dd6038901d039d2dce359861f0ab60b3c16681cb061615cc38d883310de21ea59accfb007603941bd8033067e37441c58a0d9a3601346da814f03fe361c16b820d1f51204e6f4868d0d2a27dc6a980e50dd237c41c881510a8610cc3ff8867102613424c0c159012113be1f38941134e1ef448a89570c0619dc4bc86950d1a0a442458f690e0a1384277898093ef2c3c4ac8704901f203c3bac8710ee9267e277809092b3058c4fb49578c0617242d3855b0c1a014c02c841312ae1bfc4ac8a0d133d217e43c885f0d1128366f48ddd07da335a4cfc69f00aa016434a84bb133e37c424b8ddc92b3015468d49578c1a014c30180590826015434a868d0e0a255c68d895905ae36d24acc0571b0d255e260897112b225844a986450a3e283426d895708c60d8c59a4a0d8a06256a48ecd1b05ae361a48ac9a712f2283434a868d122a1c14337891d1ed12d860d28b5598461de248ecdf11b3e1a7c34a805500a6015c02c8d1b19ae361c6ee84bb04e6125c48e4b3990221dae439876a941b25e44d389150b921ba403a80d301f2111c50647b38f660a0a596cb11061e2c92593c38d09a128365068d52964726fc3a44a0d9be2054434f868d0a7e12047d28ddd070e310426849e78f1a06b248ac91508a6111c26b8980922b1bfc33785dd1229276624c83f3133d2456275809100a6015c02a8db51b3e346c66b8d8705ae09cc48a49ad81fe04d24c0c52d1bf2145628a894f929e143c28885131875253e4a78c450a3631724a7c51d0a3e30c228ac51518d624a661e8521189514563e18c550a2a310a3e1c5170a3230ba3dec9a70b9217742d3894112f2180c4d686770f7a1a5434687050e1a1f0c486894f125203bc048813f09c205940b0898113b214d46a949d9990a31a428e8c5a930326042018df8930303bc06884570a5a024c04e83bf1b2a352c67a8caf01c600ec05a896983461d567cf8754929f24342ad8b6116a22d545ac85130c8a1b5c397888910b620f426b84eb169a02447ff8447169124a634a868d0e0a1c343e182031b0e335c1398d9e921b13bc3e8c45301211f0e2ad89d9141a27fc27286450dae24a44b489e703ea144c5ff858c8f7b269c37f8603135a19dc2e485dd0b4e25042b589790c1e0bdc17f87bd0f863da401381e9064609a23e1c6030cee183c07a832304d91ef62b581ed0f7a260448687d1129d1ef62b581ed0ab61c3434f86950122114c223844f16460df459387bd025e2cb43e18ba7172e2e7a596cb39172e2d02593cb730f862cb45a0851f164d1f0e3e887c296e72e9c5c4851f16fd2c8e34f869518de04bc3de850d096a2dca3dec2e10e1a2c8c3e187d1174e2e7c36b87bc8fa30c340e683231ab91f0e5ba81cd1ad91ef667782350e1a2ee416e87bd0f8621e43f087d1111a0c141868ba70c8a1cba5dccbcd179e14045dc4cef85320a6c5b54b2396462ce458b8b410db60a6c322872f05ba338644387bf90de1efa637c69f0d2a31ba65fc6b7196b21bc640c8610d1131be25d8b732049318e3b18c5390ce204a626c789189321c43af4c41834a30e64098c2390ce1e325b9cb7318ea312428d8c6296e72dcc61c8c5296e714742908c40935b26b45b94b978dae191425d8b9709712ffe7ea872e972f14341ae872f1faa162a5b9c6950d1a0ca43824b1fa00e1f524d6c9a70cde17242ee85a71282156c4bc860d0c0613044d68c75141a324c2728c85163e143426b84eb18c614b4048846301da104c5b0835d0c922cd636e849b1f7a162a58fcc750c1a180c6fc85110a1e3124631840f082a13840768f78935b13944d649bf90e61d524d6c9a70cde17744bc860d0c0626b463489d9137e143428c85171882314c20a84e101da02424d6c9a70b9225e44d68c81166a138462d851d0dae19145ff827b0e1a0a2c5988b55046a2c7c7dd4b3593ce122a58fc1f5179d26b64d3866f0b92169c4a0855b12f21c343068603135a13ac24549bf934e25e46fc85c9128215ac7b785dd161e1bfc33785c90dd22c7c29689bf0816066c1bd8033067e122c09f81610d420c947c28b3516e603946da8d871ada374468d820d009e00f41c582d71f51)) (q (ReplayFast.packedGroup 6 0x2e601c80b8826b013409a4137809a04da099c04d0265048601d81208197012c06540cd809603320fcc04f03f107de02781f6824b00ec09241d5807a0752091c03b0245047e01d811e86cf01441b3436980a20da21b2c05106c90dae028836a8e571c44395458d8aba1632418c87910611f8644187e0906f220c41b473790a21cda3f4c8510fd11e8e42887a28f3321443cc475990a21d62421c85110851d9642887649003214440047f390a21fca233c86708cd1cd643387349083219c42047e790ce1f9a3d0c8670f411de643387788edb219c3b647f190ce1fc2424c85b109520ce42d8858904f21bc43647b990de1ee2411c86f10651f7e3ef88228fdb1f7c3f648198fbe2062402c7df10091fd63ef87f48fbb209c3ee47b5904e1ed23d2c8270f491e6e413879a8e6721cc399481f90e6207a3f2c8730fc91e0e43987828e6321c4398479f90e21e7a344c8650d11201e43186888fc3217434445f5909e17d23a8c84d0be91d3e42485f488cf201c23340718ea201c23a4c74f00e11d1e3a480708e771d1c03840198e76006239bc73700311ce639c80188e6b1cd400c47338e6600623ecc7d90fc2223439343058e2a0c12184c71506110c1e38a830689ff1c4c27f45738ab615ca41ac43b10691ebe31687ae973f18b45cf44ef8e2e13ba38fc7170e3d164e10f8592818303cc0604c5580b23e92625c7171f9931163258fd0880f01642034c43843a3e4a61ec0431efd30ee1118f969863010c7c041fd80ae07f2100c0570401081602b820486f701641bd437980b20de21bbc05906ed0df602c837c86ff01641bf420380ae080a0f3c04503cd030e02080c2839315a40e443458ace0d12096c0430259034602980d08b4b15942d2413d80aa04f2062c0410189031e02080c68aff158c2bf45838ac6160a2d1c5650b4516862b285a08b3f15942cf459d8aca16720f2c04503c907b602281ec83d301140f441eb808a07aa1adc04706b530be3878f4c8b03158c2c045858ac61612391c7170e451c7638b871c92f31c3c4bc47cf808a1f3a2bec6290af92ffe02b8fde979f011c7c74b598492091470647318e620062506c3b507c1272e054861288e31aa408d899a88df11bc2388034933f3a7c78985431e2d266e3058609015e3f4a4c7c6450b19261634786970e0125ee35d85d10e01094e31081cd04a525e6389871118e9220637286530aca1724440493580b212da491c5690c1607a413549118d7a409a487c6e50d7a135c38248a58c9a19145ac47bd88d2121a385c6bd0f791c26384868b0e1521862ac883d89da267a41ac653076a10523e7c079004e07a23d7c653087619da3a2c6bd09d21c0239fc653088e19da2bac2f7059109e6387874484633cec417407380e61afc41a86a7046107fe2ae81fe8463010c023848883ff192436f8c3080e707fc4e5870f008e15f4039801f010222940fe89150462244449e89311286156c30f823705360c140fa86df0c921f5439f885b0aea24d2118c0730102007c0ff89cb114a07f448a870f008e15f4118862504f224844bb89eb04662dfc2ae81f50dbe19243ea873f10b626942bac7af107a194c13a8bcf0b190f0e2d3867284f307fc4e588a504620a5c35a80730102007c0fe89150e1e010c023855b04f2245c4918235060a1b7c3e9886f10c230ba13cc1ff1396229411881cd0ab6007c00d86250d6a01cc04081fd122a1c3c03e804100420114023808304660f0c5bf87cf110620bc3d38bff0aea09543028653079a03441bc83e3131e261413c899a8787073448a8045141a25ea118c0730102007c0fe89150e1e011c2be8231124225dc48189eb16fe0a2c2ae81f50dbe19243ea897910b6169c41e858c8463226402080450786243c145826b0462193430f86b50e5222aa618c1f50b19272e020804506162ee44e58931062623ea5dcc28b04e1280632687298e1e1ca24fcc043008e2ee2487c6b50e1e011c2be88f311f6240c5bf861f0e89128e34884a30e090f0e023857d13f2243c14589791306169c1e18a00985f1a2423086bd09111ede2ad882f0f6e15cc15985a705c21c0a611c6b30c3e1c6e387871a922b159448a4bff8ab620bc3d3857304a62f3e2d3827b0ce51eae42d87aa979b3b0472e82ad1df92ee62728482973f0104023844b07c92e263298443082d2dfe11b8f46922b1724371891496e7260c0f78b3584f609d2591c653088619da4c1c5c912af194433947298e363ec439447f990b61fe2493c51d0e4d0f0e30f855b0d6a1c3c02080471306249c495823705320c141d587cf110620bc2b883c307c6266a3a2c7450f9d128625086a8924f260c495823705320c143248fb8906b010c02289568f770a8435443f18e2a08dc1824295856620d442d87ba83ff0a54040807307e2172400f81ff124e27f40228967141b07d475c429587e217244fe89270c92169c023857d13ea156c02180451646253435f82f705920b3c4b3830b06320a5436f81f5121625fc2c682330e2a2832591c3f10b9227f432485a7008e15f44fa855b008201140e6890b051609ac1388231061625fc38a829912ce1b7c0fa858d141b2c7c1824a0b9f5e1f524f2c86f08c232024ebcf650d1126f60e68d5a87e30fc40228d6b07e2011c2be89f51b9e15b46fd49ab841235fa4d3c071164602e24ccc6530886) (ReplayFast.packedGroup 6 0x1f8614b87e0995f1204241869908da36e43824a2d8d5632bc51e86b30d6e29148858a2ca1b71a64235870121a30e8c1ad4cafa1a228ec3558899113632bc519863319de291435686b5148628b4272835909021614241846d03b6436a657d0f3195d1fe61b18c450a4222243fc83f4a1a343445229109147a1adc51686ab22170c6c3905109a1a232be52286ab195d441e31f861b08521972882c2350609434628390d11465440e2d3827b0cbd434635590d119ea2912880c3590af943fe2d38d00a1fb0ec443c50cf8c7e1b3c2d990cea1f71b0c39050cfa19e211a87cc43921ef06dc87ac5290aa943ce2828a38a1e309a41378289018543be21c8ffa9ea318ec7a84e0f9112221c40988270ae61bbc0e58e0ea1db1a6c16550d5a1aa2222875c2c70905436e095881b21b543a60f1863504d1439e4188854a0c7418c44350e58b6615cc871d0dd0ddd438623484f0a1bf16cc2b850dd906221aa86dc63307b60f8c7ac80f50bb2175c04850d984e209b40eb823b0069435e2d48570a1ab20cc32f50d38d6a0c3c38d50d18a0628e27fac6351fe9433e7e5865ca19b177403980908ee3115422f80ef08311be622e85c906f91bce37c86f30d510bb6036806f05da1dc409050cb81ae068a824c2ad039d3e461bd83771f22412237ec1590dfa1bdc08ac13d0227045408986a8a1931fd43b343e581fe04821eec3e50bfa0f72863c0e50e1a10ba862c12105d61dc63e68770a18718d42bf50c181ca279a85fc005016942f60ac8221060115de3ba813287ab15dc1ea835aa177037401c804d01fe42e63a3876b023d19a6017802b02e9198e33486630c2542de080811ea13b1bfc1d485e50b0a1bfc84e86290bc942d63648584a1671fd43bf441786760d22208c411082d42c62a18f36a15f022c27850ad810a13c2855c0f508b942a6099801303ed429e3458699090942962fb860507c1428e0b284f0a143196c79c509f811e021c22e509d8dfe179a3afc0990ebd426e1c4874aa05b18e4816509987a20f643095097842600f402681451fe542560df806500ce1e943e6879b03f20bb42d581d288f311cc23c86a8a127100406850919f02134c22b4117822e1aa2847c0ff023d423610e81fc8eb701b4034806f039e1e6c3b8875b2117048400680b2a11312b409e50878dfe0c02842d041023d420e1fe84b106ed420604f80c2a0ff0de42e28458a0fb1e6c3b8507b85ae06fc0fc5079812a033405a9077937e1d8283ac121209604d2839c29f006941c60828173026a1de43c246859e763d84342506f8e2a1a0c42487d511121a12341c6830d0e41b6423906b9e960c1282bc0a101ea030a7aec46f20ae12d409d8f5ca0d308940f450678a0a2a5a832c14320ba04143b1877902693fe60238ff8a0c7209c37750618d9612f42434c658a2e1474632505f820a04ca82ec0990199416e1c88de2a0b337546bd85891bd9415e23784b8a0ab046c01a4277846e09da4acc39712b1414e4138886a0a306fc0e74c5f84be079a607cc5f181e315a827c04700820f7a826c0f1018d412e3b58776a0931954309504781d2031a822c64d0e4d410e10a8ff2a0831d643b7503f8d9e1caa81ec6cb0d5140ee31c9039863a1c9281bc6550dce0dd42ce5035875217a2819c1cd0d6e15ca818c297196940be187885aa05b1b1439247dd8b4e15ca39cc7dd0e7140ae3688cb4a0531b1418d8724a04f0c3c52d502589ca1c0280fcfe50c2535763648d5ca03b136c7ff4f9788720ed432a8f96a0331b247ac5013813a00d27c2c6bb1f093ffe37286bf8d7e0bdc3824ff583c615fa7f7cfd503fd263e327898e9fbf169c2cf4f518d8e3d427eec7db0eda04827e8cff503453d5635f8f549f9b15843984fc38442080a7dec46909093eee1a884809f73078c7d8c6350b093eae0508f729f4b075c1344f9f82c602427cbc375081d33ee2e38cfa9f270bdc3814f8f8b4e1c027c4c4c10dd91eb63d6871a9f0b1b8c2e387010e06130417e849b06ba16742d185f703fa07042bf4f81867e0dda7bfc46909013dde3f787e506953dd611181fc9edf043c15e812c9ecb0d243f680709e9b1abc2b84f47906e21a275bceb11d4e125c7324e2f90be2212707c2e1059537c60dd8f689bbb08bc2f14dd18d5e16ac3774db982be04b26d4c1cd0f6d33ee3198cfa9b2b043c0964d799d6a3ac43758e9a9ac710e42aa4d5d83c60b2a6a5c359090135061ac846909a61b1c2404d3d88720ed469bc6331fdd344627287089a0318cc3638cfb86b23d622f0c41f0bc133d631b871c99df1b04657c6310e39320611281ec98df1ae43814c6b845a178a634c289050a02425dcc7490f6a0a0a5cbc6b90e392dfe26286ec935b08dc18449a7845a179a3fbc7f71016126a4c7c23310911046302841092b30cfc1bd49238e621cea3dbc6b70f6d24363888b96910700e44d348798e223f72439c563124521c6228890c90df05747d5486d80823dd2433c0e52031219636e8ffe90c701647c445e18c8e178242ec55d131d128e34c84a290b71c545bf4859809a26b2428c62f1771213e1158958909b190c7e1482b8e2220aa425c15f1eed15c62ad85708b1715742c541d1807a07420e9c03d03a5073e01e81ce869f00fc1a7434b807e0d2a1a4c03f06910d3601f834c816f00e405b40b3807202ca05ac0390169))) (q (q (ReplayFast.packedGroup 6 0x1dac845518b953616ac54c5189804601d4061518793e634ba8c2c2c31121460e04e80d09adf35bc6cb820b1afd35be10c820f1add3fd61cd8ff4a30319bc6ee517581ba025c8ba517f90921f54183517d93e637ea8bdc27319a1433e30b90ce93e7158c2b289f299e3050c0a48d1300ba33c28adc147092a203e09a880f099127ce4f9915b15c316bc2d98ae0974716a45d1517981aa3fca8bbcc3100ee1d3202ec15500b945d605991738eaa06928b8c5770f1122462b18569112145be2b1856515ae16ac56a4c7f98f231dc2d98c7e98f316ac2d78c78a2db349468f82ad19b545ae0a18134a2d301440268d0ca2cf038c5dc5165818600a409651638d2e1a8c2b28567097612e41fe8378a2c337ec6f786eb1b65456e2b1856522b32bac2d58ae2a17b033c20a50898a8214fc6ef50838ac615a411481e8979f45545e7487380fa021c07a80fb10e53fd62b28567094a0dea7bec89f114602426d1c89911360242620cdef1bce150c6a84bfb873e0d6a5fbc287045e19ca5fac2d719fd1d36021874c941335a467b82ad1b5d27ce2b1856513c72b9457985a915d927761cf80f507ae117a4eac5630aca01ec03c85e2935335642b68da292972b5c2d48ad8927f158c2b289e113ba16a44f1492981ea115a448c22703d1223e4a789289087375c6f584971a291d36085809f1fa51bf6046808b0bc5170607d845c8b3718fc3678846899f1b247fa44798a3a144c5fb415797ea145c5fd405b809a016c714405f8e9a132202dccd719aa01440278e411c6a055c2cb859b08f2016c3808703095a1bf202dccd519ae013c71a80511c82055c2cd84790226016c2598e4480b7133c2b5805b009e38d485e8e3919aa335c0288e4102ae166c23c81130b2e39242c3806100be1bac2e08843102a4584841813c899f016c0278e35217a38e466a8cd700a239040ab859b08f2044c2cb8e4905a638cc2678e450dd6252c8ac82ad025a3892408c1c70541133e0278e3519aa335c0288e4102ae166c23c8113096511e60288e41009e38d40ab85971c92166c02d8cd719aa1a4c35e86c7217a0b4c71c8e33099e391423c847d1c7e24fc71244af8c6a3d620abc04f1c6a01447208cd719aa055c100802f038e20442578f7d027920460288e41009e38d40ab8201005e12cc7228f711c66016c35e86c7217a38e42678e49073a1792267c6c70d7a27cc3758e3f129611fc1568e248967056c8444157809e38d47b88e3300a23904047808b02ae3914256837b006204f20abc04f1c6a088471c82231c92022c02d84c10dd61c244a582ad1c4a0176084812c80b7013c71a80511c82335c66a86cb00ba12bc0e3820500a2390402e804f1c6a12b472284b11c8e456c2cb83751c92016c1108e390dd626a4504851f13a9016e0288e4100ba1b2c0ab84ad00b638b44478e39036612ca0abc04f1c6a335466b80511c821b2c02e84af038e12b404581570402016c716405d809e38d40288e4100ba133c0ac815b1efa38e472285970dd6392202ec2a3000e0174267812b210638946208810899f133c365804f1c6a01447208cd719aa2242841c05d00c2055c0ad8e2d1c8a420c268515b899e1b2c151804f1c6a0144720800700ba335c66a86e922b6389409087731032458461d889102b2056c384516180a2390402e8061091a12b42668e44a2b704240aa813d0d9612bc15e890e899f133c0288e4107360e5c04686cb090e11a4236813c899f023436580511c82335c66a810922b638e415e84cea2b70144720839b011e023404486cb096527ce375856d13e51fa63f48814927f0ab42b6893e912304f401881130b360dea447c04f1c6a055c0288e4119ae335425781c704020dbc0d9888f1f0512ce0278e3500a2390466b8cd50966080401781c7099f12bc09e44b39c8a013c71a80511c82015466b8cd50b2e166c8ad8e4902261bac09e889106de0242257c4af09661aa202dc0511c82335466b84b3095e1aa42468e452106013c71a800700b601742cb915b1c92133c3758e39217a0a8c15e8e2503561e2c620c76b0241133e02d805d00c231042674f7d811a022c7be515f844208028aec10902aa04f28adc5970b361c02841c04f1c6a014472085430a72390c7238399210612c40188033027a022c0fe515982aa056471282ad1c71455e0e081e4a2ab1b0c67a515381e63dca8a8c21f045a168a8a7c5a51eea16728a6c58504523d628a5c63b04dd45260b08c30a1bf1abc86f51479c2e3afc1238eeaa28b03cc07d83dea28718b422780f107c1450633686670c2544fe33c83350e1144f67b480910bba1c2289dc4d71ffd44e632885c90ce1352e3638d4a8fbb19e40e587dca07b1594373903ca26f1d943c3503d88d240f2391c62b0e4544d63d68726a26718ac422467b891619e633d85f70cf144c63258a34a25f18b4225867090cb1574432512d8a06291238fc6b90e3d44ae2818a3aa25321f4419865ca24f0dd437384b4a24b06dc2a949278db2249a891c74b13cd44862d986eca23f0aa42b94f878aca3e1a88ec3470ae1446e35e8cf4a233221c41386eca0e708e411d9072a22f402444688469e9f1b1c7a750dda1ba15ca88ad0dd0dd9444e42385f10609215e377882710ad4446315871ca21f17143288670a21b06c426e8556a21721244035109a0a6211a879c22903d9) (ReplayFast.packedGroup 6 0x445a93bc153250949be1ca9276a48b03549374b61820a2d828fdc6cf2489473e06e91faa19714d490544798132473a0abc47902ad42ee0a190baa13b053c86547f98c961fe2848c22f21391a0e1cf90908bdf17bc3415271853644127f3c63f1fcd19ae116866aa4c7052c93851bb829646ea8e8c0db23a1475606d91d4a3930e3c8e451e3872e478a8dfc147237d4656104919499e3054467851a181da46825fbc62f17ed490e0a4811ea0f3035483c504984264122886c5272219419e28190669ba31b446e85225845248928fec22924f50f561d383d4a3df0e9c93151d782ca47f21dcc3b9248541860949060a10f08bc84351c78746475a2cbc2230b2d460e2a691eea0a3082482848738bf221ca86fc61721bd21963238864a21f18a48874c5f844a317a67dc6bb19f5217636b885c90b3050442c4fb58e2a3ed2425c04310953ee604e91c680b7012c02d4f8181d2460a364c6c91f7117ee1cb8f8089df17ec2774c55872e3152621c0451885445e88b8fb69e7b157479e8fe2a4c30a7c9304b398f5a3f9a0a6c14d16714a4e7b08304a52317ac2f6906ca01b08ac806528f844a0792265c22d0bd1131e263806d09954a361c880e70e754a2e07a80c6a5131b1c2c1483f8fca20fa943c39907fa0df2912c3a324494a1637582ee8b471b9c2d15283809a051c3a5501983ca40640f351a78d7615fa4e5c0ed01a2469c4e5466b8cd6098414952818a5612da93fc6530cea49f62fe8414a4f715ec0f452798202053408f5277843649d60a9874a801700fc3f3874b00160d22925c0f324953d067a0842ea4e7181c30884188eab1d547ce5271855a0492937c3cd20f11be61fe84a50df213c2935c4f524d549b62fb860704d149ae29a8ac69ecf08b47b35269815a02ac309526781f608b43378292a4cb03e422f52638cde269a138c0f504e102ee05d8034a4c30a7401a525f8066079a846c1c121194976201925b81de115a92cc653076a18b430947e98fd20d2292bc6910d321c12251c4b70dca128c25a52558ace15943518697096a494e1cc83789eaf41740828f56a4a331243ba80cd001a04ca856c089215948fe91f83daa49f0c4454150d78c2e435a926c0f12497027c7b952498c5a08b43378ff907b5491e30c90d2a48b1ab489a5243817a08ec0575241846e3d7a91fc63b1ee60f7291ec1730f021da2614c0ff185148161c5833b07d64812847c141211d40f681e812c823318a42bf41178232045a91dc3cb246f025491b52398dd613327a7c6331e9d48de06a80b48a4714cc27a8522a46b06fc0fb5233807e0e2c7f9401d804a00740b083a5012148c68b980b4a45f0e6c04851d181324742916c03901ca47c60a191f098f331e4575522b873210041bb427187ae030a133c2670bfe09c2914c2a305d541860148025003a00bc8305227a1660da27abcf57026548962bd85e48fd31fa4264508782ce421a2cbc5970401488e1ce837aa2e345c40d1522182423e867d081a2a43f0f5c22b521d81c20f2405a521b812e02d2905c14924152d860a18b61026948661178090a42f04cc17792158f9a1df2614c141235a30a2909c09501aa03322e8c5d1242318a4339520f82ce3e0a906c39b06ed482e07f91a4a413044409e41ab8f1606aa903c09d01d2030a902c49906c9480e1148f78a403042425951fb937e1f948fd51ff821204f28fec3a50a9a13c28fdc3cd0692004405a51f980a2426a8fbc01d004a0242162c01b0046024215dc2c505761aa28fac38507d610ba845c9bf211547ce1e680b4a3e301347e851ef874a03e422b458f90be20e42c751ed874a0ff42528376a3d7003405a51e9825a1af408751e78dca1b8c1bd51e580a20cec7b251e3867e25641bb91e18caa167a8efc2c11b7142de0a490b6a3bb04640ba51db858230f2051c0a10146184a003c03b035a1e2c3c6876b0e96001c08f51d989a2205e40b82f0a3af15ec1ad51d587de03328abc21d22ad474e3c681a2a3a30fb406651cf84e6032a85cc03b2171473601d814d072242e28e5ca8514ae0c3c57351c9867616241b351c781d23dca8e2c469097d470e02080f101210fee1fd84050c251fbe1c1833b06ca0d243f287eea05b0c7c81649998c5226628e0c409081a184a8dfc497026946f607a83d1014603128ddc101055a048261cc1a5187213222bcc57905a546e602791b78e921f341755043807a051c0268395208546d60a1810516c204ca59cc11f167213228d9c209037e074a8d8c22f044e15fa8d7c46909ae1af424351ada096047a8d5c0e3224546a622e84570c5a0f8a8d3c0a701a146960d28fa1023d468e1cb840b1f013d9e07d8f66a343080401580d0a33f00fc1c68ff2a33b0264065519b8d8a1b040f450398c721a3c81c5199892e345a418c831107102e606e80b8a32f02947e9494b92962b52832c0d720c936866748d591b420ac4673519181ae332a5bec58916f93736155814b0241372e0a08c2981fe04ca5cac5a918512e4e2b1856517222e542d78b929ad3372c6e6838b1bc526ae8c889ab1ad1465615890508f973fcc37587cb05e1464e06e9069812e02ca6adc5630ad241a25d1c0e701b2332a5cecba3173933a66ad8ce90552338a6adc2ab055a356a8c8c215041e35526e5c393071e372a5bac1bf16e9463e06e80e5195146368b78adaa117)) (q (ReplayFast.packedGroup 6 0x3cf417088870f7e209c16d86ef0b4e19cc33c865108962a6c0fa8a32941f1b5444a8897142e112c50792f1110e209c0db85590982138c27386ed09164cba4ccc123158e1a2418793470d5a0ad450e828b257a4cb40d489989e7b211c978913093330b8436a88c514a628e417a92f10fa2221c33c88271e85048e091932915e917be26985270bdd048e9948add26520ad436a829b024628a4145862f16464cb45a4899905c2211c44387bf05b629140fa934e933318bc1458b2326520ad436a829b265a2d241708847110e1efc41382db148a1b540fa8aef15ce1944357932082474d4499486d526ae4d4c4448885200e3d249a58a4502464d3455090ff03fd048e93882350762189c0918f3d156626645775357a6524d5652286d505361c5497892411112221c573855b0d5e188427eccb509fa4d129a9d34b108d4d469948ad0a69f2bbc514828b26014d365778aa10896443a9a5cb49133222929a4c62f16454d1e188868893cb209c4f252a18d5e166c4428f49111218fc30e92a0a68b1c543268237109127962ad86af13ca4ada9a1c6b123c94ca615a90faa5434a8493852b7a1be44841a384c109014486357912099bb110c87a473780aa04e43e8455d82560242091c64b11da239c47588e9053608d41869329256e0c242ad855d0abe15840b7816d15ce2bbc39b81b72602443c3c7876f051e1f440d38123025633729a0c28b04ce49b4134905725452d462898b50a67f0e543a542b586161a2436a829b20da0ad452249998b8a2662893c4b91fd71b9c62a46898daa1ab42f845ef88d2449a15ac30b063a0c6c15a86b11fd50ad618d831d06160a6c36a8689104e1ee42f784610d863fac171811d05693fae8998a11046a445c31f8a5a823b1bc408e8fea885310a4867533d86ea12fa99bc235266d4cee325851f0e4d4ce695186730b961f425a4c64d169117c614d92910e3617c499353378c7e445a99ac27d14894cce373836f09694cc612b82610c252d263258b48a65f169c33c532d836e0cda995cfa3066d443622586788aaf19442d044d98a4e44342ab84d9091541ce7c0819e9abb4a6c32f82e104f6357483990e8a653441452f52418c9a49027cbc5251f2d4c9e94887ac8be321d42f88f611f6d4c9618d86c58d8a1c82991cf6110b54c861e186eea63f1e240d3531d8c5e19ca980c65126014c6e2ad910aa51b0b9c94652c78b664b1a59cc63f16714a862d992a0a09f18b4023804125d6413a98cc5f7214a0f8c1cf845ca62f08ac7cc5315810a0a4a989c04700820f8a981d3030b354c4611a91168353089c9368bf6834f069c03281a8a60318a4980530f874e115a88ac5b3222a437a95bc715046a0eb495b424f8b5e162a120c241049e2122986c6cf10ed116e22d8926a61718fc4935269a4d205d2984c5650bbe37ea983c2990d9e41b6326823720d93f0613e90d489e71c448858cb509e63f02982cf61105d4c0e4428f4922094c062e28672a5b30ecc96c49d793ae0c1a97fcb55026d4bf6317826c94030c4411a862514014bee2d98c76a5f3185c42451a1843e468297bc21f05254bd678b8f1d0dd63bf2979c3750dce19548a745ef8e2217ba978c64d108d4b9e79d859aa22710ec97392ec843b087410046898fa6444a2f7c5ef0d1232d48049113910e444a2f7c5f30bdd4bbe1ce84b6906b10ec41a504f8106011c020807d2352413a976c62d08762832975c43b076a0f7a08bd269022d1f8636a87e0a5d3011c0228584a057157481552e79f72104a343cf610d0d4b9621c85508d0f17cc3438304a5c70e4c89152e18d764a9296fc3930e952cde59b85a916754b76371859ca5b71a4c34d8706a5b3193c42452d78f2e1d5c83447a380ae01642d241f783ee1e8c3bd52d5811e0802969c1f510994b4662681a4a463025c06e9230a59f040409052cd8b5e1b4437752c58aba4b123ddc03100661eea965c55d0c8e2122964c0e516c1045e08b8174a58f437c873d0e70cb94b1636e8cb49fbf3ebc41982750cbe07bc7ef52c390461d3a0e4c29d03914b063a590c0839308e40e452bf8bfa184413752b5876a4ad295ec0450082099a95dc439141940c636a9030a57303cc06252b78c4e212295ac4390829439630b90e4a567185c2d990df21ce197a958c0f3018d4abe2fb860507b54ab6321865ea5571b8c2cf52a98b4e072c2bf4c938b52324a953c5af190d02b6056809f07c14a962c2914d03c920d61da862d106a3ee41f052a3851618bc33b47c183ea0b6c13a8faf0f8143b634590ec9f4b08e47d252a1902620cc2b982450cbd033e067841083af18ec1f141c983ae07227b6c44d1ed94a7e30b85b3102620cc86f83c70cb949ee14d8237110a49ec7a48308a53b16cc94dd0630b3545fe38a917ea1ab18fc30b859b0b66435294cc5ab03fd4a4e43a85f125252dce5b98914a52f0e741bb52958d6e16cc8f2485790ae197a3d6c7ad108d1f4622887d0a00b434c802902ea50b16a40ff510585320c34882527b9112221c42487bf196a026c16d810709fa0cf40f987370f0e05ca8f2c2e30daa1bba2c7c55d0b1d001e0a48006a3b3054c8ec50cd8bb643327aec52b1eb924362ae890c9e7b1c4479e4b398c322ce237cc5470df11fa61c687e8a34b0e0c8f250db82924692239c47321b543160a590c4a0ff0e6483f51178db6) (ReplayFast.packedGroup 6 0x46e6777856d1d752fc628b8bf8977b2ef400c8bf0a2cf3cec7f4514f9e6615347595131889615623c8c15101ca1e424c7c621131d3fc60a781ad1fe20baa88ec6510c5e4af499c5103803229da87fc63b07b5414e367930d20a64482875c6d9158117c618885f08fbb0a2c3ee9074a1d3290c7f48a74a19f08dc96c50a98db61c9a83ac62f24da19da831c63f0e5941862d48864a09f0404819c14924410dce1b9914ea0631b6c2f8437186e212fa813c6cf20c64c3280fcfcb108d3f362728fb38d7a1c127c4c40f1eb30e6c1bd4f4385164bf279ec3a72431383e28b8de58db221da6aec6cf0e4d353e0b2809107360e94208436d86da10426a5c46909ae12e269fc21f038a07f263dd053124d2dd61048b748f431de43d090a8983302540654b7f84c6492a5aec3a1008e014c076900c96a305746184b4d876a10ec1ed4b499e9e0d648754b398612000c02f47858c5a1e12598c0ff21711ec63d891570b3d06a614381a8948b158c98449e5843649da23cc0d908f126665cf904e919b18b497548c78c4240ca461c62b205122fe7bc809100a6104245ac6af1c1d22c601e91b8914b021c2f442958c4240cc0e68294914318b4339489d8b8a3402407c5ab19111e1622586768e7318b433892490ced1cc621d840e8d130c345a04631844a0cda2f9c63125d116e60ee82688aff17142c044fd8b662ba2279c09920e113161798f9887e30a6c1f844af8a4a4b92248c0ff20e90cf6373933c823b0cfc1ad41078d8e12ba00cc6d526520064083833d023a041c9948ad114524d54994811d020e00645688a2906ae34042d388891066401c522864d03fe2bbc2e28af50c3a4cd432f4467884a1982215c63f0cb90ade06e8fd0823b0a6c36a93290032041c08e8ae7067a221c52287150d5e156c65a924109ee2b4208ed3290032041c15b8635023a297c7a88ad106af1404550411d8d8e221c413810700324ca436a829b05c61ac48f286f10b4e13142bf81cb023a2b0a15bc10700324ca436a859b108e3ecc9788b5d1692229428b85c5206e2d3208ec4690f72209c08e82b6867b3ecc9788b50820f4d1c08384911439048e311861f1531041e00c850706ae006408385031529041e09186ad00321b5431d8f5108560a2c2488ac90ab6187c51c92f11112204c803934525320eac5658651067a10ec0838519154d0cf633a83db05cf169c88e41079472490438a829b0ab61ab436a92f1110e32d4083861f11124d1404d833d11161d044138faf0c9a22fc4618123268e006420d927b02e60b9c3c2846716fe16e42db86eb0a8a1d2c8b380d704ed124628180188857140c56643578d120c3c00c834f8a06294a181c6c71a020d642d38f8909010536329901e8247006428385030d120c3c52981231ea22a52091c6d50032140c564859b110e209c867853d2241006699486d505361c5409186590b36221c44287b90f7e209c39e830300320d3c17186b1252a4c0c8f282dd0de2169c2de85bb028e491c5988c7b0c6a1b1c680857f1eb230640e58357056e03fc85c814d01a610ac248845f1bca40c21a7c01926522b741a78019268e287a1a7d32900322b7400c8ac70246006414d86d50b36221c3df83030a0a29544638a971e7a3d4456a4309828e203a181c04f009a0b7a15ac4cf220643a200cc1230b36221439e8887104e2224419863f26521b5414d82b513321ce43568b390c32434c282830902de05b418184f709e6157c2b08019069e3d4426788b51162169c51987310cba197c376929b04fe4a321a7c5610abe156c46688d10e6606dc3c584fc803315842af855b113a228452691cb0e6600640db83590f161fb40d3834f1a7d0c2639c86ad02462ce414d86d5056a141430c859b110a1cf486989991e922224409888726521c5492083090be632d46a586cb13ca28f47a88a329a97118c230889d114229345288f3d09a6352c8e54739933208fc15a81230b36222499486d5053623ac4738d4f02de05b46ae8a5f1e7a2b9c7a88aa1148a186c1d8906d268a0c5c2af85610e713cf62cd8887104e222440986d505361c542ad86af21aa4a7486790df224232d407382e705ca0e34231805e9abb05b40b788e711d6166c44388270f7e1ee436a829b05c61ac494a91e505ba1bc457385a70b761b1c31a8d010afe2a840e5861b07620adc159814d211e0c0c43c87690abe3f326a7d329248229122aec6cb090212141aa855c93330ad4091859b110a1cf44438827111220cc409863f0daa0a6c38a89990d5a4d1c30c90d30a0a225444b8a11142e1b2c4f28a210c660d646808f4f0b4e076c32e86ed083613041ed90611035266615a81230b36222431f93290e2a28a411a861d25423d7c573816f02da06dc4cc884907620ecc5508d3d1565266699488e711d6157c2b08998856b048c2cd88850e7a22244198813110e18fc15a86d505361c549a886ad0c32434c6a78a53118a230436589e51592133c36485a706a635726a7d34714392666398878909fb069c6a74123933213f40914a0f8712448a27ec689268e1ab436a8a25204e29045668505153a3d44571855b0c3e13f24ccc1231332283c36a86ad0a0a1a241879347143e295454b8f5115aa156c30f8a3b09fb0a6c38a92f12482222427e8886941f0a6c3568505268e0ad4507828b0c5e2c8c36a81b7066e)))) (q (q (q (ReplayFast.packedGroup 6 0x2f54357856517b616ac4b5896f0e16366c6d98d6b1b0635446f780e3029e322c5f1861f184621f44098571071a22c40e68bb89917158c6458bd490d70c2c2b2880f17b61b442b18bd50d5e16ac2608d6b0dda21ac39e8c2317c6322e81c831b163207345b64c89901e0c944b689710e161a5c35285630ad21a3c64487030e0a2e9c11685db05160a4404881e702c20b2c6d08b6c99131a3c2fc872517c6158c38586a50ad2370c5fa828b051e2c640f3831305962db25fac56517b6158c5ea932f17c12e9e34b85630aca1a3c9968702973315942b4821f040124b64968d3a96bf010c2b48567014a042c01a480f901e291a5adc5650ad24d8a5abc78903452cde5308b2d95fa0c3c5474689965a300c3448ba69387341468b85891a1924b65fa8d34901f159440781f515e1203e2b28569040a360a385c70b1bf60c8c582870b0c02182c2b185f90aca24b459b83290ce6203c6478bdd05ee07d44488d5504d2270a59bc329125a17e438586010ce62d7a496c65916ae322c17b8b990ad2158c17e81e90d1e17e41918725125a0ca430585f904d22cdc5ad83131b152d6e13e8b3696af158c2b28b5b16be16a45ab4c8789ca2612620cd4919e632b485d8d14908b17e44224b3d967a374a59dcb3b1a852e961f38c54901f322c2b1856515e6203c6474ba18456182435185f90d1e0f8424280f31f312d165a283950726377a5a2d05b1bd92d061c483871bd92cf66f185891aed2cee69a85891a9926c64d88dfa96670fac6f94b058aca15a48af4a039b9215b46af49b19b0616246ed492d8ac6159464648739bf6373c2b68d6a8e17159449693750dfe158c3858ddd074e21cc1988558925b24b49ba82f72106182c2fc868f0e4a09a44d88dc29387322459e8ba49363158c582492d8e164dd42b185651bba0e9c43986ff12570cd42ac470ba6ea1bfc2fc868f0e162ccc49682ff05224054495492d8d2e180430486a30aca015402980591406104c25d89b12006270a385d3750bb621cc37f85650ad208bc10086010bf219dc5918c910e16159402a8971140624b48b181f5138635ec68284971ae91c2e9ba85630ace176c43986010f0a0d6c2fc867708a608bc3518f990e152cce2b18565074e4602495c725219921ce9ba85a705c2182c2b185f90d1e0bdc194832321061c941348b3b10e631f45e88b8f190a2ccc14b86b706260a52439d37505ee420c19582ff0dfe15942b4822f0402158c5a08c411b0635ac1d381f51bba2d5c49588729683158c5ea93750c1617e417b83290646420c5b682691ad6073458c4b3b8ac615946438ba126722cea4fbc22f0d2e158c2b2868f1bba27dc9b34b05968235aa439cb45125a073489e887316094dd62b285630bbe08bc99086010bf20ca433b537394562a3c1888afca60b231c9829104858b0b147b95371872210d29b7c3a926d54db61179320a6d708b439453698ac615a499e50158c0217e4197867696ef18042fc901496832cb45a08ba6965b2cb4189831116ed4d962b18565045e4d929b3c6010bf219da9b2c3a30bc90afe0f382bf04d94d8e1118200a6c3347c691824719354d7e10982171aad4d7630085f90ce54d6e34b868f0e094d6618c8336a6af0e94352868f059a05849ab4d719ae216246d25357808a182c2fc826d03ba03d4048535587ae0d6a9a9c5411ba50a362b18569008a089414681e69ae715942b384ad06f5324e6aa856d1ae526f618989bc98eb140463a4c8d992632325a0cc8d039a2d025ccc5630aca2e629a8c0df11614d3e01e821322452e665cc85a917414d366b58d9b048e32ca9a5cd6b1b660ab467c53478d2e1a8c352869d0d1e06040bd8470a54f158c2b292198112021c2f14c918aca159c90c4c8b8aca322a59bc5630aca2cda638c50f18e1322e64585b30b523242645c5630aca4a9c645465b8cb6366a12ec5630ad2097499ec22503cd2cf60e68b3ca67307346b5533587421212921c00d24854cbe2d58a44a65b1c141d48c6aa32f04448cb53298b5637ea993c6970ac6159434785df04461c141d485e2a2f745ec6bf5321874e1ca22ffc5ff0c0e19ca989c1490345403e1d2900ea6133bcc76482471c3949f62fb927ca6070c4c7be51a78c6a171c8d34f318a8214fc79852fd89ae1c022f0c5e11076219297cc5db0bba0242975ce4307e63caa96ecf331e5a0fb47234ffd8ca6016402983b51ff91fe61d687f89abb192c6ae52038b924b72633c045240531661cd84b3095a00c41bb4c4f989e145c28e8c66989f31642898c4ea5d3015402c84bea5cb10e41ee4c5d8c7643ba62dc2510165315e62b8c5d18b6316430f863f258d4b6606180c70c5e028a7cdc14720e10fde1cc8f9b08b20fdc309522f80b248ba308c6110bfe4c4a505c64914154a861888235253b193433e485d9fc63f5442e529587320dea7dfc6dd1f7d20462b286e706ea195419e86a90b4a044c408506b8ab64be2343c7150e3621f443a8687219d3f5e2ad861f1fae308a13cc279060d1ca62b285630bc919f6394867d0d0241aa33ec8470cfa1ca2949c6190e35282e1f881f5141609d2948c22903cd3efe3238fbea51b027c01a527ba5224c9c949871aa4ef1b2c0228043059d1cc61da873096eb013c5ba52218bbe3c72892c527224948661ce8378931f156c4c751e5838608f28e5c5270aa5) (ReplayFast.packedGroup 6 0x106c02385f90d1e1794421806b0e3a112c7ae8c87085a192c55d8ac3157e2b0430f92c680d7210c3518697097603e41f3845d156e2ae42888dd7195a01ac6f545e588f6159462a86a30d2e12ec2d8c54b0a5901ae06a803918a6012c1c3806b2506349c1958d0880d7057407c85630ad2081c048805700d626ac6b7828b03cd01ae0358207070e158c2b285e50dd2400c266413b8aca0f9c62a80470d2e1a8c2b185671a860fb41f98d451a920e7c447835b193a0efc01c80d5246e1d5c3b68c53027611ec6a38387152233fc25d84972506051c55e8207099a16c437487291a992a460648055021222e60c7899a82771a8c3478cdf090a423c2a38cff095214b2057cdcf027602bc6a188b90ac6159c1cb835b077e159462a80590192180430486a30d1e351420a8ff51a8e0e4454884850e9a14f47a08d1c952318242fc83e09173158c2b38d43072e2a42057cdcf0ac6159c45c839f111e0d6c1df80af20f2329a057c5630ace0e7c1ad856518aa10ec4ac83bf111e0324057817720f2458c26b85df13e632c245cc0c91b9e180430485652026182430080c90826158c6e788b90746011c34b856511762aac2f289f71222373c1d185630aca178c45d856706b618248a18ff8955708b41118d8d1aea09cc51a48b98192180430490770826376430085630bf2159455688b9155541de30086090bf2159462a84151fea419e338898522f904ee6e7813b1bce158c2b3839f06b60efc83c906696630504598507189ea12648385067911e32ca7aec6970ac61594347844b0a9a362e2ef8ddd0e0910c62b185650861349e1c392749523223c1ad8c9d077e41e2218c66f18d504ee1ae83851b9e362c09d843091ef1a8c2b185670d1e4cd41ad413b8c120d7430080c90836104c6e785630bf215942b38aab155a04ec1f0835b15220e8c1e58cb1117316a43388aae8277373c304835d0c02032420d8413070a036c02580f111ee2a9c82d813b0a063d7209dc13b11760d548e18207077e22e42b28aad0ac62aac351868f155210bc3ff874b1a4e336c242814b09ca349455893650b5634ba693c47b1a4e34b282dca91018e141481c8ab29a4f03c402383bf06aa10bc8e187ff040e1e5c3a5928302a633f4692805d230a213c7c182a30582347c6918d211a4e091482848f781e218241ae86010192104c45d86a30d1e4934682874d210240e455984850ac62aac3598dcf027622ec2b28aad0d2e180430486a3098205f425f8aa7154a140c36e8aa909ca1ce45589115155d10c630486010192106c20980db0096158c2b285671a3a416c6828cff15562ab445d874d11ee337c07e814119c20e841ad83bf211e42e43b782070b5a20046a684310cb2178a82dc0db083618242b185f90ace0f8464e835b012a0f2c05a83a10eba351c402853d085d362e304835d0c02032420d84131b16416c2818aa6a0b718241ae86010192106c2098f5c9b1718241ae86010192106c2098d8b1eba40562828aa69b170e1406d8d8a9ebb17e4347871d15653d0606d856518aa0f9c3af44718c0217e4338413b808e1a8c2b18567011a022c03b808502ca3d041ad40af8c16182405780470d2e1a8c352869d0aca15a4347805912b2266c09d8f5d08f611c2809cc5512b214ac20a475f885e1d7c3fe5003892e34627a0c55d1b931a8c3478355090a05748fb812c9b173d048e84d55911e379a4a7c6010ac617e42b285df26d619da447c5630ace0e7c9aa47c3885a1a5c351856518aa12fc4a787c3111d34d66f083ed1bad210e4218d35092612546864d359baa12646894d0580aa044447b4ce18d461a3c2424c8f87de0fcc6e94c8da0ee02ca645d13702e5322624b8b6097eb1a5c3518be380aa016425d49ff820a04d24e7c9cf13c2140c4ff4be180a6404a5eec161074a13c25edc5630aca31fa5eac1091fa52f462b1856523152f2e2a08a9697832b6c2818af886af419c1ab8adc97772b442838a94975f14d40a181a496bf014c5af4b6d8aca159c94a48f78ad2159c020928c8eb700ec12380b3211623dc007875b0e8d2c663c5876b24c526f610c91f892e30254059496f845e1bfc990496d81ca06924b5c04f041e1d1a12ec6a50d1e09741668d5a916302740604871849a4142435c2232641203e34b868f264e1c0a385c5ab0b522bca16fcce105bd17861718b20885b158c4078bd50e161a5c3478c8910d61c0c2d388b1085a40e418d8b1916da4c145d7442d901e3224435870b0d2e1a3c38189710c0217e45f1842d0cee17845dd844f122243322f0c6970d1e1c2c38185dd0e0a25b44b886010bf219dc4388bd10b4e15945ed890f12222f2c86685e10e7e2f02216c563101e322443588b106161a5c347870b0e061c141d486e90aca25ac4b78bdd0bc6081c4de8be1085a3f345e8442d9b3636cc6a88de701c6053c2168fa897c315945ed863d0ac62f5430f85a7083644a461149bd901e3224435832711631a5c347870b0e061c141d489710ac62f5430586a50bf21594392833717c605944de88b10bc526f630085f90cee03e4866486b9912158c4078bd50e16180430586a50bf21a3c435872517c62fd43398677264222c6114826905962c644de8b6c90d715944078bdb0ac62f545f085ab148a0c9c4078be1191218042fc865926ba19dc5ad9321040e08a4435830b0ac6)) (q (ReplayFast.packedGroup 6 0x36e48bb81e9006a02742578d2f0e1b2f3c66844af8d2e1a3c3838b4500d627cc32c8283179e332c6668cc70dd6219a141cd2d1a561f0c43340bb9b9e1a5c1d18ce10176022c0af89110e5102ee2b185671b9e0e8c1ad83bf19c201ac44790890342159414181510176016462a89590e9a0f9c257848d0e1a34ac5b08ac71a1e13d42588de08e1b0e442179017099102ee035828302a2158c2b38dcf07460d6c1df888f211202ec6e983910e1a081c11182291aea357c3fec04f0ff902ee14185630ace373c1d1835b077e3384035888f2112068434b86a30176200c3868d2b1a0a1d3425d8d0f092e15644db4803870e01440a88079040e08a4116874d1a46347c01e91aa81770a0c0358dcf19c2223c84480ba8e1b158c2b287290bc61ba432c8866817705ac1c3805100d605442b185671b9e0e8c1ad83bf111e011c2b285690e1a200c39485e30dd219646928055021202ec7fc4803840e08a43fe8d608e1b0e1c03581510ac6159c6e783a306b60efc40186590e1a10d2401c38702a2158c2b285df0dd213443dacc5321810a0e2b185671b9e0e8c1ad8ce100d6223c84481a10aca377c693874d1a5a1ed46ea8051070a0a0c2f18ddd040e08a46198d650ffb00f489147b580d606846e7856518aa2564257848d158e2d8427a8d13096237aa141c6591b9e338403581a1111e42241d185630ace0d6c693874d1a5a377c1df8609070a10d43fe880318921ed48e88ccd01d23ee47fc9249047e081c1418d909a4f377c029805913aa3ff46668dd507da15644d14d2590ce34ac6e98c899912343a68ec06b02a2373c1d18431190e15941768ca700a233ce1c3912299bf32546558c99194e2d7c29f8497015e326a643c0e301ba328a630cc5722461d1c4df80b50a7e32aa5a0cb411baa0e546ec4c5782a2050c6894c5197b645a46688ccd1982325465c8cc9072a054429f821501ba125c02f4c3780a2013c6ba4c359bc60f2c6584c3382a2053c6d54bdb807a00e464f4bcf809601ac6e78565034a1e243c78c4920ba0f9c62a8bcf1fe600f46b091d11abd2f3e1038bff13552e76968919c973703948c84b93996e33ac6768b3387da431a586c03b007a338a207c6010c123e040ce840e93ef34bc6f18d172592254e6f691991bb1203e68b83891a191f0e6968d2f0dd634923adca69003229fa32dc56517262e7438585b3173502be082830880d701ac0578d5084d70b1c841413b8cb637ea057cdcf008e04ec1d080af04d603e43ad86970d1e1c0c7b4805319a91d6e13591d719aa1a5c3518565030e05fc25f82ed88023152135c47b11ee011c30485f907c215a42b38cd500a6027401a86a30d4a05fc0bc811a815f0e8430086090aca02bc4a78b3309ae25642098187081d02be1d08bcf08f623dc0b280af0c161a942b185f90aca1a3c07c888f086225bc4a986e909ae1f0c4ac85e3101e081c11482cf04d61d6c0c3817f05d9254e35285630aca1a3c2ef922508760b3c9a58a4e85db34646c18db30c1617e413586a50d1e0b3c1768ddb269a4d2c24c8b0c85db0b5c0a28cf3195a364c6b382ad01fe0bb49a847c38bf210ec866805500a6015c65c8cc719860b5c4a9413b9b9e02bc09d85670ac61a3c3e183a306b610c444780f90d2e182c2fc856513ee1c142ef9225087609ac9a68a1893ef158c2b383a306b608bc9b282f71b911f0e2b1856707460d6c02386970aca1a3c4a787051bba27dc7fe88ba827704ec3e14b9d8aca2e745c94aab97b62b6a09dc9851b9e02bc2b185f90aca159c1cf888f06b604ec95d854b18aa495466a817f108630cc61a9329186d04ee6e7839f01f21a5c351813b08ba33542018401096a15946e78959073e03e422e8bcf130a1804304841902fe210c5558c5115b6140c6304aab9b9e0e7c5e7841b0ac6315c6f785311bed04ee1cf86a30d1e12140ae80470c0217e43398c9d19a902be02386010d46158c2fc85670d1e0f9c057839f01f20d6c555848502ba04ec66a8053190e11742458672990f2614225917c827702bc66a839f07ce158c2b3835b1eba061c0bf813a8eb732dc64a8cc7198a33040a59263055a037c820875a955702bc02383e7073e11ec07c854d08ba337c4b78165190e4be402a805300ae32e465b8cc71556330a643c0af0aca0f9c62a86970d46475c6438cd499bf18042fc832d0ce53276029848a990f061c0bf84be815f011c30486a30d4a17e42b48567015e11ec47b83e119aa014c04e817f02f24152599c5f908f623dc30483e11f023352057c6970ac6159434780af0f86253c3828ddd066a4d9a3e1c6010bf2419a057c56507ce31541d180ae82771f0c6fb40af990e33446f18dd9030e2cca035cdcf015e01ac09d4c8f8c2e4b1a643c6970d1e11c438089f280d7373c035856507ce315464781891a6922865248019149516c645788e50032229a035cdcf00d60e7c2b1856706b6223c45085b095570b5c6144a9182821242450c0f907ce1a8c34784850a9a1174300860b0d4a158c2fc85690d1e0c9c195832d114209b416692910bcb368445145b1808e03249a3406b9b9e223c064804700d601540848177133501ae6e7847b0ac6159c1cf835b077e223c2b283e718aa1a5c35184bb00d61d5c91b8ca707e616c4656406b9b9e11ec2b283e718aa1a8c34b84bb0ac6159c1cf835b111e) (ReplayFast.packedGroup 6 0x3042b186970aca1a3c01c81f11b1516362b18567073e0d6c2fc856518aa4aec51d41f18b4e01ac0a88dcf073e158c2b3835b0bf21594347844b08761c7462a8c370a7e29b456a8aa915ba2b5c36f86470c3e1acc2b8882f106e1634432858b03e20e1c02f43a3889e4a9a0f5c0c10ac6159c6e7808d073e0d6c05d806b0aca15a42d6808701f603bc401820103d60e8a2d6c5ad0aca15a410245ad8b5a0304351868f1b9e02341cf84850ac6159c1ad80bb00d61a5c2b281eb1962328c1d187c3072a014c06482ed0e0e337c7cc82f900b907ae6b7806b0176321c06081510ac6159c6e7808d073e0d6c1df86a30d1e121402385650ad200e4468916312b22d0461b8747110626fc11f80b5246e024c04b870d1fa604a408581eb26c11c362b1856900f2014c0f38c508b5b030405d85630aca2e643fe805500b22fd446b88d3117a270c4a984970b5a1c3465347fd97320304351868f1b9e02341cf84850ac6159c1ad80bb00d6011c34b87fd0e1a1f0c98b87068e1b2e6403580c102a2158c2b38dcf011a0e7c1ad83bf0d461a3c24280bb0aca00e406e88d122c625645a08c370e8e220c4df823f016a48dc9b4809718a22d7c697853f0e19234603580dd02a2373c0238283012602d44df878b117314fc0d248038ac6159407d844f089a365c29f894a8ffb1a8c2b18569040e26ac2ae81e88f8732c429f89f3089646323dac5630bf2159421d92bb12951d4e2b18567073e0d6c2b280510096234446a8cc919a216a462a843b11b50e8e2b1856519623254650853f04e628f451f8a3b0b52112c520421d93aa112c46540c18ac6159c6e7808d073e0d6c1df86a30d1e121405d806b195603741d18753189203042188d91043a333406e8b5b1af609cc60c421d811a373c1cf80c10d461a3c24285630ace0d6c1df80bb195601ac06e83a3137e1e2c02980ef043a04fc6198287845e3fe210ecf9d00d50306351868f1b9e02341cf84850ac6159c1ad83bf017632ac03580dd074626fc06080391bda08745a090591af60a1c4b543a3816a48dc04b8ccd16be34b2143ccab0c1617e42b28cf118660b048c2826f1b7635941268a22843b023405d8cab01822d046f68dd500a201ac06e80390ac6159c6e7839f06b60efc351868f090a011c02b8287199a03bc5af8b991a5a364404b8219016a31843ab805d043a1572143c0dd007215942b492370eae080410ec207044230cc8fc40c18ac6159c6e7839f06b60efc2b28c5505da0f9c83c8ccc811b02ec03581a10c1217e41f080c1011a32ac1e585591795023603580c11b9e158c2b385f9017618241f0835b070242240a8808d0f6a1322046c06b02a203046e785630ace17e405d860907c20d6c1cb83a30702023c04688f72112159410e8dd9186a2a6c1b190c6843b17e430483e10d2e1a3c10e821b042a0a1c3e1870707962f4454f47c38aca15a48c2820113550a1e64f91851949087624682872112158c2b4821d00722f6c8c281e9194a0a8c37591d8850f47fc8b4421d82a203948448ff3102a134484481a10ab245ba060cdcf0ac6159c2fc80bb0c120f841ad839707460e0403d88f700d642240238ddf1952378c6e981510072037402880c1050e017c24b8493043a343c45c8de0850f086c10a8da7230a358210ec4970926343c093c1991bc103060858109191234aa05dc06b1b9e011c351868f111e02ec06980e501c62e6c6c78053013a3f4c0608485111e378c0298047013a3f4c903888f0d2e1a3c0938355050e2e8438389f28183338411681271ff102ee351868f090a02ec6e7888f00d60304682874d23120efc10e44af892e132210ecbf500b2015c2b1856511ae234c45e9059167a254c2d585a910cd03063e18dcf111e02ec5a2806b211203048c284af19e20174096828713ee1ba410e870d1a5d08766e7888f168a01ac10e89e718a613446898d65009a00f410a874a8e1b15946968d1f19fa00f410a804d00be123424b89591a5112be2fc80c1230a1a8c3048dcf111e02ec5a2806b2112011c30084af0cea08ac079870d0ffa054462b8ddf00aa0a0c7cc855d013a0e5c66684131baa0fb482d8aa68ffb18042fc8dcf111e19d4079822b230a01ac5e7880313561ff4029920706aa3e623feccc10ffa330a401c22b17fd1c3611585650ad234bc6968d1f02a208543fe82011a4112be06091851b9e223c05d8b4500d642242b28569095e34bc6968d1f13e6054401e821505f20804690804f224512be06091851b9e223c05d806b2112087417b89f2850701545ea421d9b9e223c5a2806b008e15a42b38ded1006054402a8109179e00d404e8cd08183373c44780bb168a01ac84480470d2e158c2b285690ace1a3c3838c331a4603044fb89f300aa04246978035013a33445ce8bcf18be365c10e917a818301ac6198dcf111e2d1430086a50ac617e42b4868f0cb219d462f82cb0182098c04e92b1077e0a0c257870c9a4701ac34b80bb0d1e1c1c3e18dcf111e422402e812d050e27de4fb9186850f00a444780470c02182c2b185f90ad219d414380c118be454c1aa90f093ef27cc40142878052009430085f90cea454c07982870121200e0358dcf0aca345c4fb8b61091a25623e1cdcf111e02ec5a2806b2112011c35185630ad2159c347808d011601dc042813f06b615742428127077e))) (q (q (ReplayFast.packedGroup 6 0x17e400280070cea27cc6f141279bce02342fc84e50c020014003867502762b62003c08d1b9e001c37f9364800f01246e7808d0742158c2b282bf0bbe178c26b820704522564093806b05a205240d680070f160e143b5825c824f0b446d38d611632049a15fc00526cd09761688d5f24c63692093c04900d60446168814903590126002806b01ca038c6c740059b9e023423d88f70742011c30485f9024e0f8407d8431000a33dc0888ceb0092086c1078ce7241e3392088c1271b9e023423d8005192e17e447b860907c20efc2b28c5505da0f9c83c8cb6809301ac0028dcf011a11ec0248ce7029e049c64b80dd00720e842fc88f70c120f842188cf7057e0144507404980d6049c6e7808d08f6001464b80dd00720e842fc88f70c120f842188cf701f60efc0238b5d201a32dc02a804900b248dc66c8ceb0eae050c84d4005857e373c04683a10bf211ec47b8609024e0f84218806b0d4a1594347800501ba035c6588c9505da2e645ae8ca7194209741678ca50b12327c1568b8d0896139432d4005800a01ac0a482bf22e5001615f85f91b9e023423d88f70c12049c1f085650ea610bc0028ca70f6a3152002c753085e104c03581491b9e02341d085f908f623dc304812707c210c41df80470dbe48dc05a8093000a003485c87c321961f7c02a8d731fa6044469447df8aca203c1768cb88f8702346e785650fbe0bb43e18d288fbf33247fa8cce8f87159417681931bad1d4e6e7808d074217e423d88f70c12049c1f08431077e01ac0238cb10dbe48dc6978cd100a6064c8cb84919be6432c68b442f80a201ac0a4803b0bf2373c046847b11ee182409383e101f60efc1d080470712104c598874721721dac0068125016a0a8c64c8d5b00aa327c80692631949104e2fc8dcf011a11ec47b8609024e0f8407d83a1008e086c1078413194a483c65044139b9e02341d085f908f623dc304812707c210c41df806b017208fc9b48b9913550afe6e7808d074217e423d88f70c12049c1f0843100d6068402385650a6a104c02982ed17322d7412e89ab057e064c8cb8df31bae0e2462042bf9b9e02341d085f908f623dc304812707c210c42098b9916ba09744d5856505da30dc168806b0292373c04683a10bf211ec47b8609024e0f842188dfb196634c46ed80dd057d104e03582d1024e373c046847b11ee0efc2488ff5085e104c64a8cbb0dbf037485b90412435104e6e785f9011a11ec47b8609024e0f841d0843100d61d4c168814901f60efc02380d7082601540ad899b012203f4103811f21721dbc3ac923719620e24653449180d614d46fb442f85a2373c04683a10bf211ec47b8609024e0f8421880fb00d6011c7fa818f082632546688cc919720e2485d821b041e331c9078cc288270b446e7808d074217e423d88f70c12049c1f08431077e01ac06b8413246e1d5c3b6908f1a31104e8b48cb1194e32641c48b31041e2e6465042d19b9e023423d8cf8824f049c36f806a857f0e2405d4127857e2dfc6e7888f011a11ec47b83bf00d6011c35186a505a203945cd8ced1a56014c04e90b71fa61dcc08d87df0a1213d409342d1857e2dfc6e7888f011a11ec47b83bf00d60b446768cdb082632dc2488767189220143c481a500da10bc7a083ed19d512466e7808d08f615948e8905d174a33aa209c5690ac6317c6e7808d08f60b44671888f19da0afc5bf8b0d074201ac02386a30d4a014c04e8b9916ba3f4c6728ce70236013c104814f1ae633ac1c292c085a3373c035804705a2014c04e8fd301fa436a168c2bf16fe03cc2b4856318be373c447808d074201ac02382d1201a1ff4248858d19fa15a42b18c5f1b9e023423d80f3008e0e8480682bf16fe45b44478d2b0d4a1a3c16786010c1215940ad8d730122104c116821f1a4234a469783ed16f9163608090da892301ac0a48dcf011a0e846638cbb1996330465c82131ae63324028838501750b46035814900aa01643e1920b1b9e023423d88f7077e01ac6868cb9070a2cca15fc0f30ad2158c62f8dcf111e02341d0847b00d6011c30086090d4a1a3c16882bf0b1a2d748068b9b00aa016420984910f861ff46868cb91a06342c1f682b1126d1ff6905806a8f8701ac5cd920b1a1d1246304860100b2104c02a806b0292373c046847b0d1e1a94168856526a61f0c6b08db71a1e0ac4248894506c624da3e1c54100d51636035858d0dbf150436f470d870a3fca36fcd551b9d16b61c48ff28b1b373c04682bf00d605242b4856318be11ec6d0812507471dac3c581a6857f373c046847b0ad2158c62f8b0d01e6223c1d0806b008e33b42a080e5057e01540ad8d73201a02446758ce7040e01441c2814f22450afe0358dcf011a11ec4478ced01ca15042b4856318be338c66c82bf1b42339c5cc821319ca0b5c7f842bf80d6050c6e7808d08f6223c676854101e623dc1df83a1008e2d74806805919d60e145c9421d8ac615a46b78c5f135507c630585630bf215a46ab82bf112107ae3a389bf243503065828c368177040485c408d8d461a3c6e7808d073e12142b1856706b602ec03580c103d62d6c1d181f10a7e08742c687291f324d6a2c6cdcf073e01ac29f8ca1009e10c4651820b190e05441148bdb1a3a448c64a838704e6163465341f180d602ec0468dcf073e07ac2188c8716b6) (ReplayFast.packedGroup 6 0x1224240812d074a131215fc2bf05a300141a386a30d1e122215fc049081e0afc2fc8609000a0d1c06982d100520f6c06142d182ba1a942b185690d1e07c409682d118be0ccc16542bf881e012415f81f1066a0b465d18cc501b6363a15fd185081e0124069860b00520cc419a886c83e301042b4856717c10126659804901be0354662801d030a34e2024c2bf03e201245b6801d0aca02ec1688b99066a33fc6a38b3b1a86125c55e42d1857e02ec0f8804916da32cc06a801d0d2e1594347870717320b4424884131a26345c68489c30861124634b868f0e0e34ec2b28d471a9a2cec218c6eb17ad104e5cc869701761a3c383804916da15948b08bd7178e416424b8843030e3322168cb99065a24b2024c6970d46012425d42bf85a232ca0f8ccb301c2379c15f8cb301be035406983a5081e05940f88cc500a607dc209845d086210bc00d80d088631a5c35190a3030e12fa217c6010bf24be43394413800a07c465980df01aa33140fb8d8d1a0e0f9c2018d9309320f343f741f1881e0afc65980d503e207dc66a41f1866a104c05d8b99138607c42178cd11992162466141f197321a942b18045008649dc21881f11ae224f41998ce888631a9493b8043008a35fc5048daf05ae24ba209c0bb074a1a942b1856517320cd4209842f008a010c4f5927712be250c5048005068e15b464989a905ae340a217c053017605941d286970d461a3c5878703214612fc64e8403213d104e00285630aca32e46688cc3198e0b5c4b08bd312be15b458782251981103e00e8d50857f32cc06f80d501c2007400283470c1217e42b2825d057e0b442a68b6d0a8e33fc69c8d431a9202ec5cc8499079a2cec1f18c0a85a303846f342bf9bce1a5c351854d0a8e32f40fb84be850718242fc83e284bb00141a386a30d1e1202024c39922c5007603480d3000a037406b8049003a463c64a80bb173232c465081f7194e0cec2c4825d19320a0c64d8105057e0da4859916a857f07dc6538005068e182424c8497195a32ac2018547074a46a2141c00503ee329c19d8b5f0326325c6568499244e216212ec0dd003a035c0cb8c94803b0124072801d173622c40298b991b6e35dc14182bf032e097215fc5690ac6317c6b0874d19da465411f924a84bb039400e8049000a15a42b18c5f1ac209742b68de31736014c020809d1fa6034c35186a5023608b402086970d4615942b3840f033a488c7bc816109710a0e072801d0ad201242b18c5f1ac22e6c5cc8d7700a6010404e8fd301fa22c403287930f321dbc1418d0f0aee0b5c1948da6850736dc020828319da0ac4090425d80920ca400e80e500922e6c5cc8d77116236dc2b4856318be358403280670d4a15943478da705960aa45c891b30f2a1f1c17581f5168501ae032806900d5007606b801d19a907de2008126803b00743478005068e014c3a686a3091107c6002834714061624649401d813a034c00e80d0824f15942b39252803b007402480bb024e065c68b4127803a049c0cb8cfc824f15a4024856318be02ec00e84030802049c5cc8197000a158c2b28d03138615b409dc4f518d9049e0cb8d1481770e9c218401d8092027402980411fa603f45cc806500d2034c00280d107ce100c200801d1afa35d419d849900d701ac09a401d8d461a94097811b01fa012403280d3017645ac099884305ae00741158dad0932369205dc04900d21dec3ba87f30f1202ec6eb81118a6a069a05dc12f000a0cec1b291c90932210c6f983a5086102e619d8364811b07dc099406b8ef61fcc1b2404981c6366a003c3a3216d00166e7806b000a001c643888f0091001e0358dcf011a11ec08888f7000e0b4400283bf0a6a02ec0938cb30dbe02e41038219043608540f88d88817704441688dcf011a11ec47b83bf00d602ec36f8cad1fea329a05dc06b1b9e023423d811101761ddc2fc88f70c120f8416883bf0aca1f0c09d80ff211e1dbc8b58759091a48dc4ac8ca68277373c04683a10276375c6b98d1482773fd4686818f1a51049e03580070a6a373c046847b022202ec47b82d1029200ec1df80510e8e0e2465986df017302e43ab876d211e37dc68c818f1a6102e60358dcf011a11ec47b83bf05a2001c65986df0a6a00142b18569246e02e411f812725224d32093cd2f19a2064c6f941119b9e223c003806b0a82379a05dcdcf011a0b44035876b216e001c23d88f7077e02ec8478111111e049c68285411a1d049e003806b0a8234aa088c00700d6326c64c8535031e32b2003c06b05a2052401d80051b9e023423d88f7077e001c4478c87024e04ec088878b0f1a02ec65189bd194d04460358dcf000e223c0028c87022104ee09380071b9e023423d88f70aca31544ac843b0872135c555412780d6373c003888f000a321c1688149024e04ec0d5806b1b9e023423d8005190e0b440a488f7077e1dac05d8125194a0a8c1569083193d04ee0358dcf011a11ec003888f000a321c168814911ee0efc65880bb0355049e046800712de37ea05dc9bf0ed6490c05a40078bf2001c0248dcf011a11ec47b860907c204ec15f812704ba01441c280ba857f00142b28569040e08046b740bb80d60b440a480bb166234bc6828d16824f049c30085f9000a001c33a89f284bb0b446e7808d074201ac6ec8ff51ae6124209dc1270c02)) (q (ReplayFast.packedGroup 6 0x1b2c355858504aa010c0208045008e120c36084c10bd64a4c18585f10b7a26544a48611185e452c48445bd8d8e1af482985bd131517c602080470fba4b9437545eb84aa21ec43a88271e7617ac36791210fbe4c322f5c2550c7e26ec49389d28b0b1414460425584aa17ac28289d084ab161444c88cd112a17c412a8989185e21d479d8fe912b9095603f807d0102020c98182330c9a17ac388807f00fa02040418c231fae21f44098255078a3d147be4255984621d479d8fe910fa1eac2f582330c4609540e6892e8be323342c287fd0be223ca3fec8cd0bd61614311864d0ffa240c4bb82330cf91ff62c287fd0d66280445548cd847e233402386c90ff923360208045119a0c2c42848cd919a226432685eb0c461eb436786d90db625544b28043008e46ba466c6b30d6a26222f5c9131202241c2f589330b0a262c30f8919200a25ca2f5c5eb173e23fa2f5c8fd0bd6187c4c48041008e233403f807d0102020c2c28b9f1242269481085190e5a22147a4902f12ed23f647e8b9f1276140c49c48fd8082011435a88fd1236221439e871b06164afc4cc48fd8e321b3c47e49178ca2480a483c901008a264c4a38f4f13de187c492900512f923f647e8073133524064898045008e241c47e90b50ff923fe47f850312011ff648b830b0632261c3fe88f312d708dc94e49178086010402288510592245c47c49079226010c02289070632258c164891785ee25aa489c045122624944c98f4f13de1acc500897c922716144ce85f19242245c48986b30be12676312864d046622ac33ec3110cf9266e4ca8b9f11a126262c2893c8aff18a42bf491b8082011c97888471232192c466891a8aff0114023857e91fb18b431788fc92d70104022896b0032261c47d885112f9261e18c88fa92d701040228af312120c644284961a62224ba4afc889106610aa4a9c6cb1f25254648585f3120517c636d85f08cbf18fc32f494b8c562e5a2bac043008a15d24a2c1ef122915f602389f50afa28124a1c04d166124de37185c90e0124b649689b50a2626ca496c5170a3a271247bc6bd20491d66021804708d2134c24347538d9e010c02384830d8213044c386ed18f626222dec07f00fa010c020803700420114023808101063d3c24183dd173e1b0420d8547087217a44f789b906ee1d64710914f1e72397c7928f2d029203742de91a48dd71bac3a942b385c60a5c15948db8a32357246ac8d1008a3d3c0208047119a140c4e885b3139123468aa8adb140e140c4e948b180fe010c0238083090643842444585808a011c36386290b09210e42183e28aeb0c6c2ba488f8ab632fa441c043008e21de345869909111aee35d8fb090870ed422e480f92ee17cc4bf480392ba17cc4b347fd8c3e189448147eb92ce25341718a068fc7136c2a947df937214744e447dd930e14744c447c38ab63f6c3d382528f6b254449d851312711d664fd852113491d4e4d9852113411bae375851d0a3626ba375c9c10a3e2672360c043008e134c24145f38d8217ca36fc0ed25ed196e077865a823b0e5c08e467581a200b401580a701523e5496a83788cb70e6420084588b3347048d08599139515de01c804b22f11316824907d237512fe06d92328923050c8b8443196aa068a209c47508fa1aa2207d10315f10afe54681f18a062a020d4ca8103522a0c3618503151906a654781a90d7a2a2a0d4c6cb14961aac36386c3150a2a3415f8a7f03522a240f881f78b6618fc30f86cf03ee21da0d4c1b70352337453e41a9836e0afc53f86c7150a1b0c546861f0d9e1b2c52588af0d561a2c3258c450a42222444391fb1026209c1858313142a18bc14587dd066e112c228845305c206a49a086f10dde37447cc908d0982169c543848323c6155a15fc4d3224907de44491fb204e204c88f41f18a3a2a02032ca7d26762a02024cd19000a0d1c351868f081e0afc024854d09010126209840f0092034c00283470d461a942b185690d1e01947b9802904ba05940f89291091204b419382ca83e3104c34b868f0e0601240328fb903e2131420782bf08264a2c12e81f70862049c7fa883513e510c620786970d46062425f41f78d2e1a3c38191d683e30cb4207406588260afc2078049008200141a386a30d4a158c2b4868f04ba0e940b2848900ca317c1318c69059600940964065800a0d1c34786a30912103c069825d02ca0afc209804900820194300860b0bf210c48eb848d03e204d43bb87e5092207dc917832704d208a433989f3098b365c06c8cd089230afc2078069000a1a5c35184bf030e14ac262918306760efc1a441f1a3ae05941d286a320721a5c35285650d1e03f408281f1025a0c64165935703ba3dc402c89cf25d21ca4262817d1a5e16246904431800a0d1c34786a30912103c12e816508260afc024806500d2019c35286e909ae2db421884c50676124407e812d05460c64165935723120efc1a487eb0f9a0bc46c480d9198d124626286e908261a5c34784910e0513166c680d919911246209840f057e01940348067000a1804304860b0bf20cec0c48327083209a48c19083077e0a8c1a487eb0fc61f343ba82f1026a12646d64431830a103a209c40f082600141a386a30c1617e43478331066a09a48c284888827103c0b182bf0092034c00283470d461a3c7b980230052) (ReplayFast.packedGroup 6 0x22fa0a6c01b02991cde00d873689b3006c26c48b980363db23e8c01b0fa122d600d92609167006c80648b180363d9a455c01b2279227e00d90d888df006c2374899803637c244ac01b18d1218600d8860907b006c41e489380362c3a427c01b109d122e00d848a9107006c7f2481b8036206a25ec01b097921f600d8f8290d3006c7bc4035803600d2048c01b0121215e0fa88568f574d0c3d5886890af3efc42acfd5188920ee8cd8724901f006c1d2900a90070514099479187221e423fec28b22391c36028870c8b332e642cc4491820a12423f7c0dd175d1fae01e8b748e271c4c86747b78ca61eda25fc04b097d0f960a083e48fc304046e640b9870602e23efc20924691f7606a8c1885971b2c16542cd8d960b32360c4690d811f0e36588b48f83181498c47b7876a444a14ac6b705291ed635791148f571ac43f047a98d5e43923d3c6cf25351be61d386f88eb300fc8d244738d2211ca3a9d1d50a764b422bcc6cb0af11c36072870c8e7b0f2413a45ed8e7a3d2414c90d30bda0c1238fc01b06b211b425e881b017a0f8a118d30d0462437a375c46909ae0c7a360c05900aa135c37284ba8d5714f47554685837e1312167c6cb059d18460a888b88be7172c4ab45f180363da22f5c01b1e7916f624c8b6083d700e40f5458d81ae16322cec0d717390d963b287f3019a00441b2457f82960ab4175434d86760e0c1a6457d84e2120a2bac0dd01ca38721efd28b0186099405143c588d21b944a043338b1620ec1fa432f80361a643809257045e3e7a18fc6bd090909d606e921a84a70e2c1c98f208497092c63a8c848497141c56f42478dca1af497e423d805a00c40ba40a581de424a041c38d06910206052817480ff051c09a407d80360244806822d0e0501ce00d80fb1ece40343814045803601544c040438bee181c137404183fe2c7c1f8401b803623ba01bc237141500860fa8fbe803f18843e1401b803e006c2c2802111c1006e44a859d003600dc0218045003e01041198621039a01fc11e4045928e09f447a4043806e227c03e801b01020a4c02180451d76395c15682b11dd20c8c77640418be6233a010c0810036020c00f85f30dd217a436780370b3a0084021804500e6010413d827d0b7a254447d88f50d5e16cc023929b05520aac728407380362362020c01f0be643544674037803e006c2ce864d0042010c022831b205a0b2417080370d9e01044b1880311f21abc30b85b304fa215a020c01b0b3a008400c897d11f63f044074037803e15d4470401b803600dc18f401b803601cc0218041118601fc12582471c32380412982ad06463852129c59d0c9a2584498424b80e6006c03f88c30b3a08cc02080451c1a092c44f823d8be6167432688cf115608f414c8685008e1ae436687b6847b1674455930711c101fe020804516b1006e00d8037806e0c2c00f871f118601fc0408253060208f2129c043008a0aa41558e52847b010c0228ebd0562396201bc01f118601fc03e808101063df200fc02111d1006e2ce80730466196401085eb0036007c2be89f50afe00dc4fe4047853241b201bc021140e1b3c4a6864d12ce1fac14b87c0803f008400d85eb129a224c2ce80730466010c0208037008a073412987a910463d14463838f003e3aec7298e0d065e0ccc75e8e950296086c15b401f808a3b0200dc59d0c9a01cc11985eb0be6008400d893d101e441414c87d520da3ebc36786d704ea27c44a289ea80371c442ce864d00e608cc2f58041008a011c310801b0be2227c0e687c31c1a0f14762401b803e006c039823f0e22167432682330bd618ac11e8717113e18840208045008e07343e18ebb1ad60eac8a083de8be31674119864d126625cc12986850f4d17ae461831f8b3a01cc119864d0042259c88b897e80e70084039872300820114428890a80e7008418f890b0c5e17ac0398a068bd700844bf86cf06161674010906d05320c644a6431f863a0c7c315830b0b3a193447a88fb046e0a6442d906d0faa1b3c36b8faf12122dcc482431f86161674326831f11f608dc88b88f88b7b0c7495e459d80fe01f404080831b45161635c903a84ab0c3c4b5402184aa0084282850713890956459802104aa18fc32c807f00fa010c0208045008e02040418f4f07ba106c22e8585125a46bc45885e90d561b2c3da859d11a223542d990208b3b186402180450cba3984766885505621cf4949458580fa020c12a86590042011c02083dd08ba0f9c0228f4f0086120c260807f0102161435e84f10bd212342ce8f391e4e3dec3f78f2e8b3b01147a7802104aa01fc03e80810106234446a905320411616023804107ba106c01082550c32010c45891af0b3a10ac2d385848b3b09544298f3b1bca26d428189b28b0b011c010807d04aa1964020808307ba11741da83e30bee0f9c0228f4f110616f42c285a90bd616747bd84011c163b0c9228e308b7b095432c807d0b0a16a42b685eb0b3a3dec2de45eb93be140c4e645bd808e3c922c2c9db0a062722010c2550cb2010c0208037004201140238081010616142de8759090627e42f885eb1e9e0f742f4841b0872151c8a783771e723b2c7108e5f1e4a0524796821501ba46922f5c043008e120c26085850b7a1d642f889f904aa18fc02289950d5a1d4c82985a72512262a2dec6c70d7a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65c7528e7f1c5604240aa847b1d4204f424689bc937706044dd8eb2937b0fb48e890c9017126ee29b8eb09373038439d874b18921d5c909841f016926d612f92b8936726cc4da821904163b524dac9b31d9e083c77349b3841a086c10b8ed0935f07047d149a9a5623dcc31980a2881f103c54649a5829e4d3a4d0c21b25bd267690a82ea933716cc982400f84e6003a4ccce3707da3bc24cad2dd07de0fac72049938426085c75d498b80322bda4c4caad03fe28d24c3c513156d260653d897f8a0a2a024bec2f71f9925de1a8803492e724bc54349678a0228ca4b2ca7712c7140c5354961857a30f24aec4db1fb125460b180f90bd519f611a867c929b18fc4a049498c4a4a824a0c2350622445a497cfef1fd1234602988d0903b1424410881d0fce1e041a4801102e507960e181e4925b0e4405749138d261a9c24047f58af6497c8e3475d87ae03d41cf815d04e24a2c8c48091005a077c5fd471781ea0e7c90f46f382a230e235cc7f50eb9162e07f916a860b022c98a42a1838e08020abcf53063645540ab8cef09ca1ae415084730e120c7c1988db90ab200c45fd41579292055c56f83050b0b2ae428e8ac6860b055c541815715be3d4c18d894b0b0a1bcc50f8f53061608d41829009111a28ec4898a6c82af45540ab8f530616252c2c2858b0e2e24b42808941163a2c044a68b148e2f162c38b850115023d4c18d830b129624bc804888d20c62b3238bc58b0a022b4a0abc9491ea60c2c4a585850e2e055c4a2cad30a1e2b1238bc7170a26145c5944717965e143c59541578a26145c6278157266e2f0a017c02f0259121e92b84868daf1b6c36b86d917891bf62a18e8e852f0a6414b46f38532251235cc6b909ca32ba150cf5322aa33bc868803108e60c6c1a3800512961ae438b82a112a21bcc37186fd025a429a2c5cf5306360c2c4a585850b1522fe06788be92af03b404849558af643ca4a2c30b1492242c5258a61266e28422c5c58b161625145b749499ea60c6c35c87170dca25241df8469048e243c17f8955235e33bc4a8495589ae11a4372805d23d2352c25d852b192125461a390d1000a1eea4a4c9492236162c26d9124929b08dc88b49499ea60c6c4a4915516dd25267a9831b0616252c2c29155161625164a28b78852f0a5c5d5494780ae088c048494596f618fc9888b64928318fc3268b02927b3e3c215443f888a10fc048493b9276144c28b8b8092772e1c28e8b8292732e3c5c5850f170924ce28e851f154924c68588f328adb09342b68a208f63022404782928e031b946a545f7a28e2d6477b459f8dca4bbc380458b8f6222142c585851e92441450b458b8b160a5c5d4458b8b0a2c6c3d8859f0bee22244098a870b1633bc5f445f792962faa2cfccef17d21b8c3d888870f7e22244098f3b0d7224f4463830b0b4e1c9463785f705c2167c0f78bef17520b6e36d82da8f6324c4499893912762fbc2c282a30caa1ec437186b905320c348828f61127a309249dc93917de24e46158939129630b44988939127616a4982493b99de309249cc9331262252c2c2893905320c348828f611276305c30e89411fc630524a0c2a30d721b8c32a8da90f62304a49dd1051ec20c3414c82a31296161435c893b1822144c8008aeb0dc619543d88c1f127b18846d447b18dc61ec249dc30d0c7e4c4449d493997ce252c49c86db12772edc5d9851320c524e64a58fc717d524ce4998c0518362ed436d933b181924ce4988939061a24cc604894b180e18fc9888bb09267252c4998aa28f63171c3d8493997ca2fbc4a589338c96146483187270db62eda498c585142d0a860188033054124be11a91051f6e2d9a496c501165d22ae35a830f206119ee0d781b3119d079e14e81e6837706ec0dc88ab119e13b42a6867a915706ec0dc88ab119e114489f49278d5212041a380048b1716a4463448f8da63f14413902b0b16123c37649258d5e208c41385730dde072c17082ca844307f411082230e05223e14c888e9243135c2698ada923708ac113826692330b2c14e81fc921b03fc6e644af828e0e1c25747a18a7e05443f445ed861e17b2065c63f124e4a7c444408d820a05ca007c20b0f421d8c065800d001e0232484c105092a04d2440c0d525a21f72395c6db0dca135c4878469048e0b842d382dd025e2432315c51311161cac289888b20c6140c31586db14e51f5e1cc840124b51cb6252852c8c57222c289872d12121f5c315888b0a26192c395882b0db22202484c62b0a26222c800882b17b11f5e3158513111640fc281891917bd18ae315871d0d96252c289888b207e1f5c7ad89088e8b1b8c2e687449233144c445882a91032f244408bbe92271934854490b8636296a484ca2714ba44145454907888e42f2482c0a30189240e1d3845e8b2b16547b84901836606bc04843b784fa4ab21a2c3b7068923fe25e834491fb0b5c24848fb8dca136c4bd48f983b21c7c24048f585f23e62432c0f508b106d61cf8458836306c40da809090ab215443248f381e60a4a477c1b711d314a42a948e18a4e0f1246cc1b70ab1226617f82fd113222e42ac48d58dfe0cda3fbc2ab218910be36e83630c8e146c1d984630fee0fd200dc01b085d234600d900e919f006c97c48cd803648ba33dc01b0cf5230600d8d4e8abb006c2ae48bf8036) (ReplayFast.packedGroup 6 0x11dc1ac855d03d1246e4588091044a2faa34cc69909012146145862f10a209b448d823903d1305e5468a5f061a28a260ac43d086e17c2609c75b1581187630c861d145130464a48a1a981f22c4384495f92be418a606c0f52101229604488a493b7035c4ed47cb82a61f2a605c857150d302635f869b1ea9301e1458b8a980b111c2208c04978b18945e24c058be21c24337833697ff0c445d84bd786220c4c52544ff951a2f5c57c445b8c7e116c27f488f8e2a223a5fad21912050be617d82f897d74b6c16548f591ea36e2355cbeb0d55070e0e1822520312fbe11c803497cf08647f949319e623ac429e8eac8d5724c43558eae97cb2f945f34beb8a6214d42998ea897d31d9482e47bb81ae1eea482c0f512092f9e759853f1e6d2f9629885351d612f8629f8e9e97bf17f430286769317262c57942bf857e2f5c4e885031735262e544898b14e52f6e05e897697372e6c5674bd9803229aa5ebd10315f92f5656f8bd394da00645414bc197822b3a5e8c005079a0f1c654494f8c0217e44a78670979f39d473e85891cd12f2e7968f390b123b8a5e4ce2904e639a248ac3a9074a19e2483c005071e0e0c6ec4037922a00dc4f0473f920e17f439f42f985f202425e3cf4b20892f1630f8a2093db26c44f64bc381ae12425dfcbbf1d5a14d47994bbf8a6615047594a67956a2ac453e801914cd0da619d838306d10d9642c83650ef52ef63c4878b0eea26fc8f581349777050c0d14bb7820a10c409a4bb5820a45aa22ac005068e42ac14184549767035c0d2475381ca1d4a3c8c5430f212e567e18b94920f194c483490982a224221dbc61d076d15fe109857e8413082483d47f584521fd2398c6530e612ce63218fde9023051c59c4073874a01ca323c52b10210cce323833283d703740f541f78d6207da12dc0a304b51836301860d08312ec65138a150032284a5d7c3a5175703e422e4ba9800645aa5d2cba517522ad42898aa69753144428c8ad2974b2b7c554851f158d023604c808c97471af43814ba181ca436a4b6c54112d9096e12d8f7292673ccc8508ef690ef479c19f88768ae7439c2b945b18b6223c228dc51b12662a9c2908ab68a372b14569851b15692e3e6078c6518e231f2570cae1171d2e7e7e38fcb0cbd2c562b385650c1218047c44987a40e31747dc41df83be2c522d4cadd0c3216a24a2d15d033d16162c2894515bd16162c2850f130d2e765698b9b94d600645404b9981ae03746fe4b95a11a081414e82ca972708940f34b918db2011a2d4cadf14762b74541825514a907b62d48a2083cf079c0f641c5805607144364b8f972a30825c6c09f021605d25c5c2f7066d163e0fa858e970f04047314995932a4bac96e494381b6039c71b40e1a102067a06fc0df01c23bca0a5c943029639b25c2c03106b52e0e30c861b15412e06109820d1d712dfe0a4814f1cb11c963928b4483cb07943094b7d9c120f2c7564b0b81ae03746ff4aad918a232c28188ec84a7094c8918b0b15592dee74d8e6505ae3a5a12dc63b04b6184a5b7cb6f1df12de650e850314512dd631d826c96e7050c0a78e6c96df3b4c2c48ef096cf1e0c0b94b658842405203ec0f300f92d7e03d807709e12d7636582c10e052d6e2fc8b9716892d6613192b096af46e477c4b55874a117a5a9cff702e52d3e2e78090969b04b48f480291ee60a0a2d4c5a91445003e0a2800e9697027c06243db8bf218241ed41e783ce0b324bbc81b12ee23fa0f3c1e705912d161ab8bbb158d2d0e45a82cc801f0b5c00749eb809a27aa585c2531616448a180c16706012d0604790ae967f053c3ac4b3d845a255a599ca5515ba0c3c54141d7876a075a598c0bd017e48fa217cb4716962d4c2178b4e965f053c7d3426f8bf2182c1374b2b84b209943094ae18b6616bc60e49e38cb22b844f14b2987360df2590c1611b292c7e04f91dc963708d48bf4b198c2e1abc86e9120962b1b1c8614b0f8d6e15c4991882e961b2cfc1878b2091ff23fc01a4b0b871e0e2478f4b0382b648220a5c14b21712c0635a929295d7050c3ac4aad9e520e0c79149eb80a227aa4d9c207040626ca005c3cd00150b4e16983788f7702644ed42d38ace1eea083d157020e0b4a1bdc41107760dea386c0e525c5094e07281a50f1a1e3c3a5870d04a52a9601f80e515492aae0a192ff0345002e0058aab007e1d2c3ab83cd23e600447b24aab8eae42fa552c38b22452a6e1e38c129483015c10f809083c327d40f0811c9467484c82e8e04941f063c74347cb84361f2a505c0e101ca38224fec9fd15b5282604a91d494030394500495780a6255a39ece871c261cf47774a07892a131a502c22504560b22440c1431101280e02980e90121280606b8e4293fb16bc97d49fb875213c24fcc5411de51b5e36b87268b1b38dc74c8e570b1a3a1a4fbc63f08561b5c80f48439086117a4fac059072e02424f8c10522b527be2b5811c93d7012c71349e7991a484a244c5fb06ee0d0e1a1848893bf056490449db819a31245ab45ad80a216b24eac09902e51f2e1ca87ca93a703d422f49d18a062b4a4e7c62d1699143e28b850f15a524ee0a48fa1216d24e649d8938939b2164825908e93930e6c256815b09e1271601f8f64938327046f449c38a2614645de8c3e938314cc6fc49bb830226ec2999201031a)) (q (ReplayFast.packedGroup 6 0x3bc471b8eef137a3a1a4accc730a22311a493c3f320b91206234892709023fac25b44a7894e2c824a6c05d0e0111be0e28f7486e300d42378370923f0f749578987256924163458691097123fe06d88f987de4172463c3dd10362cc2408c04d1021128625584a0918301343c4878d0eea2ea43a5486781de219a436c02b1ee5219e20088508b9b173495544df89c2137c04845cd8b9a2d3a0e2c1c10389195e2a1892c8b23164432b405f8722017a428c39908b91f660ae8d9483cb43cc114863303c9003e7718f071c8e003c73d45738c2e15ca22dc46308b51196015846487c3112c31683e08f831af42728f4f06b223e23c8c34721ad1d7e2d98b188e633d1c96645cf846e41ba0fdc6e30b9e07ec8f0460387e240244468fe883b33d3c18181d90c051c7e048848b0be51bf67c5837c8df7078c8d346078dc625f2301c63b0e3d11963198602885f157c2328cb4823704a408d43ed8caa4aaa01bcc05150600dc50f8add15be252451d40378c0e00dc2178ac70b0a0fb456e442f91960c641458beb05ee10ba37ac69b0e09181e52a8a83166628ec56f8b91157111ae2358fba8c070d6436392a48bff036c3af45f78b66231a2f1cf171ce2125478d433386c60cca2e9c791244116e634b85d2885f10bc5c545a998461c6c3128a20885f19ec384441585362da2208c5a7125d00de01b8bea87db141454b8f510df90ee6370829b19690dee5e3885a83931a6c08a4081a08a3d2c4d6403782ae0724040828b17820a4413d84eb09d2122c520895b123e00dc4ba408181020dec56f8a3b150629b42c286db0c9a1f641f8437b82ae0c2c5c58b32839307240ab84eb09d2232c44a894c839302041bd86ff03920cda1bdc15712f216a456f894d0b0a133c60741c982ae253418c85a881030cac1968189030a02048518b4116be42b48eb839b1182219a040c181031206140b281b3064e055c04081c906f617742e4867b119a1bd43988b4486f7055c0b285ff17461b8c5a2841b122a130421d862d0dea2ca4217851501220dec5e085b916650dee4f589b30cb238ec77d8e6f1dd63c6415f8f0d028a0364846820507123afc0e2803d0bee2ee20e4c189030a0dec37d408182ae0c9c0d9818102f606240c2816507da106c1d29265175e07244a3808107722f0431d8411166623347a8860d24e63e1c2f144118bb21bf21dcce3b1df639bc775800f1db1020604083b9012226dc4f4851d138d0ee62d385cf0bb22e3c30b89f715bd07265d186e30b0a3c6c5e08b3307721f045ca90ed025207240ee88cd11fd0fb60ab8327036606240c2816509d20fb45a2927d08222c541da84150c06181c8528f91005a21b4633858512090fb65a284e910a2024428a8905128e173c1148b2912b20b24165847b02520a741ee8bdb17823c4415f8f0d168e0fb471d495996663c6a482cd010df923fe4658976801f036400746058c022db420c45fd8bfa181433848838d362e8a433c9951551214602c899513451f0636582cd0d361c0a3dbc88311fd1e4656d89fd18f11bf64bc8c0f15bd1bee33c85c90dea19ea1a1cf5912b20d0a37ac9e1136e256c4f489a310ae247a334cb0b01aa38b22eac28b2639174e34786a50d46249a0efc11d03be27d22bec6fd1d0111de2ea85d301210dee1bd8c1b24fd0dee329841524fe17241bd431f8876194c9088bfa857f3bac71d82731db108f637d86f50d51075e080923d259d04964da825f00564a3a08bc667120902b6046913720b902ae04a89e68087097415f804302ae2b6c3918f6b18962b7c55c8ad515b22a5c0658ac68087161402187b7057e2b740568e8b1e2a3a740a88ac7168a14140d392310f16385c3b592791cb6045c0558fb91289045e74e805d20e61e442d440ad857e2ccc5e080ab95ba1c3c56f8b451ea22fac6038c0e808716140214081989e320a021c7b7057e010c15180ab17823c5474e8b4502a2069c1df878b137e1dac0928e5b021605d40408093013e2e6405a8e168157010c15f8b4517d60bdc31d823d0cd2302408581751036027c05683e3113e0e7c07d8476808725e40b587b7057e2ccc6de8adf00862b7455c8a83143e2b1c52a84630db208d414c86b513ad010e5998b451b7e19a431d8beb0d7a15f40558483214e0c7c4288359022e2c7c17e81e9008502ae31d8669021630c40ba9269010a02ac04f87c103ae09b2428c6bd0cd2120c853831f0e0e045c58f91fd008515f637483bf1d3a3c5432c828b2202219c19b88511e2230f404f857c983b20049b84c1b873a10423c8c3e70cb210ec3c88f108f6f0afc60287b69833221c4138889102616cc3e186a7256d30160ab8bea90c7313482e47b7857e30144a68c05168a14b431687b710c62d14316843b22722faa602cadf168a25e4296850d180a16a47a88c0f95ba2ae45418a6d15b22b1c56a84630db20a6c6f2855b0d6638ba602cbeb0ca63014951494d95ba2b7c50f8a8315b225345364beb97aa2b6a5e0cadd249e287a2d4c5a915b1246e12f8b92857f43ec15f43df81f60f7a488c21b23f110de06b82ab209d0afe15f8be487bf0f7c5958fab21310afe296891b168a0ca449882bf087610dc60792570e121af448884810dc60d64635491b97ca24c42968b45057e305419b42bf857e2f02482c66d0516241223bc12b1235075e0eb914b050a) (ReplayFast.packedGroup 6 0x7402b80590e52012459d88d68093007400d85630aca012446988e50b56235a024c01d00aa012400d872900b2015c00283471a2e37640a18073077e0a0c10e875880e7007400d872900ea008c00280c319620f3445b401d9aa200141a380c107b60a0c07a825d074a0efc039801b0c1217e42b28567024e0b440b08bdd0122081c135853513e6273c1bc801d095201741798330803b159406085f90c12159c00283470036049c14182d104ba0f6c1d2816101ea024410389f3139e0de41c7801d077e00fc09d89c70eb247c4686413b803627cc13189bc824f0074002834701820f6c14180f504ba0e941df807300360b440b08bdd0122081c0938535027637cc7fa84a91bb22bac68b413b803a00141a380c107b60efc12e801b0c12158c2fc85650ace177c4b789cf1b660de40a787591bb5049e002834701820a0c039825d07b60b443a6801b17ba04ec9b7896f024e0cda09dc48d003a34bc5638b6109ea345c2548df2824f0c2c00d807315b600141a380c105061d3412e83db074a03d40b080910c12158c2fc85650ace177c4a3896f139e21141bc812706322b5456e8ac71552287c5418a3b0d5e18943434127840e007402e89c713d503060398845168901ce00d8005068e049c02b80590e520b4403983bf0506354410e8455230a0302039c12700e609742a3828d000a04ec1e68cb300e6049c12e801b0e5217e4300807500b218240298547083201ec22c826f0ce50a3630080590c12014c20c86a30d2e4ba400d872900aa345c6688dd913b237ca09dc01b0ac615944cb89910b562632093cd510ad2180412e80730a8e0e942fc813b08a6110c339812709a6139c1468a41085a00141a385630aca37dc4d88873204631b209dc005068e18242fc85650ace15b487783790ada1134002834705060efc2a383a50ac6159416884e70e9a22e41038455230a21f46fb89b11a6221cc09d456d8a8e18241d2800509a610d41e68cb310ca481c3024435803610d452245699aa201cc00d886b0aca158c2ef85f904ba4dbc5918127186e4c84114896f0a8e14bc269851b003a00146eb8d671b5a0e0c4d24455803a00146ed8b3f1b650cc600e80051bae2cfc6d6407384ba15942b3807309a63d62039c073000a0d1c1ed86010bf20cc46a68d45078e19c421ac01b0aca158c5708c1f0e16309a198c01d00e6001405d852f0c0217e43388005068e35a41ed801b0ac615946fd8de715c2006c00285630aca0f1c1988c1f184e1ffc38587e7082e3762039c01b04ba18042b185f90aca4dbc0394331878e10d2137c0570ac615a462f80c084d7006c8c6426381f60e94459407d950e288c1888aee80e719dc2ef401b80e601f44f3854d0bf22e5c556801a84a7140c46240bb878e379a039c68f0d2e1c1400d8077004a01f419882f71122228c09684548037279c03e82630a9a059412980f9074a024405d85f9000a0d1c34b860b0d4a1a742b185650d1e01cc381801b04522fd4165826a84c74d6c129c07d13ce03e412983a50be1094e03e816313ce03e42f5898481770c9c03ec0bb04c6158c2b4807d0d4a094c1658c5f0c162e9c7a1936884a7094c03b8025025a098c6ad807d04a602ec2f2425384c61a5c347807d0e0609741d48ba705a20584245407d84c6097434b868f02ce1bfc11582d1230a01f407d8b0500e62334060c005068e158c2b2887313d901f6060825d0dfe01f46a886010bf219c46fd8de70a8224fa03ec25d02ce1a5c34782630dfe02ec16884e9230a01f413740c184ba1bfc002834705a2461401f85650ad2159c29784db1eb203048af915d1356354402489e104a509be13780050ac6370c6fd8cb30ada35aa22acdc319f20ac46b5426381760cdc17b825d02ce098c002834707b60a0c07a80bb0bf21a5c305869d112209ae1348b4d05a1098e13180bb0bf21a3c392426385a21a5c34782630e060974002803f0aca159c29784db1eb2241c0608b051ade354400e91230286457468c42638176235412e40bb84ba00141a386970c121a742fc826b05a2058422a83db0506451405d826316ba2d3222ac26b16b2097400283470d2e17e434785b908aa0e9405d80fb10862ddc38149e18286346222ac26b0d2e1a3c808856504ba09ac1688b5902c2158c1d48c6b17a222dc245426b84ba279c1d285b90d2e18042fc868f172e09ac339870308aa0b445a291df004a3052135c25d09ae1bfc16889f7077e15942b38f5904d627846ed8d51000a00fc00e91a5029e36ca4fbc5b916b527ae8b48005007e448c1c18d0d1b4a34a447e8d7493d3149c8ae49e193c24d7c1088d5893cf16e400283470bf22e5c1ed8b4493c34d7c6c445b98d3a13942dc49d7872a4a0a4dec6010bf226f4339472980f601e439449c7938e34ec0a28cfe938f050c0a78d08937b4db433b49b7891a14b24dac145029e39920e4c6cb039126ce25e848487f3194c30983f90ced268e07c8f7a8afb15f474849958056008c014823b0299167e78b853d1e2512e6043808b22c90de67c58378865f1b9425b8905097201642cf832e808b1c0412383c5073a0112378c6cf22121bc2070d20701c1261e10785ac92fb084c10d8ecc92f32ed474644a3894621a43844977961619a470449758a32144c61f495b92b63bca017c203040a022c0174737851e015439b84d892b7))) (q (q (ReplayFast.packedGroup 6 0x3bc4777840b094a17ea202c0d7033238da1fcc0e501ae3bcc71b84051f010bb66cf80f507ae173a11cc94311f1074e1178868836b14d45d9418b877e08b40c58eef079a08e20c5c22d077e062c0e9847b036a3bd211cd2071c2506d629f822d045e3ba40a782291d7600f41118ed3009e081c9038e1301ba33cc0da89ef1de1074e1df822d045e3ba40a782291d76088c76981bf011e395c0c5926320921dac11f878b208e384c06e83cb1de60bb40d6418b844608b4769804f045e3ba41148ebb040e022c04380790f321e6c3b781d308ee08e423d8e57055a46ec1f28e87031639aa11cc22d045e3ba40a782291d7600f41118ed3009e081c04381a11dea11644818ef3072203943a441d38f321dbc3ce8819029e00f408e8ef124c6395c23d82391dea01a429f84c9092e124c73581d183323bda0dac22d045e3ba40a782291d76088c76981bf009e081c045808703a2074c11f82a3055a411c72b8e13186206d474342ed8a5e14d492e8ef6847311ec77a853f19e500161df816b045a08bc774814f04523aec01e82231da6013c10380870342032406b858d000a031c1764005845a08bc774814f04523aec1118ed3037e367c045808700f208fc11c852f0a7e14d400289031dea3bdc09488cf08fa129c4fd4239840e45d40d28e130f1612e43ca82a3039d00161168d9f010e01e4297853f0a6a4c3c4818ef51dee18bc002847b07f20ff411c87b68b1b38dc74380991cae1634156850103ad0bb670983cd1dde11ec77a853f0c2233cc3c48ef118920cfc08e8a3307ce41fa0dac0dd040e02c401c847b1dea14fc6798ef1036a4c241c883cb03d506d620082ed0b9606d41df92308dbb08341078f088d23388470485391c3d08f633785588457136c372823d0e5e1a445f18709045619e422884530be108ae26d823d0e1208ac372872f0d222f8c17f87d10db908f647d86e508aa13bc7e6823d023a238211ec4690d7a1b9426d823d0f79115622586fd0bba176c22a84db12ba149c20a81b088ab1c2c37e85db0bba169c225845509de139422580a30e3606c42ac471b91ae22ec47888551179028e31683b50ca61ebc051860122a51c2e225862d141a115438586c1114e235c45d88f10d1a215c45e470b89ca06ec898470594ee2bf45618ab310ae2bba37ed10d0896139436e46f589ca156236ec92b0e111b4e1e59230817701a40d2404b812a012c06e80390176448a35bce3505ae38a2354c1f51dc51a9627384e3091519f610f867c88b315642a983a708061162351cb35066d105602a8934852f0a5c20a8b708d3f149c56f852717a51a7600c8a488d2f156c2d9882c8d1f0b8c53c468794721a1c895468d94721a1c51d868d22aa259a346c687225a28ea343c68d0d0e28da346ca470db228c438a8a2d145e0a6c00c8a430d1a14342948a39146a118c99d8887101632d4962855b147e3e1451e468d836e28c451780191ec6290a343ca310a4e291c0db8a2f00321f8c521467da11a2462309c2f70c2518e6312871a8c2b1b0c38e86390c2a1c848aa8cef2266139426984c1063619f457d8af714562ba4547899b14c119f618d86770d0e262c34b868f0a3a19f434680cb15091a3e50d8a510d1e2aea34bca1d14a62b24347c1cd0ebd1a3600c80cb14dd1a1e3888af31582289c54f8ae5159e2a2c52e863f0ab6118c1d8823505321adc885467da0a62a6233bc2d1158a1b4c57d43e18d1a1a7c24241b9876a0f841da862d0ca63ff4591912f01e6492427381b92261138636586e505ee1afc38184e1119d19ce11d8bee86f30de460b444f889e2292334c14701fe46b442c42cda2ba0b322b0c5610e69106620c8a7a8c4f186c3138a248cc74b9c42943338dba0cca309c28b26b1182e3fc8aca808b091c487822f0089001600289948c13001433141c9800a07221fcc00507f1079600281e48943001425044a7800a129a302c0050fb1045e002811687bf00141ef4601800a2caa12dc00504b5045600281148bf3001459045e5800a26a22efc0052661104e00284128b9f001496c43f7800a0fda0a6c005029916e600289ca8adb001492c40a3800a028a1fdc00507f515a600291e88acf00148e042bb800a0aea2b2c0052281044e0028112821f00140874563800a21ba24fc005093d136600286128953001435444878c3210aa238c2f305ea1f4222dc2f305ea10fa22ac62d227110d630c8623153910b65ec8ace8833299400c8a9e87b71b3c36d8a7486ff1fd4167437997ae28541878a10866329fc1878a5082d304ac0b4424f8e621b44127431f82a6017a11ec00502be3dbc11e424f8c7a093a168c6cf21d50a3631f864b155d0a0e34986f4808b0114487426f8872247a135c1b70e6d098e28e845a84bb18ec3e0421d8c9a173a09dc37f0df9049e18f8678818302c433440ab81aa02aa05dc04b137101260db84d8803b189433e401b8d7a121a002c8450182097405d801d009210b400d841b0982068400283470aca2d144e78073174a299c2a288291e76236c8008aec8177030405d8470818302ec00d917c8177012400d801d0ac615942ef8005068e21145a289cf174a06246fb407397a62b6a024c049003a00141a383db0a9a0972024c01d000a18042fc825d0a9a012433880bb0869012600d85650ac6177c00e854d0752253a00ec01b0aca) (ReplayFast.packedGroup 6 0x3be4709813f02023bdc0cd8195033a39ac7438e3702fe0e4c1ca838f07123bcc77a8eef1de2129413c417f81ba081c043808f011a1cec91681eb18923bcc1df921307ce115a080cee906563a6470980dd044e3aec01e8087011e022c43e8ed3009e08bc77c820702fe3bd40df838f1dde11ec72b81d71d0e040429a90da83af0cac0ac41bf840e3ba41178087011e022c43e8ed3009e089c75d803d06563a6470980dd1fa204fe74c806d028605440a48e6b1dea395c0cd818d032e042423d8ef71d0e45742598e371dde12347788b6f027e0fcc35c836a82ff05441ca8539224504fe709809701ba47ca05bc151267d002e0bd800b1c263a1c07c80b702fe04f60c48ef6816f0604735808d05ae3b4c0c48327038a3bdc2c28ba525e60812005c00b007206047358145040e022c04780f9009a02346ce8d99027a3be411489471d763b4c0df82d702f63a1c082809702661df43bb87a50f9a26fc3c187330fbe082417582ef0afe0ce432482a7055e1b4472b83d508fe1c740b984f909ee0d5c40383bf048202da09ec177030239ac0a2809703120c9c0c28ef71dda38dc09e83951dea11ec72b82ab09ea075a09ec097030239ac0828145040e15dc3c3813c80173bbc09f8ef9071e081c0c08e6b028a002c06a81851c6d05fe27a8a6a827f0604735813f020a05de0bd8e86827f0604735808b011e03e44a38ed305ae08a475d8145040e04cc3be87cd05d60aa41938eec827b13d40b9408d811a05dc77a8151036e3a62046c4d302ee06dc74c808d1cd6052472b8109027e04f20acc1591d3105de0bb8e99055a05dc74c808d1cd614bc0bf81830747065c71b418381ae218c5d9417f82fe02340cb8e6a82ff0f9c0c18ef502fe151c77b808d1cd638dc1f98c591de105fe0bb808d1cd6066c2aa417783063bd426981831dea152477b854d1de6023473581771d0e13d41d18e57020205fc71b894301320fbc64580cc874702348ae8e6a830706dc0468e6b0982154c0c189e91cad0c061d38946830713040468e6b0a5e060c74c8553080a436c0808a0e8307060c77b808d1cd605dc7439279020213d43b4878102fe0c020c1c08d030639aa180c9d51c6d0b5606e80d71c26411c71b408d836e0232143c08f040e0ddc19c89c4849f0f9c82e40c5a10a48ea046ce99018a02342a3824f1dea3bbc29382d4811b02342ac424f807e031474c8143009a14bc2a38ef5071a0a1c71b80d72416069437991231cae1e2c3c68497040e093c6298ef11c262c9c02c839901ea05647cc8e871dd20b948da4287818a151c77a8e990326100c74382871f02384a062ce990aa615540ac80c48317062c77c417188f6423c72b408d9d320ab474c8ef30aaa1434297816b011a13e427b8171060238da0b8c0e516c246d4370848d020a050c4b6878b0fca1e243c08c49098236746cc91d10132167482e8ef1093605c4327823707ce0e6c2fd8377101a202414d8eef0672212442f83c7071615bc1a54301833a1552046ce9902860314779896d0f16207c3c487810a5e3a1c3698e13011a38dc90383bf0a11031674381051d32151c77b84f5018a384c3f7809716a503162a3812f018a10e483940c59d323a1c2a38ef7060203d41d281430a5e0f9422183a3018a00b4049920d20e23bc21d1c52f1d323a1c1d285471dee0f9418080f507460fe42de8ef109ce23321fcce9901ae481c71b43a39d0e0e8c74c43e589ea21941f383e50b7a02b477884011c6d0f96082814301ae38dc32d8ef1093241c4008806a8747151c77b852f088618bc2f98b291de216f424c80d707f22a4c71b818b26390c06297848d176a1dd498f42e389ea025c7cd42d58a7e056474382791de20e1c24b80ae855b0564743428782a214fc06e81a50f16093c777876b0f121dd493c8e5713d239ac0828b61237e1234778827987fa17ea127c38d239d063e07f903282b3056429a81951ded05660ca81b502b2063c12781a11dee155413c8e572292134c27285b108b6146a13cc40b02b20e8c1f2424f94aa00dc365848d049e395c548840a849f059c6cf810b1096258481e847b21224a245ab8ad4831f05640da82e10342367c77a853f031a39ac0ca8ef70aa6125452a80370cd21b2c25b8e5706ba042c0af91db12c21c0481e86c509022b6c56b8add0d5a093c5a287af15b105660da81a1054630f472b814904f23bd429f81a70f161e343b58c53211e39ac02a8159031e123437584831f7a1b1c264839507220e1c77c8ef31de20a1c227811c84f309e406b81911c6d09e613c848d036a0a8c61e8e57029200ec0d187890f1e1dd442c8e6b095a3bc426b82ad040e08bc2d68ef8855b0c040da4279836a059c1518c3d1cae05244ef8e6b06463bb41588ebb044e09e407280d71de6234471b4279834609e43c5418f831e154c01b42798ed6423a0dac1951dee3ba40a781911c6e06d43c68c530f1214d406b818d1cd609e415182d505c60b5c769908d1d760ab472b9149140e3bd216ac7751dee494409b83e7091a146a13ccee9029e05ac0d083370322065471b8ef70d1a06d43c5878d0ed61f2416a818d1cd60f9413c8e5685ab292c5309241149109e6185831906360b1c4c982eb05e20b5437484ff04f211665d88a2a84f308cc35686250c7209e443a9167151d102e0c68e6a870b0e441c2838b1dea)) (q (ReplayFast.packedGroup 6 0x5ec00540119de614cc01b400b800a3a1c08082e1036a3a62002c0110202023402580871d3206047358145020a031c01b848d026a1dfc40c80051dea24b42648ef3071a05c2002c0871d32060473581050202051404680c7006e123409a87770ed6012c008800500f2367c25583271dda1f8472b84130d2604348aa800b08f6158c5e0829d118d031e0438e990202002c77981890a663bda043c04b00220014043808f011a037c1ec80c70a7e14d477a8ef707fa3dec25285f306f9031e025801101be0f5c777803f018e38dc06b805b0202053c0028207011a00dc891848d071a2d8477a84ad1cd5037e0638e370202053c002808d1de627e401b848d01ae02643a98b611dee12c473540c78202053c0d0804b002200141708207010e367c7dc863b01423bcc0638f81081a096c19b40c781ca02341e98eef0a8200fc1c588c92245028604e80a4809700441df81011c26012c74c814f0eaa09d2025c1851c26025c01c8011077e0014080820700b638dc06a804b1d320604735814501421d2c3ab80b481430604735814501aa022c043808f00163bcc1c9838b07223be47778ef5128e3b4c16b8f5707ce0fbc2fd84a51ded012e71b805b1c2600441df80050202081c0458087011a053c83c923103d60f9c2118ef310a218b42f98c551dde0e3c1c68ba51df23bd437c8ef6802300140808087011e02340088e3701423a640a7804b08ae0f9c1fe8ef70a6a060a025ce9901ae053c1038087011e3bcc063804b01be0f9c82e8c490f1225b2025ce990096384a06fcef31d32053c04c80c3005a0ddc24680df1cd612c42568ef71dea1aac8ea8c630991037e06b814f11824272050c0111c6e016c0b580050202081c0458087011e02346cf81811cd6051408280df1c264134061802d014205dc7798943018e05fc1bb848d026a1dec91990971dde3aec11481de82ff3bcc4a18101030239ac0a28e3707ce3d5c16b8ed303120c9c93e8f8c82ef274c49483ff0b9d037e08081bf01aa02c401c8101030239ac0a28005040e031c39d8c4914660fbc09e40c7811a0e2c777811d19de2d12008c011030a3a62008c005011a1f5c77992071c260404103808b010e01e4063853b1dee066400840c7a40e053c04687d71c26037c01c8ef32462069446483c90f1a448c4d08eef084e3be408e847715b100467358385245900160808087011e02346cf8ef10022056474380051d320604735810500a21dec3b280c71c2605dc0c38e3723a23bcc4e989290ca6173a0bbcef10022056474380051d3206040638e13240e05fa063c1011de2001474c81591d0e06047358145018e3bdc04b9070818f00140c48e9880a306047358145026a126409e4005818e384c06e803902b204040a78e8700223bc41038087011e02340288e3702ee3bcc22b83e720f241743b191f9000a3be2028c0c71c26056474380970202053c77880511cd641c40c5c19d1ded01460638e1301ba00e40ac8101029e3a1c7788051040e066477b85351fa248c41c4818a818f0044063417792da31348e840c7810e05dc7ad80c682ef02345a2415982f605620a5c7cd24510046778801102960634743417187ae3bba0a5c1811d3204040a783bf040e052c0b8853f1dea1d6449d8eef08f6395a0b8c1811d3248c40d28e130f121e3c624880102e23bbc09f8ef323a247d40e88e3682e3014401f83832245052e0c08e9901ae0e8a008c3bf1de20404735814502ee3a640ac8e87020a052c77b8535093241c491885bd0022384c03583e720e5052e08082e1077e39ac0a28e9902b23a1c0a5819d1c6d052e7358207011a035c0a58bb520ca2d843bb83e713f226fc3ac82751dde1c5c709414b9cd604140288207092e3bd43ac8eef02e211ec3b48e571892052c1af905c82ef05dc7788185031205fa0dfc00b1de505fe71b8099020239ac0a290711ded04ee1c18416824f148c778899907d6061c77b4101840e022c043808f1dd221f4113822f06563a640808127027605fc0df8b6f1de6039475d803d1da6013c04689f9224605440a48ef51cae11ec23e8b57255e160c2d08c76837f3bcc072822f024e089c75d803d010e023c045887d1da6013c103808d13f2448c0a881491dea395c23d847d1dde2d5c2c18a9a82ff3ba41958e9902763bcc072822f0202049c1138ebb007a021c047808b10fa3b4c027820702fe3fcc3c7896c82ff050c0a881491cd63bd49008e5682773ba41178101024e0cac74c82271d7600f4043808f011621f4769804f040e023409f8eef16ae05fc49490ab077e0f6432c85f31f0238dc06b81bf24a604ec19c848d06961e843f28ef50e8e12b40a18e6a837f3be47788b6f067616fc41f834a82ff3ba4113822f020204fc5ab8eef024e0cac74c8ef9010e023c045887d1da602341f3817f08be0efc0df8ef106763ddc8e441bf9dd208bc080813f044e023c043808d06563a640bf845f07b216045ab8f7b1dee14d456a417f87ce089c1178b571dde049c75d803d010e023c045887d1da6013c77c8207011a19643d7865317ee2d2c16a90471d0e38dc82e87630fe221043a591c90b86050c0a88ef10dd239ac4e48ef4827f023438b89dd0ca60bb2093cef9011a0e4c1c783891de63bbc778871713ba0cfc09341019dd20cac74c82271d7600f4043808f011621f4769804f045e) (ReplayFast.packedGroup 6 0xd1c5874373980233bc601437182ae29721b5c82310f616a21afc7af0a022fb21a5c48508e6120a19ec347046104fe05e813e864719541b942f98ca60f0a05dc37501750bb614881a082b7056c0da42d589ca1b8c3a282c1837e3f32040c6cb1831008e01180808563008c35241d9804607620d8c02303610abe01184e0855b008c33942a7804611c212ec02312a1096e01189b284a7008c2e642498046137a120c02306e108be0118900844f008c12e420980461c7a0f5c02311e9077e01182f88087008c02141d780462d0a0e8c023087d06ee01181ba8397008c33d41bf804622620dac023101d06be01185ea8343008c467419980461ff20c7c0230ab9062e0118738829b008c0a64049804601220bfc023117105de01187d082e3008c45a41678046470a0acc023116104fe011889e827b008c7fc41278046225208ec02310c10436011883c8203008c44940ef8046213a075c023091503a6011881a8123008c25e407780463e6201ac02300690166011809080af008c2f840559cf239942a18e7680a7187c7a64023804623b40ab85b08047008c0b580eb11e1008e45388f1115e008c2d888ab00a6228c465901d0a5222f445d868710ae181c46b40538a5e22bc01188f100ee237431f894111563f9c2d8889711462224803805311ae23143438505250a22dc7a888d280a71b0402c80570dc6169432a852c804723c403b88dd00ae014c02a819f036e0cb446580050d0e229c0118281179249041398ee30a261464056407780ee03a2075c8af0d0e49044534077836e229c02980eb00aa067c0b58059171222ec47888af0b621a1c11580770a4222f2075c50d01d2149c29488bd1176231423188f10c961b64387805900ae229c07588d70aae245c32885a50b4e1714472869b11a61ab46ae855b0c3e1eac89a88a306161f0a075c8a711e2215c44d40e984a6232a067c64108cd03268538fbd090612d4363811c81831b3c88c859a8177030481b83a91fc2088c37386550f4611a419e815b0122033c234833d02b640dc26b86e70caa1e8c1d48fe104460244223843d11a240d43b8860d0d8e0eec1de80bb0c8d030681b83a91fc2088c37386550f46137421f88be81771b2c45a84a881031b2c11d8673021e2d0a03dca6b0a0a299203ccb0706222daa03bc29b0db6020203ac4b7120a11a48938f7e804f0e6485540258d161a62011c02301d238f2011c07700f601e403a80c1058a008c061863b004a009c18580bb025a228c71282b11c6620ec07540bb817638e402a8e2905460ca419580051c5a038c0a180ef054601dc03d807900ea0304162823f017638e402c8e4100ae38d416180c90fd638ca060c077004a03040968e25114603a471e82b11c661f3c7b580eb91da0c3c45740e981760c8c71c40c19bfe03a40608e2d017638e402a8e29054603ac16080ef831e3892075c0bb1c720bdc15180551c5203a471681431bfe030402b8e351c7a229c47282d9065200141058249112e099c0e581e30586234c71287a921161eca074c0bb065638e2064c383070e38fc23d8e448177015c02a86b7114d02364ee86531251020e2188dca80971dd43c48f9c80171dfc3ba88190f1202ec264400580163a6415680c91c6e012c779800b1d32020c70980dd01de26fc0028ef501d639ac0a1808d020a09d41df87d71de210c48df404b810603bc4df80051dea03ac73580c91c6e002c74c80e91d0e1cf432b804b091a125c77b91a31de103a60028ef50722002c74c85430106384c06e80eb1cd6032471b81931dee12543794083800a3bd40058e9901063bcc2a181008107032471b80e9091a001477a80eb1cd6125477b84971de2468c77780ef0fca02343eb922b077e0ce40414101811a037c074c0e90efe20640028ef500163a640758e6b0286056474386571de604fc777838d0a7e1322077c77701d3001477a80eb1cd6032471b800b1d3206440ce8e8712123bda002c005019238dc0058e99033a14d477b40b9937e02e2002c0eb1cd6032471b8005011a367c0748ef311a205840b38e571dd204046e582d71da603bc42c819d1de2126477b40ef81de1f5c43384010c5a19d2080ce5700163a643bb876b02b242dc74340e981d639ac0748e5701fe002c5d08e9881d3032471b818b00163a64156816100163a640758e6b028603a47099231079211ec77740e981d639ac0648e3700163a6400280e9140623341d08ef11dde126490290b3176903ae1d180c980163a6406482ac81bf123401b40c98016037c0b580c9033e0234075810107ce14b2080c00b1d32037c73581430f7503ae00580df1cd63a640a180d7091a2eda06fc19b1dee002c74c808d24d5031e3b580b98f164c4a028c2d70023050c82f400b827a0604735800500163bd40b2817b1d0e004471b805301d6234446680911de63bc41d084991dde48143f88825024d00460058ef502ca06047358005011a014424684991de2233407c801080a303240bd800b1dea01441d283a10736256a028c005120205ec0c08e6b1d0e041402c8ef107e602e43bd805106563ba205cc7650fe6484c8e880b91c263bcc09f8eee801702340c08e6b02f63a1c0258ef301f2143424a81af020a01fc3bf8819028e0014005408787e602e2025c4950a6e24b2005c531098200dc264841507020242002c0051d0e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c43b187ed01c20efc09d83491e1e0ce48f640e181be3c5c74f80c30a823c4c1d2803101fa027c00a9207181a24a471e824f1d19037e74f853f0187005401b40af89823a7c01880fd013e001c7388143068e0e340618eed01e6037c0708efd02be041c0e981af1e1e267c24b833b015e1fa474683bf2101041e78e8215041e3b0476d82c3020d03f607280d71e2638f420183c281c3027c0798dc70436084c1068f1d1d823b6c12f81c10b26179462140c39d3e038c06f821701863bf206fc0151d3e14fc0038e711d3e050c026919f102a0e3406f40c3843208441058ec11db60b0c07e8db8813f3a7c00a80c3002a00c423d8f0b013e3a7c2a08f131c320f340708e8d04ea1d5c3f3813b1e1e0ff439640e19d3e03740038e710286064c71e8969246d027e03980158062001c7388e9f028614bc19880151c32027c23d85471e163c4c1c591cf0355027e74f83310a5e14340038e7102863c5c2ac841b013e064c7468b612462123424b83cd1e1e033613c8f0a813f001c7388e9f028637146e08e3d110202540d287890f1631244df80cd246e02cc1d6864f079e08cc3a887fb07ea0e1c24b86f2802b0054789855908f63c2c1e384d309c63a7c198852f0062001c738814301160ce419d8f0f0a520dda045c38b06921f940d540159d3e0cc42978031000e39c40a185471e2e022c5b08e8d013e303413883bf1e161fa41c680150611022e01885471e2e03d474f8331000e39c40a1804d091a125c787827907fa0e647858377007e0e3401983391f921b2c35e86c701c23a346068c3d18620efc2258efd011627142f481e912f9038674f83310a5e001c7388143009a184489191b50f1a081c629807709a20b9477e40c39e2e14fc03940319d3e3c6c29a80730776134c74f83bb000e39c40a1855502e2030c018810b245648347468e3d07ce060a061c3bb02e2155423d8f0b000e030c915920d1c7a0f9c6b1844501c2491470c40c3800e39c474f8f1b028600b40618e19079a48c40ba8e8c818700b42aa80f50186358c28d41718776155423d8f0b09c611d474f833102c23c6c0038e711e1e12645b08e8d22920f246068345013e05c41e243c9800e39c474f81431c321fbc1e68bbc878b155407a82f300b10eee2a98072800f0f241dd83c503023a7c8ae8b031cba001c746433181ca0cc478943c587a60f12150c0dd054238621e9c1810336134c2a9433181c6037406b83c31dda386471e843906610f260c083c50336154a1e2c3bb00e50f0e06e80d71c323e0471e43bb83023a7c0cd85351e350e8e3658f7e86d31dac93c4353828a0cac77e4331a08e371c15dc25904ca088a150cdc701ca038c06b8f131dda38f49038fb90c760964111c3fb1f01044e06a81871c7903f678e8595038215e41118dc701fa044c73882bb08da12a415090870b2e161c78b82d31e1d0aee6e3859508da0aea179c2f30c620b2a18eca7114f2284c322801c810b021409584651ee50b1631986c706b2453468083b507c63fec4e780f51ee60e9c162802b0bce13ac970812b09050c6e1df87f485db0f5c903408d81ea0e7c1eb808d13ba0f842e742d3a37e42cc24b836881bf037c264422981ae249a080c21f020101ce3468a8304520a5c56c861915be30144b58bc1061608dc31f82d30e1e29b40398fe724820bdc4448833158e0ad456a84f920d50b4e5418229052e2b6430c8c0516661a344b58ade852f00dc17686e509ae1afc536829705a62b7c01b852b1552192c28686db0e4e221c3df82ed048e1cac56b42ed806e0b4c34f8ada848f172412342d3806e2f5456d86e509de1af423489210e020f141238045126e3ffc09c85db05da1cfc169421d904e208c36592b70d4e2492064c1cd019213fc10e8505173508760e680c9077613fa064c1cd0786087418d852706360efc10e84e5203a032218dc21d09ca1af40e683530662186c18d8ac3188a1fe44448aef10661b8c49e431b86a6141410e833106361b8c3058ab68637141455b84e50d7a311444488331f1e121a10ec1cd077e2d120e6d0fb0616055c1a983ad0c820cc418e831b19de007c10e8a1514960734542421d875a190430d83a3043a1a321d1c7151456298457482350ab64b0c2fb401f9516289c52e8ae50e2a08d400f827d0d190d4e80a82d195660b441a9433196ca1084559833106a7055c558433188420b463748a668453301456e413d85ee13947e6860718121c24876802502564864114813c84ab2b141d182d1157e09546098455077909565618a930d1a188c1688abf14fe252412a8a1b14a21d6c56086130376141c55c42d186a6294453f868d06622b0c168830b21f50b46023815705a10cc61a9868d14fe1864198896a86a71a3453f83a306a6304456141cd8d6216cc0e68572877b2adc55c850315850d4e6098a6906a62aec37d84cf157a169c497868c86a70bdc1d18ac30d6629a47f3888910260ef455c8fcd09ca181c012879115790ad636481e3056a0d4c87680238c1e008a1dec503156d0e8e3ad8157158109be294826e870b0ef414583c91546112c1c283a314c20c6483a43c9a2660f0e1dd8afc877b0a2c7ad865115fa1e1455183bb8a0a2b4a064c46900ea01740644385870a0e8e22a844b25460a2c957922522190e16225913315fa3d3c574861f25461a349578a8f165a) (ReplayFast.packedGroup 6 0x1fc3bf88190a621322016c0291e2e001c73880151cba03fc0bc8e8d030e178c03f83690eed00ae014802b0b3e00ac0148f170116001c73880151cba03fc0a0802f005a3a7a017c02b0a5e00c401d8f0f073200a478b80071ce2005472e80ff028201346e380f91346115c31683bf005e123426185fb06ee4a1c2038f0b0672194414389c50692136402c87ed02c61dcc77e8121042e086c1518bcd1dda3c7412b81e4807700a478b80071ce2125c01740318062001c0148f171ce200fc787849707ce38f400a8e5d00760d9201fc02b00523c5c1fe808a807700ac0148f17002a3974003803b1ce100c60148f17005600c4045403b89862732018c02b00523c5c0c38be0805700bc0148f17000e39c400a8e5d01fe0504026848d0bc6125c787811f0ede00ac8e6919f019a3c4a015c0071ce2005472e80ff0282047c3b9881900523c5c24b8f0f0bc6123403784d100763a7c0158efd25ea0834018402b840e00ac78e8219066a3bb2015c163000e39c400a8e5d01fe050412e839d1e26061c0b38062805300a40158e9f066214bc01dc0071ce200549058e5c805706dc014c0071ce200ac78d80711d1a00a478980151cba03fc0a0803f1d3e059408f89cd18521da43b7848d09323124787839b09e200ec77e82d71db6061408082391c7901c60158f1b00523c4c00a8e5d000e39c401f817b1d3d00fe07f80e50a76436a015c02b007d018e71e80c51c3100fe0148f13002a397474681891d3e039449d402b82fa00aa01dc0071ce2005472e81410076013407786ff000a3c74073839317cd00ae0148f131d3e1504039402980523a7c015801505423a3449d8e5c805300ac74680071ce2005472e8141030a062471e8f1b013213d483884f31e1e1234014402b80561234017c0151cba001c4e68e70805700ac01790ad22aa1c8c5aa402f9ea600ae015817d1d3e0a840038e71002a397407f8141005b031c08f402b9e36001c738802b1e1e12641de402b802a00a474f8535006d00a61d28165214603e402c86bd10ee12241a183ff03f60884129401580ea001c7388105002a00ac7898029005a00bc2a681890b0a3c6a017c01500563c4c07c802902ba001c7388f1700fe46fc2f18f0f0a960e6494383fd1346115c3168208805b1df43e6802d1e2e00540158f1301f205741d28059040e001c73883530052475c35e86e91b8e015c77e82ef05e20b5c1518edb0bf21b8c017402d8eee1e0c0038e71028e00b471e80631e160e343bf88190fca04140158f13007e0e9c1cc8f1d1e1e125c169834d0b56133201fc7770f06001c7388147005a38f40318f0b071a00fc3bd801500563c4c07c815d009a016403882071fe501c63f2878300563c4c00a80711c32481c05083bf02763c3a038c0071ce2041404b811302e613d478d4063800e39c4082802b1e2600541768e19012e05cc27a81871e3500b60038e71020a00540158f1301f2057404c807100c6035406c8e191dda05640498f0b073e0f5c1388059209a12e401684cf06b5024e0158f13002a05740ac8f1d0efa1f343bb80071ce2024c76d809f1e1e0e640778efd05ae279204fc58905a5024e00a802b1e2603e40ae80071ce20134520821f07323c3c19d82d30e66161c04940718132001c73881470ef61ddc082801500563c4c07c815d009a01c477681591e3a410c760822500b20e7c1cc8f0b1e1e00fc19d82d3130e1ccc2c38edb012706f41004071800e39c40a38765002a00ac78980f902ba013423c8edb06023c741ca82192086467c2bb8ec11e161d7470c403198763b6a015c02b1c7a036c0388e8d000e39c40188f1b09ea0fbc056402b805600540c38f1b0a6601c474684f5000e39c4082847b1e160e2c1e3881c8057106c2cf8029002a06dc01b4029802a00a4015809307462d42049c0291e1600ac78b838d000e39c474680311e3627c40158f170062022e2988f1a805700a4785802b094a3c3c23e8dc7093e1c84269848d000e39c425382bd1dfa05140458e8d020a2d1409a83bf0eee1f9409d408b82fa0052015c02b00eb3a34038c17b002900ae78d84f5000e39c4082847d0e42134c0148f0b091a00546e38b45077e0d4c09a87770fca04ec78784ab09421814087829d174a09040498b66805311ec0148007006212dc4828f1b1e2e0054390853100561c0403a8375168a0d6497685d2805703c41978bea8053001c01884b7072e0cfc00a8dc700e23864078854f07ae09c4826905706b601d401580290c6a05341fb4071800e00c478d8f17091a39c403882e31d1901c600a815d000e00c425b854f01f227d4103852f1e2e12347388b5102f201d47f68e3d0872035440881e1072a43b412e8f1c8063062400ac0071ce23a7c04f8071091a005478980311e1611ec78b8657171a3a32018c0151e2601c474f803101fa001c7388143015e3c5c2528f0f0a820f1c19d808a802b01c42468e9f006203f404f80071ce2050c02680f5002a3c2c01f80af01863c5c0b084a509aa016478782070eb21cec1df8775181a25e200ac071013e0054018852b0e2d030e1c683831e2e12947874071813e00c474f80df1e2e058423d8f0b0186150478980f500e20e3c1c18f1d0df23c3a038c0df1e2e058404f8e9f0186150478980f5074a0164103847b1e1600fc01880fd000e39c40a1804d0e96)) (q (ReplayFast.packedGroup 6 0x48e201fc1490105007e00f803f0c6e011c8148040808f1a3400f80bb0d9e43ec185804701b200fe05d803f02ae106206cc1a919e900fe3618cef01b240ec88880bb039a0efc00f828d155e2b8c544803f0c4e28941d690fb0616040448540d981b2055c07b40d9803e02ec08380730852007c06c80ba820f18544774101846a0a642ad86b10d9e1c4458d910b109213ec7e740f7a222262a06cca85003229ba05dccef151e007c99280410176055c06c8f5b14550366574807505320c34347829481771b0c8888af6803f455487d830b02ae44cc5798cef264a1b0c81d8a9f15f618fc56783b1003d00fe54a80c91599003e1938181036e0cb4002800702020cac0c2818901b202ec007807308b21a3407b827d007e4dca05dc32721f60c9c84680d903120404003832d000a06040db837926e62f045ca80bb13863b2c1228b7881b30cac0c4818502f604041968005091a06040db80730d1a041c5e480d91c8e025c07b8a7881b303641398ee31d0a3b5c0a289ff09e61dec2888be8820f0c9c0c48101036e0cb40d9908d04ce49b423781c50baa08140fe898b25e6023c5d58ba512650406195890e81fb1354234933281f32b6c4ba89588143028416640f78a262e6a07ac17703a205fc57b80c9154503c68718f4c81df269c35d8c6a81d7278c8ac8af281d30ac41488161051e06d407583a1075217f40749133168903a6957818a81bf106455140d59fba0c5203bc1bb00ed031e0dd80c709ca01de27784550ab2114c22880d50d7a18a44bd91b100ee429a06ac1df0d7a0d2c0af856903d62e1401240c79f9a13948538d110bba037c0bb815d0aa61434115915d02d203542d386cd12960cdc1858321070a1a3401d837b018e298a06fc1bb0de903562728fcd214e344433786f501ee05740d040c39456028c06f8a250186147c289851d143201cc50d8d3d1f2e035434640c381be28940519155145218740618d010b4e021451380cb19f62864511850310aa01cc6a08a1a810b34042d38f4f06b218fc367930d0d5a22244438833104e19743768303083613042368d3707ba120c074808503b604b2061c0df144a4554514861d0c7e28840618a270d9e4c3411885b320a607dc8fd8347098200ec18589130f8503565098a2303da24ba061ca2101aa01cc8aa8a290d66037c50a80c32062284a070c5030145037e0518bb1129611540668a2881ab028c28191551451030e185813d06f1028e0518a1d22aa2b445358acd15a618fc4a08a808147030c9768ad301aa2b3c27780a281ab287406f830b0e46035456840df818610ec1da8d3715921abc50e8621106a143406f88c315a247ec326868c81bf030c21d83b51a6e2b244e78347143a00ec8aa8f4506d62b42061c0c322662b42061caa715a6192c0618a1c81ab0c4454040c395a62a044a08a6a817f4d0c53c40918d9611ac31d86cb1f4a024411d82ad0252096a048c63b1f4a09a413681dd017a02fc048818e8077298452980c3149e192c28f8a4b0076038452f80df149a035452d804114ba0b5452c8a4920020a6c4a08889110e284480387bf044e295c830872b14a1035601d80df149a292c530845501a9037e07080df14bd00ee039803b01c301041b840cb99f60b1205dc37501764a02061ca4b0186032c52f40c394a6140c06140cb94c2055c06a40c380e6030c87c8a4c818701cc06f8a5f0186296c30d8a530762298431f871102ae3d6c6778a5d1422295c11a80cb0d2e294420d852509a6153a06fc50514a5035634e8a5c819b140c03940c3818601cc8998a5f14a614140dc8a4c81870d3c8998a5e80832284530403b869e297a01bcaa101922bd2018c3210061008601082f7011a0cdc0dd86cb02ae072c0d98189030a1c2438182af122a1b8c8768037045e2e540ee82550a1e0afc04586a900f9008617b80411a2244ec01b802102ae274457e4021811a0bdc02086cb0e061b8c89d83190616055c01085d10ca600ec3018255181629f201dc0c30e09008604682f700821b2c384913b006e1c0c37186cd122a220c18c830b0cb2055c06a82c7007629dc066860300420d7c5fe403b8c9a2f144b587ad0d6600ea06ac2cf211a03545a24021950e2eb45fc802117e503563d7837d0a5a14543828bc512d62f2c54340418b92169c89d83190616055c02080c714c629dc4a48a12818f169c2e481cb00820954063864d07e21f548049007111a1b5c62285171312337414b4041951e29e40208af0819b193441c8fc51e92221c1f88bf10dad031e4b98a8e818b03fc3fb40c3863a298a057c715077100be07d802e815b1ac4159403380660c8a050c6a10391027e12484a2812f1adc71c408d85220a3c046809389d213ac02c408d865a0ca4384866f12620a441478093011a00da049c10d047a1c22046c329121d01e6046871900f20c4c1878b12811b2c5c5d6830d16d501e603c8b628117298c53b8311142501fe5318a49061e29da03ac4fd15f501c6487915c80c705640da8708807f1c8c4c5403b83522a1408c8a8880630de4003402d8592281448d81e3052500ae27f8bff26e500a627685d70e11005640b84c6800f00ac00382a11d3d001e0158029002a00b471e80db01aa3c4c70c80070a960234241402f8cce173c1e883de800f00ac03480291e2e001c73880151cba03fc0a08f1b0bc6) (ReplayFast.packedGroup 6 0xf0453a85ff2481007e537801915c9007603980530302140c216401b80a6006c00f801d12921a3200ec01d0052116200fc01d0052060200ec01b003e14bc02980c3046a00740af812d027605d40188141014643e416883b30a16098c43c882102da05bc2af85608063007409d817500a6007c00d80c3046a03240ab851d21fa14a46fa401d8186007401883bf031500c600f801b0186007402983110db21234073851d021a00c414680ca803b006c029863f0039032e3128311046a1c5428d8727226a2224442867f0d023d24424830709f2028c54a4031a1f22992014c0c7003d006e0c38121003e032c018800705ee03846118ae909ca34442ec8b49005206c400d80f50de903860c38a2b10ea3d8453c927100a5032e5158afb0043064c346401f811e032c00f802100e6014c08b80e10d5a140c07841178302032e00f802100e6032c09d8175029a048409d8e0f11123ebc419868d04fa0edc969884d019e169c0a381ef07da0b42065c02100a6007c06580e1046a0c4431c88751ec23edc53c40e1862218e443a8f3b00e640c47078a728197007c03980530196038418886b302a5038633f8053003e08d401080730e2a048409d863f02ea383c4448849022e13e40ab40cb8042038409d817500a61c5433f801f046a048431f80731c1e22240658848822f3d7c0a640cb82ae0ecc0b380cb05a1039e0518a9c803f007c039402181ce008434640e7829201cc0738053022e0214018411794ea045c57d415395d2045c53740e78d1a0084029802b0622037a010c14900a6054c5098a2701ce00840be414980e6014c3748181011e00644b140f1814603c203bcd010b8e169c03b4107884a145c4af88550c2e051c37d811881df186407740f18a0e2a7a073c3f1201221fc4468c231fd22ba4880816915450226063808901bf04840a686db011a01cc029868d004200ec06f82550a2e0dec822817d111218bc8038983028e060c17c81fe81bf04840a686db0536055c2899045110e091c3df872b028d022604480c713a201ca044c0c700e6014c4b188ab00760216010868c8103060c34640778666051a029ca8f01be0204029808500e6022407386f70ab201dc17e82ff151205fc0648a7a81cf03c412a805301121b8c543808114fa021403988550b4e3442044c081011229ec06480e715110226042807300a6037c2728fcd011206fa078c08500e6014c04081a909b608ac3728a89019229ec7bf83550581037e04281b700e50206042807300a61394042807311b20214039814908722602032c4d32395014e02980df14f5014e547808500e6014c53e868d0c9a2a2c36781490d5a22b44548d3d150209bc54283470c3e019454485b304621ed49598c8f01e2147410b8281063d01960298a7d010a06e4039405395161b3c0328149010a01cc0408053151101960428107151e052454586ad252621d479d8619010a01cc367863f226a14340db81650aa210e40324165810a01cc269825526162a02083c0731512014c54740e7829202140398a8f150214140298a7a81bf25fc0a4408583e20522029c45515161b3c54081b914fa4cec4448887104e204c54083b30292115454586ad08961a340428a1525460a2c0ec92af0cf22a141a385a700a502160a4870f0c4a08cc4c792cb150a2274543408195021864060805f00760c2c99d851f01022a147a88084818306ac37480df0a0a2e7202fc0c1061e2604151817d01820c3c02f8a8702ca18ec0738a7d1502140c03985ef087234f412a8ffb150a147419e40e7854605f4060830f02ca1b3c35881f100e6039c12a8c450a42221c0fb882703b22a12073ca810a3e07dc6a08a8480bf017c060c1a102c9017e18788ad1152186438786d10b5e18f435881650b3621745cf81070f4e0304443820b0a7a039c17482a5091e017a0d0c1a1029106ae3748180834300640a64193847e061c0908a8f0d5a18e443a8f6107e229e2061ca1d02a61414061418fa1d22bea0c5cacd0276141454e40e181c205ca05fc0bf15f5023e0478072823b0c6453c8643151e08dc2b5807515f6048430f855b0e1e0a6c10e87d30e9e26b427c8ad282370a7c08d40ad8d8e02b2047c9d1024102260478089023a0e9c47b40e181c201ca0c4c1610369007e00f8b788063007c0184187803e4dca015c01f0055022e00f808a80f3007c03c407f803e01fa01bc01f006d061600f89648307007c3824181803e13fa0bec01f06f101f600f807c82f7007c59b4179803e103a0bbc01f170505d600f861c82e7007c5a24171803e2c320b4c01f0495059e00f835682cb007c5964163803e1a220afc01f11cd057600f8af882af007c5684153803e28a20a6c01f14ed052600f8a8c828f007c5774141803e2a8209dc01f15e904b600f88ea8243007c57e411f803e0c8208cc01f15cd044e27384e3024d006e17d84eb0256044c384837f0035045e28b810c8187030c50b411385720a0a087cab515e20d8c56240338dc600ca086d2711e9620aa085cf0307963852012cfb30e120b9c01241078c7e198c32e40ad904e1ee49a192a90159040612f88f281ef169c2d984cf14dd03be30f8ae281b3097c11291bd11e6045c2b2866d07ae070a05dc3a70c120fec22e408384b2099412f866f074e11744e989dd1f0e03ba023cf81052615b4823404182a6))) (q (q (ReplayFast.packedGroup 6 0x1d4c1f38f030042009c8e5802f10a1009e07484d3004d00b606b81a30f121dd41f9849913b600348b5400b86520cb474d8e89001639b40cb819b1c723c1c06b8099005a00d44ed905d16fe1d8c084915d0fe212cc2468f01010e11ec77f403587ce0fcc62c8f00805b0ca40058e6d065a3a6c0cd8f071e0a00962a9853900e5002e1948e89065a3a6c0a1800b033a38e406b81a30f121dd40028bb480170ca41968e9b025e3a24016801b1c2a36d4783819f20e6002c01a87890eea2ed424684991e02100420684091e06180429d801f11e600945a0403586520cb40888e9a80173c1c74d81431e0a242429c84950015006e194832d1d36018c781804b034e1e2462480350f1626fc3ba801a806b065c0cd8e3914123c1a00dce9b01ba00d411f80b10036003408580b4803739b474d8b73003604d2031c329064a001c1968e9b01ba012c0d3878b137e00d41268ebd211a3b5c027822504a208fc3c48c490f1a00e46da8db101f6499c1498f090dba19b4333801f016e16e47828e390312056c3ee9213246e39640f38e6d075a00fc07f90330ad60b6479f8313061a0dca025c329065a3a6c29785351e0e06740cd81951c722dcc7368e890f76012c1f389b7176900b6194832d1d360c94003808d005a385406e806303462dfc0388b7280c73a6c70a80dd0f1626fc01a823f049a0c143d88ebd044a018c4ab8e39021648da01ad06901663a2404a81911c7100b6194832d064a001c016822d050a220c179817c805b023403d80f3064a0ca44798077005a0b2c01a828300ff0584093407b844a040203bc325000e0ca403ac03b00a60084187890f0301015e164803a80933a6c75887cb1d69010e771804f1e0e3acc7718e21029e083401c82b6806f05440d28c1d0f1d00d614183a9110500ce220836c806303940d1878b137e02544ed841f246d00a61068ff08033058c00c8078804b0cb487a4021800a095200fc073000a110c0248254803b001412a801d15f64074047401d803a0084515401d8d1a29e436a86e9004a00c2002c01b003a00a40028af715f6007c060868d091a19dc7a88031823a2ba200fc01f00530014090801d15f61ab424686770036014c145802926922ad43468ad308c60ecc53c8ab50c9e08dc0908715053600c432893010f0a2ba4091931a80632ad43278af1021e163a014c005011d00967a880c0803f001457b801d15f6048400d8053007605ec923887b003e01d431a8023815a29e200fc0050242014c01d924710f6209c05f801d800a023c0db80c7000a048400d8af70c32007455a80c91546139437a822705aa11342248ae915e2015c35990611062009200ec4e511d10016002801b003a0534018801f0232133c37d80350d19007e00e814d003e04ec7f38889200e008c0a392850d19008e3468031000a0074029814d003e04ec7f388870c0e01cc28b80370caa1b8c2c386170ab60f9c17b801b06321b2c151880b111220cc14d812d02be1b6411f823720da4d140198b39062e008c13d827f05021f6c3f880290282441c1d785a70b6a1c1c3a58367098204c424e40298c762dd47d280bd005100de002803105ee006c18c86cb054600740a68053003e04ec7f3888b0e82221c3df88891066401c14d812d02be1ba436c848d05a2148401b81190c2e41840a386e3027a01cc08380cf084a169c10c85b50e0e13042a280e3165e47c416e40378df60202018c01d029a014c00f813b1fce221c00286d9003600ec018803705a214840ab84630766223c08c822700ee1094039403180760074018815700a61a3400e814d003e04ec7f38887000a1b64231888f023233ec68080358822051a018c053003a1a3411b801f027605040bb81570a3a43f42808df50a5201ca00fc0890009007636c8053003a007c01d807f05321ad493d401f803a001400d801f010a0c647a8813d030a01ca00fc07b003b001402988ab0076007c0428435003a2a742828acc803b001402988ab00760bdc00d83190db218fc7e38889110e204c41982b5003a2b24359817309ca009200ec4630a0a007454c401f8036001402988ab0076021418c8f51003e04f40668acc803f014c455803b00363d440028319091a196409e801f050a0cb414480930085007e029801b0db20014455803b091a3d4418c8659027a3f1c442868d046e0bdc7a4801f1112401c03988870c7e18ec38a809109d213ac05080310ab61acc281928520d602bc56583ab08c2046c01a803306a243fc85583e2806b18ec7d2813f006900c60028053115600ec00d8f510632196409e80730a062b22014c0350252075a00fc05302d63ed4346401d8ab61acc057400580a61a340148a7524820a6c00e81b7003e006c36c864d108e22140c085ed00760c6444387bf111220cc11b8715000a0cdc17082f505ba0b6c0988105041609cc0fa81f315da06644c58619050200c4215841b036e014c87b855514ce2b3c0ce8cd30e2500c646f88e30b4e133c57286b320d616d4217809b124500a600e81b7003e006c029868d0db219344238885030217b401d8319110e209c00c86ad066e0b8437886ef098203dc2ac82a71315007e029868d0db219344238885030217b401d801d0a5e2224419801b04f60a2c4c586190cbe169c26788330c9a1864330865f07263ebc13b82370e2a007c83590d507d2) (ReplayFast.packedGroup 6 0xaa401d832d00120ca41928005000e0b2c14e932b00022dec0454001865a002419483250016001400b806900da000470480f300c20e040038e95055200f48ae815500b208b475a8049071212b475340019d2a084c00382a9049a00043e382f10dd200ac00a401780160c94003832d00123a541548329002e0b2c14e932b1d2e00645bd818d032e3a0400d8e0912ee093496b88708037005c194832521da0cb4003800b000a002474a82c905960a74995801916f6066c0c68e81032e38b400d89531d6a457474b8027005a12b475391510b1201f2016cd790aa62f9456d402781e6005c194832521da0cb4003800b000a002474a82c905960a74995801916f6066c0c68e81032e38b400d89531d6605548ae88f300b203a413580331af203e200dceb302aa08b40ac8ead1376036c47f83ef0ec21d9c00088051c1210cc32c88f280330c9400380050115005e005832d001200bc74a400980160c940038009055200ec0028325000e005c0468018802f0c94196832905960a7499586a121da1b2c00b800b0012084c00382a9029e001400d87b103461e243c5878d18921e5400087c905d60bc43748027005a01048d980350ad616dc0c6819b022a132c7498f391c9202643dd875304520f9c79a8f2f0b8212b48e540418dd23844479822d1dca16ec4c540358dd20b5c8d9856b0b6e132c73e402d8f62065c59e802d05ae46cc2db8e7c805b3ee47084027829e068c3c78213007a3f4484b804f00b6065c734401b864a0ca409582c8802f0c9400380050652005c33e817c802f006c0cb819101ba0394005800904260c9400382a9000a00b493380271c46380c7088e0705ae005a016c14f1cee3a3c01a8ede804f006c0028fb8803728040029267064a001c0be8005064a001c19490ed12a600660158052802f014484a877c80031e544df82a9049a0004059400980123ae40058005064a001c00b800500321ec4005814f064a001c196818d032e066c741802d1c66251476580990f761d4c1f383f31d92170476384ad0aa500660058325000e0a441478019031a065c0cd80448033002475c800500160c9400380179cce0b5c0454009864a0ca433e81ef00120014003827b02c601e436d868d0c9a4bc41198fac801335b40028325000e0ca400b8009043e24647d182030032071c00d808d004e1b7c4798e53161602e4031401b82e22972004ceb90016053c0028325000e0ca41968a1305ae399c0c6819703363a0c0168e33128a3b2c84e80990f76035c3a9800907ce0fcc76480f31d8e0114256828f0aa6427a00bc00500160c94194832d00363ae450982d71cce053c592818d032e066c74180171d961eec28f8b1c80370ca410f8325123207bc6b6800b029e00140038a131f46080c0e3801b1ca6009c2f08b08804f0ca437184131f65006e15580d515fe2c4407f81031fd21b6c16f4017800e38cc15483150fb61e5c0389051037a4cac71a4015800e3a5415483150fb61e5c0389051037a4cac74b40098f16009c4df80b31c1900161458285047e002c192800706520cb4020814f002a001400d803d0552084c00b81a30f161e343ca87c900e2075482882f1037a00242b586e926561d2c1c085b70bd23b92013c00705521e2c4df879500e2000482881bd01664cac7084017800a00540058041029e0a2c1428325065a037400b8575004e029432d80a72295009e7018e1b0322381c082819d1c4212644e681351c021dfc0c488191c3e1a442574017808203940058325000e0054002801b055206440a7823f06520cb41328259013a067400b86950d4237a46fc82cb014a471449c81130aa5005e7c083e70ace088c7958f331cee3a3c24c8105026a01ac3be80170f3601c200dcd6d0036039406e80268037399c0c88e831ada053c11f81a311fa1e243c58eb90eea26fc69f8bb520d206747068ecb04ca12642cc8ec6800b006c02d8015001601040a7823f064a001c19480811702001401e82a90096025c06b8fd10702049c0958074800b399c75c8e3305ae035c0028aaa81030a1419280070652246403a40718552084c0e7401b864a0ca41648076802b002c0208289050a0c940038329031a065c0cd80450552015c0058325000e0a141448041031a065c0cd8045055200f4194828b00362e0402d814f065a05548ae8059091a11a426a83810aa64ccc7e880d7161628047238cd71c8a0994041839f0a7216047248c7f002901160a78e331d0600b476580990f7605543a983f300b23b241cc8ec68037065c0c680071232006c02e802c80830cb474a807100160c9400382a905120a1411f8329065a06340cb819b1d0238b475980811d2e1a148288e4f0f261e740aa915d1892206402c848d008a11a426a88ff07024ccc7588ead23de010475a4081a656080c0de84c51c9e05548ae80fd00b101c6005832d1d2a0c9400382a9050a0ca40388b7b123200ea038c00b065a39940a28e9504260c9400382a9047e0bac3e287c70eea1e540e780130265018e71989711c19012e17587c50f8e1dd43ca81cf20a2004c4018e68806b0b5c4ce8050805f0c9400dc01b000d00b67418e33086e394a013ce0d05763b2200dc2a90075002e1948db5065a3a6c00d8e1501e6002c0c88195031a38e47838b731cda035c0d187890eea00b4780800522d6162c0068e5913b6)) (q (ReplayFast.packedGroup 6 0x2ba430f8571105e20dc94c8a78801b2b4c00180170199000e010800d0005001e007850300ca01ca001c00700a600742168003019a0604006d13b000f00ec003811f06161a34029885b201221fc4468019001a00140c0805310b64024446887f0fa6063c611930700462ba200ccb0102423f9c0a64007800e014c010803b061e05ec00f850d0a56149c168815700e6006402f842502ba1b941d9864b0c561fec23484d70d7a0fd41ae84bb00ba121200cc01902f1007e01d8053061e006c010803b00a60c3c02f815d129a1baa00dc181000b0224002401981be001200bc0c7000900260048004802b2f7c00240138f0a0012008c6510009003631780048017112c002400980024432002c003159a033409d4003836e019401040018002000c4d78225065209ec0cd800505120a2c0108139013e049c03b81e313160604077801d07b62e7c2d380eb06de168a002c32d0006066c0028001044a056c01084d3177e01ca002c325000e014c010817d1ffe00aa001c0110002002412f828b047e0cb400589b5044a0c940038329002a25dc0018d53000a38247168039012a02ac05983e70eae1db43bc890d026e393c246800d1d6a004c75b8591252e0d042ef4013875201fa006c04d043626844eb8ead03123ac2001c04d04be08fc5dd87890eea1e7c0068dff00322aac40192510006004c1f38017091a08340fc8fd10b0e0d841c0837d1c35006616b8016801b1e2c4df87890eea02cc00680951006423404b401580220004004825f044a002c1928007065a064400a8067003203742ba8e07033a423470882d700a203143ba8e010f12062434881a680330004004825f065a005450580670322004412b82610512002c4da8225064a001c1948d53000a3a0475680c5020a0fec7279217033a03440c480a91af2154c05d401583220044000800904be08fc0058329065a00540028e091d020414834901b1005005600a8e0711fa005e8468e10802b2eec3c589bf0f121dd40599193001a200c16b908d1d090046000800904be08fc196800b136a399470180dd03461e2c4df80b32326025473181911c5100260058011002a39a4106804f065a39940048e0301ba00e44da8001044a0c9400381a3056e1e2c3c68381137e1dac00b8e29012a276c91b83e7083a0efc73b80fb24ce39f49378911071e39e473a86831ce5005e732819112ae06747318e7b0fc2392c0b080251cf10056846800080230004846800b0022083410d8067002a00240008ee51c22499c76f80171c6a2eec04a878b137e487405a831b1db9005e0058011041a086c77292671dbe361c0378015001200041128329065a03b4149866b0cca06742dc80430a76007a008c01500120cb400589b500020c9419480171902310c5c9801105ae384406e80391b0a36040268001044a0c940038329065a2eec15b87890f160e0462489bf003238d404a87dd242648dc0598c5b0c9e0eb412185f50e861a8a00cc12b12ad005e00a8009065a002c4da8001044a0c940038017060a1ec4149895701a603ec00d8bbb0f1a1f2400c401b809a26d416b908d1c223b7c71a803900622a943868edd0af63b9200bc015009a0024196800b136a00041128325000e0a4400882d7211a384401c80dd17760adc3c583810ed601644868e5502c23b841c883951dbe499c7724011802a0024196800b136a00444bb801705d61f248e94017864a005c003401180160c940038191002200661758017854601e2008c7c50f921dd43c680111f3a381a00ac009065a002c4da8001044a0c940038329000a005c076819105263a040828015100601e40a5877c802b083400a8c431d2d005e19680010016005c106908d1d2d005e1968e09007225dc00b8ead1c5a0254026800100160c9400380c51c9e006475a801b07220e2c758847b1d45006e01c8747236e26fc151921d12aa3a8a00cc32d1d5a382471689770072002c4d0875716fa48da00bc04d000208940058325000e0ca419680fb24ce0a4c75a821b018a393c0748eb11af20e547d44009802e00040058325000e0ca403d80090032006c8468097004e2474014402781ae0cb401382d71dbe2eec3c5876b121a395407485591dc2150c039402780b60cb44da8e69041a009c02a80e91c96492c155904f1cc5009e73b910f0c5215ac32c81ad154a1e3473988410af639f433883930ca616fc62a8bce8037000403d80090032016c00b832d001626d41928007003638a468d80d7005239dc8878f711cd208340138ff1154a0a8c73983590249009e196805501d2392c92582ab170e4312004c07b033a3e0482380090876270400f401b8002005c0058019249601ec01380291402124400d803f01d2393200dca0109223a3c03d8659065a006c1518e910afa04941df80368053499c06c402799ae2f0c699401b9402443c2488f711d0a15f4014401981e621b499e4017865a002c4da80010652354c732800500f6002400b8e2d24963a0408288030efa1f3400c8c8118860a8c74b820d05d5006600588030ef60004194832d002a485c6bc857b24ce3a8c25f8eac802f0cb4000800b064a001c194807b01d2393c48d80ff0fee005610d820d1d6a3a5c2e28f70801303cc1128047013a4792002c9af16f500060058325000e0cb40048e9505520ca402b832d00120c9400580071d2a) (q (ReplayFast.packedGroup 1 0x145cd400180060024578801115a60004066850500262a8a004c00d15f61ab45698003000203342828aa30012002c009868d0b4e00549578d37068e) (ReplayFast.packedGroup 0 0x4001801a8003008400380010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30640 : (runProg 6 (evenMask 217) (s30640,get4 s30640 0) p30640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h79 h91 h95 h96 h106 h109 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30640 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u91 91),(R Z4706 u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2010,(R (R Z5576 u93 93) u127 127),Z2010,Z2010⟩,⟨(R u117 Z2742 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z166 68),Z3880,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1192,(R (R (R (R Z4818 u14 14) u78 78) u93 93) u109 109),Z1192,Z1192⟩,⟨(R (R u106 Z2183 106) u110 110),Z5845,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2918 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4162,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1444 u91 91),(R (R Z5065 u87 87) u109 109),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u46 Z2350 46),Z6176,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3099 u128 128),(R (R Z7717 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R Z4416 u93 93),(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨Z1818,(R Z5382 u109 109),Z1818,Z1818⟩,⟨Z2609,(R (R Z6445 u64 64) u128 128),Z2609,Z2609⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3745,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R (R Z4762 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2033,Z5695,Z2033,Z2033⟩,⟨(R u53 Z2760 53),(R (R Z6882 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3987 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z4847 u14 14) u78 78),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2217,Z5978,Z2217,Z2217⟩,⟨(R u121 Z2941 121),Z7465,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4230 u87 87),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1551 u78 78) u93 93),(R Z5112 u93 93),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨Z2418,Z6242,Z2418,Z2418⟩,⟨(R (R Z3207 u110 110) u128 128),Z7801,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z758,(R Z4522 u109 109),Z758,Z758⟩,⟨(R u68 Z1859 68),(R Z5411 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2662,Z6494,Z2662,Z2662⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3795,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R (R (R Z4780 u14 14) u78 78) u87 87),Z1082,Z1082⟩,⟨Z2062,(R Z5730 u109 109),Z2062,Z2062⟩,⟨(R u53 Z2809 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4018 u14 14) u78 78) u109 109),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1326,(R (R Z4873 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨(R u121 Z2977 121),(R (R Z7530 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4292,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1698 65),(R Z5192 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u46 Z2469 46),Z6320,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3337⟩,⟨⟨(R u65 Z840 65),(R Z4618 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u46 Z1926 46),(R (R Z5463 u91 91) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2690,(R (R Z6565 u64 64) u128 128),Z2690,Z2690⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3837,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1115,(R (R (R Z4798 u14 14) u78 78) u127 127),Z1115,Z1115⟩,⟨Z2083,Z5814,Z2083,Z2083⟩,⟨(R Z2883 u64 64),(R (R Z7172 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4038 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1394,(R (R Z4889 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2278,Z6112,Z2278,Z2278⟩,⟨(R u57 Z3015 57),(R (R Z7626 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4352 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1773,(R (R Z5312 u87 87) u127 127),Z1773,Z1773⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6378,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3384⟩,⟨⟨Z905,Z4656,Z905,Z905⟩,⟨(R Z1974 u110 110),(R (R Z5507 u91 91) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2714,Z6662,Z2714,Z2714⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3718,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z973 4),(R Z4727 u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2016,(R Z5662 u127 127),Z2016,Z2016⟩,⟨(R u117 Z2747 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3884,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1222 96),(R (R (R Z4822 u14 14) u78 78) u93 93),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5859 u127 127),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z2929 57),(R (R Z7352 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4178,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1473 u31 31),(R Z5074 u93 93),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),Z6190,(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,⟨(R Z3103 u128 128),(R (R Z7732 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R Z4482 u109 109),(R u95 (R u79 Z741 79) 95),(R u95 (R u79 Z741 79) 95)⟩,⟨(R u4 Z1828 4),(R Z5395 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,Z6450,Z2623,Z2623⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R Z4766 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2044,Z5699,Z2044,Z2044⟩,⟨(R u117 Z2780 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z3993 u14 14) u78 78) u93 93),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1299,(R (R Z4852 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2222,Z6006,Z2222,Z2222⟩,⟨(R u121 Z2945 121),Z7474,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4248 u87 87),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5157 u109 109),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u79 Z2436 79),Z6266,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7821,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4543,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1864 68),(R (R Z5419 u91 91) u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2667,Z6512,Z2667,Z2667⟩,Z3530⟩⟩,⟨⟨⟨Z88,Z3805,Z88,Z88⟩,⟨Z1090,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1090,Z1090⟩,⟨Z2067,(R Z5752 u127 127),Z2067,Z2067⟩,⟨(R u53 Z2819 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z281,(R (R Z4023 u14 14) u78 78),Z281,Z281⟩,⟨Z1335,(R (R (R Z4877 u14 14) u78 78) u109 109),Z1335,Z1335⟩,⟨(R Z2264 u42 42),Z6074,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2981 121),(R (R Z7556 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4302,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1734 u42 42),(R Z5266 u87 87),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2487,Z6338,Z2487,Z2487⟩,Z3352⟩,⟨⟨Z859,(R Z4626 u109 109),Z859,Z859⟩,⟨Z1937,(R Z5479 u91 91),Z1937,Z1937⟩,⟨Z2697,Z6602,Z2697,Z2697⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3858,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1124,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1124,Z1124⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5821 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2897,(R (R Z7226 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4042 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1410,(R (R (R Z4893 u14 14) u78 78) u127 127),Z1410,Z1410⟩,⟨(R u106 Z2282 106),Z6130,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3052,(R (R Z7642 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z595,(R Z4364 u91 91),Z595,Z595⟩,⟨Z1789,(R Z5320 u91 91),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6394,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3412⟩,⟨⟨Z914,(R Z4672 u127 127),Z914,Z914⟩,⟨Z1981,(R Z5526 u93 93),Z1981,Z1981⟩,⟨Z2718,(R (R Z6672 u64 64) u128 128),Z2718,Z2718⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R (R Z4752 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2025,(R Z5683 u109 109),Z2025,Z2025⟩,⟨(R u117 Z2751 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3963,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1228 96),(R (R Z4838 u14 14) u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2193,(R Z5867 u127 127),Z2193,Z2193⟩,⟨(R u121 Z2933 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4190 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1509,(R Z5087 u127 127),Z1509,Z1509⟩,⟨Z2403,Z6212,Z2403,Z2403⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7756,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),Z4496,(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨(R u4 Z1836 4),Z5403,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2645,Z6474,Z2645,Z2645⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R (R (R Z4770 u14 14) u78 78) u87 87) u93 93),Z1023,Z1023⟩,⟨Z2053,Z5718,Z2053,Z2053⟩,⟨(R u117 Z2784 117),Z6956,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z228,(R (R Z4001 u14 14) u78 78),Z228,Z228⟩,⟨Z1305,(R (R Z4856 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2233,Z6022,Z2233,Z2233⟩,⟨(R u57 Z2950 57),(R (R Z7482 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z503,(R Z4258 u93 93),Z503,Z503⟩,⟨(R u96 Z1644 96),Z5176,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u46 Z2455 46),(R (R Z6290 u64 64) u128 128),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3317,(R (R Z7836 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z791 79),(R Z4552 u127 127),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u53 Z1879 53),(R Z5443 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2675,(R (R Z6529 u64 64) u128 128),Z2675,Z2675⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1096,(R (R Z4790 u14 14) u78 78),Z1096,Z1096⟩,⟨Z2073,(R Z5793 u109 109),Z2073,Z2073⟩,⟨(R u117 Z2833 117),Z7093,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z4027 u14 14) u78 78),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1339,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1339,Z1339⟩,⟨(R Z2268 u42 42),Z6094,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3001 57),Z7576,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4310 u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u106 Z1743 106),(R (R Z5290 u87 87) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2502 u110 110),(R (R Z6346 u64 64) u128 128),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3359⟩,⟨⟨Z887,(R Z4634 u109 109),Z887,Z887⟩,⟨Z1954,(R (R Z5493 u91 91) u127 127),Z1954,Z1954⟩,⟨Z2703,(R (R Z6628 u64 64) u128 128),Z2703,Z2703⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3866,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1128,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1128,Z1128⟩,⟨(R u121 Z2125 121),(R (R Z5827 u109 109) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2906 u128 128),(R (R Z7256 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4048 u14 14) u78 78) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z4897 u14 14) u78 78) u127 127),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2293,Z6150,Z2293,Z2293⟩,⟨(R Z3075 u64 64),(R (R Z7672 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4368 u91 91) u127 127),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1802,(R Z5333 u93 93),Z1802,Z1802⟩,⟨Z2581,Z6406,Z2581,Z2581⟩,Z3418⟩,⟨⟨Z926,Z4682,Z926,Z926⟩,⟨Z1990,(R (R Z5534 u93 93) u109 109),Z1990,Z1990⟩,⟨(R u53 Z2729 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R (R Z4757 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2029,Z5691,Z2029,Z2029⟩,⟨(R u53 Z2755 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z3982 u14 14) u78 78) u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1242 57),(R (R Z4843 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z5962,Z2207,Z2207⟩,⟨(R u121 Z2937 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4206 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1537 96),(R (R Z5101 u91 91) u127 127),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2409,(R (R Z6230 u64 64) u128 128),Z2409,Z2409⟩,⟨Z3158,Z7766,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z749 79),Z4506,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1851 68),(R Z5407 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2658,(R (R Z6489 u64 64) u128 128),Z2658,Z2658⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3786,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z4776 u14 14) u78 78) u87 87) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2058,Z5723,Z2058,Z2058⟩,⟨(R u117 Z2788 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4005 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1315,(R (R Z4869 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2238,Z6034,Z2238,Z2238⟩,⟨(R u121 Z2973 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4282 u109 109),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1659,Z5185,Z1659,Z1659⟩,⟨Z2461,Z6302,Z2461,Z2461⟩,⟨Z3325,(R (R Z7852 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u96 Z803 96),Z4598,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 Z1907 117),(R Z5452 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2681,Z6548,Z2681,Z2681⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,(R (R Z4794 u14 14) u78 78),Z1105,Z1105⟩,⟨Z2079,Z5798,Z2079,Z2079⟩,⟨Z2859,(R (R Z7127 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4034 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1361,(R (R Z4885 u14 14) u78 78),Z1361,Z1361⟩,⟨Z2273,Z6102,Z2273,Z2273⟩,⟨(R u57 Z3011 57),Z7594,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4340 u91 91) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u106 Z1755 106),(R Z5305 u87 87),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6358,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3376⟩,⟨⟨Z897,(R Z4644 u109 109),Z897,Z897⟩,⟨Z1966,(R Z5501 u91 91),Z1966,Z1966⟩,⟨Z2707,Z6646,Z2707,Z2707⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3875,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1155 u31 31),(R (R (R (R Z4812 u14 14) u78 78) u91 91) u127 127),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 Z2176 106),Z5839,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2910 u128 128),(R (R Z7286 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4130 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1435,(R (R Z4901 u14 14) u78 78),Z1435,Z1435⟩,⟨(R u46 Z2304 46),(R (R Z6166 u64 64) u128 128),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3092,(R (R Z7687 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z733 79),(R Z4400 u93 93),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1814,Z5359,Z1814,Z1814⟩,⟨Z2601,Z6428,Z2601,Z2601⟩,Z3425⟩,⟨⟨Z941,(R Z4690 u127 127),Z941,Z941⟩,⟨Z2005,(R Z5557 u93 93),Z2005,Z2005⟩,⟨(R u117 Z2738 117),(R (R Z6708 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4708 u127 127),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2012,(R (R Z5586 u93 93) u127 127),Z2012,Z2012⟩,⟨(R u117 Z2743 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z167 68),Z3881,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1208 u32 32),(R (R (R Z4819 u14 14) u78 78) u93 93),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5849 u127 127),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2920 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4166,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1455,(R Z5069 u87 87),Z1455,Z1455⟩,⟨(R u46 Z2351 46),Z6178,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3100 u128 128),(R (R Z7722 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4418 u93 93) u127 127),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1822 4),Z5383,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2610,(R (R Z6446 u64 64) u128 128),Z2610,Z2610⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3749,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R (R Z4763 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2035,Z5696,Z2035,Z2035⟩,⟨(R u53 Z2761 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3988 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1288,(R (R (R Z4848 u14 14) u78 78) u127 127),Z1288,Z1288⟩,⟨Z2219,Z5982,Z2219,Z2219⟩,⟨(R u121 Z2942 121),(R (R Z7467 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4234 u87 87),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5113 u93 93),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R Z2423 u15 15),Z6246,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7806,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4528,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1860 68),Z5412,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2663,Z6502,Z2663,Z2663⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3797,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1084,(R (R (R Z4781 u14 14) u78 78) u87 87),Z1084,Z1084⟩,⟨Z2064,(R (R Z5731 u109 109) u127 127),Z2064,Z2064⟩,⟨(R u53 Z2810 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4019 u14 14) u78 78) u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1328,(R (R Z4874 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2247,Z6050,Z2247,Z2247⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7543,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4294,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1700 65),(R Z5202 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z6322,Z2472,Z2472⟩,Z3339⟩,⟨⟨(R u65 Z843 65),(R Z4620 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u46 Z1929 46),(R (R Z5473 u91 91) u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2692,(R (R Z6566 u64 64) u128 128),Z2692,Z2692⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3839,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1116,(R (R (R (R Z4799 u14 14) u78 78) u91 91) u93 93),Z1116,Z1116⟩,⟨(R u57 Z2095 57),(R Z5816 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2891,(R (R Z7187 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4039 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1398,(R (R Z4890 u14 14) u78 78),Z1398,Z1398⟩,⟨(R u106 Z2279 106),Z6114,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z3027 121),(R (R Z7631 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4354 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1782,(R (R Z5313 u91 91) u93 93),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6380,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3385⟩,⟨⟨Z908,Z4660,Z908,Z908⟩,⟨(R Z1975 u110 110),(R (R Z5508 u91 91) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2715,Z6666,Z2715,Z2715⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R Z4730 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2021,Z5675,Z2021,Z2021⟩,⟨(R u117 Z2748 117),Z6803,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3885,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1223 96),(R (R (R Z4823 u14 14) u78 78) u93 93),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5861 u127 127),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2930 121),Z7359,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4182,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1500,Z5076,Z1500,Z1500⟩,⟨(R u46 (R (R Z2374 u14 14) u42 42) 46),Z6194,(R u46 (R (R Z2374 u14 14) u42 42) 46),(R u46 (R (R Z2374 u14 14) u42 42) 46)⟩,⟨(R Z3104 u128 128),(R (R Z7747 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u79 Z742 79),Z4490,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1831 4),(R (R Z5396 u109 109) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2634,Z6454,Z2634,Z2634⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4767 u14 14) u78 78) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2046,(R Z5701 u127 127),Z2046,Z2046⟩,⟨(R u117 Z2781 117),Z6943,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z3994 u14 14) u78 78) u93 93),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1300,(R (R Z4853 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2223,Z6010,Z2223,Z2223⟩,⟨Z2946,Z7476,Z2946,Z2946⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4250 u87 87) u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5164 u127 127),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u79 Z2445 79),Z6270,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z7822 u64 64) u128 128),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4546,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1871,(R (R Z5424 u91 91) u93 93),Z1871,Z1871⟩,⟨Z2668,Z6514,Z2668,Z2668⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3806,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1092,(R (R (R Z4785 u14 14) u78 78) u93 93),Z1092,Z1092⟩,⟨Z2070,(R Z5789 u109 109),Z2070,Z2070⟩,⟨(R u53 Z2820 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4024 u14 14) u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1336,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1336,Z1336⟩,⟨(R Z2265 u42 42),Z6078,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7565 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4303,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1735,(R Z5278 u87 87),Z1735,Z1735⟩,⟨Z2489,Z6340,Z2489,Z2489⟩,Z3353⟩,⟨⟨Z864,(R Z4628 u109 109),Z864,Z864⟩,⟨(R u46 Z1939 46),(R (R Z5480 u91 91) u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2699,Z6606,Z2699,Z2699⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3859,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1125,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z1125,Z1125⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5822 u109 109) u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2898,(R (R Z7237 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4043 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1415 u32 32),(R (R Z4894 u14 14) u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2284 106),Z6142,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3072,Z7649,Z3072,Z3072⟩⟩,⟨⟨Z599,(R (R Z4365 u91 91) u127 127),Z599,Z599⟩,⟨Z1790,(R Z5325 u91 91),Z1790,Z1790⟩,⟨Z2560,(R (R Z6398 u64 64) u128 128),Z2560,Z2560⟩,Z3413⟩,⟨⟨Z915,Z4674,Z915,Z915⟩,⟨Z1982,(R Z5528 u93 93),Z1982,Z1982⟩,⟨(R u53 Z2721 53),Z6678,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2026,Z5687,Z2026,Z2026⟩,⟨(R u117 Z2752 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z175,Z3967,Z175,Z175⟩,⟨(R Z1231 u87 87),(R (R Z4840 u14 14) u78 78),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2194,(R Z5868 u127 127),Z2194,Z2194⟩,⟨(R u121 Z2934 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4194 u87 87) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1518,(R (R Z5088 u91 91) u93 93),Z1518,Z1518⟩,⟨Z2404,Z6214,Z2404,Z2404⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7758 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4498,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1837 4),Z5404,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2646,Z6482,Z2646,Z2646⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4772 u14 14) u78 78) u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2055,Z5719,Z2055,Z2055⟩,⟨(R u117 Z2785 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4002 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1310,(R (R Z4857 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2235,(R (R Z6026 u64 64) u128 128),Z2235,Z2235⟩,⟨(R u57 Z2951 57),(R (R Z7487 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4266,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1646 96),(R Z5177 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u46 Z2456 46),(R (R Z6292 u64 64) u128 128),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3319,(R (R Z7841 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4590 u109 109),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u53 Z1885 53),(R (R Z5446 u91 91) u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2677,(R (R Z6530 u64 64) u128 128),Z2677,Z2677⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,(R (R (R Z4791 u14 14) u78 78) u109 109),Z1098,Z1098⟩,⟨Z2076,(R Z5794 u109 109),Z2076,Z2076⟩,⟨(R u117 Z2835 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z334,(R (R Z4028 u14 14) u78 78),Z334,Z334⟩,⟨Z1340,(R (R (R (R Z4882 u14 14) u78 78) u109 109) u127 127),Z1340,Z1340⟩,⟨(R u106 Z2269 106),(R (R Z6097 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3002 57),(R (R Z7577 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4328 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u106 Z1746 106),(R Z5293 u87 87),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6348 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3372⟩,⟨⟨Z888,(R Z4638 u109 109),Z888,Z888⟩,⟨Z1957,(R Z5494 u91 91),Z1957,Z1957⟩,⟨Z2704,Z6630,Z2704,Z2704⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3868,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1135,(R (R (R Z4809 u14 14) u78 78) u91 91),Z1135,Z1135⟩,⟨(R u106 Z2164 106),(R (R Z5836 u109 109) u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2907 u128 128),(R (R Z7271 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4122 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1431 96),(R (R Z4898 u14 14) u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 Z2297 46),Z6158,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3086,(R (R Z7677 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4374 u93 93),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1803,(R Z5334 u93 93),Z1803,Z1803⟩,⟨Z2582,Z6418,Z2582,Z2582⟩,Z3420⟩,⟨⟨Z928,Z4683,Z928,Z928⟩,⟨Z1995,(R Z5540 u93 93),Z1995,Z1995⟩,⟨(R u53 Z2732 53),Z6702,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R (R Z4759 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2030,(R Z5692 u127 127),Z2030,Z2030⟩,⟨(R u53 Z2756 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z193 1),(R (R (R Z3984 u14 14) u78 78) u87 87),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u57 Z1248 57),(R (R Z4844 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z5966,Z2210,Z2210⟩,⟨(R u121 Z2938 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z436,(R Z4210 u87 87),Z436,Z436⟩,⟨(R u96 Z1539 96),(R Z5103 u93 93),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2412,(R (R Z6232 u64 64) u128 128),Z2412,Z2412⟩,⟨(R Z3180 u64 64),(R (R Z7767 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R Z4510 u127 127),(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨(R u68 Z1853 68),Z5408,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2659,(R (R Z6490 u64 64) u128 128),Z2659,Z2659⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3787,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4777 u14 14) u78 78) u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2059,(R Z5724 u127 127),Z2059,Z2059⟩,⟨(R u117 Z2789 117),Z6998,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z258,(R (R Z4008 u14 14) u78 78),Z258,Z258⟩,⟨Z1316,(R (R Z4870 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2239,Z6038,Z2239,Z2239⟩,⟨(R u121 Z2974 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4286,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u1 Z1663 1),(R Z5186 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z6306,Z2463,Z2463⟩,Z3327⟩,⟨⟨(R u96 Z804 96),Z4610,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 Z1909 117),(R (R Z5453 u91 91) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2683,Z6550,Z2683,Z2683⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3830,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1110,(R (R Z4795 u14 14) u78 78),Z1110,Z1110⟩,⟨Z2080,Z5800,Z2080,Z2080⟩,⟨Z2878,Z7134,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4035 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1363 u31 31),(R (R Z4886 u14 14) u78 78),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2274,Z6106,Z2274,Z2274⟩,⟨(R u57 Z3012 57),(R (R Z7596 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4344 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1761,(R (R Z5306 u87 87) u127 127),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6362,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3378⟩,⟨⟨Z899,Z4650,Z899,Z899⟩,⟨(R Z1971 u110 110),(R (R Z5502 u91 91) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2709,(R (R Z6650 u64 64) u128 128),Z2709,Z2709⟩,Z3601⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3876,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1182,(R (R (R Z4814 u14 14) u78 78) u93 93),Z1182,Z1182⟩,⟨(R u106 Z2177 106),Z5841,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2911 u128 128),(R (R Z7291 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4134 u93 93),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1436,(R (R (R Z4902 u14 14) u78 78) u127 127),Z1436,Z1436⟩,⟨Z2308,(R (R Z6168 u64 64) u128 128),Z2308,Z2308⟩,⟨Z3093,Z7694,Z3093,Z3093⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z4402 u93 93),(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨Z1815,(R Z5362 u127 127),Z1815,Z1815⟩,⟨Z2602,Z6430,Z2602,Z2602⟩,Z3427⟩,⟨⟨Z947,(R Z4692 u127 127),Z947,Z947⟩,⟨Z2007,(R (R Z5559 u93 93) u109 109),Z2007,Z2007⟩,⟨(R u117 Z2739 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z969 u87 87) u91 91),Z4714,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2013,Z5656,Z2013,Z2013⟩,⟨(R u117 Z2744 117),Z6767,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3882,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1219 96),(R (R (R Z4820 u14 14) u78 78) u93 93),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5852 u127 127),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z2922 57),(R (R Z7331 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4170,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u31 31),(R (R Z5072 u87 87) u127 127),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u46 Z2356 46),Z6182,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z3101 u128 128),(R (R Z7726 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),Z4470,(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨(R u4 Z1825 4),(R Z5389 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2611,(R (R Z6447 u64 64) u128 128),Z2611,Z2611⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3753,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R Z4764 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2038,(R Z5697 u127 127),Z2038,Z2038⟩,⟨(R u53 Z2762 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1289,(R (R Z4850 u14 14) u78 78),Z1289,Z1289⟩,⟨Z2220,Z5986,Z2220,Z2220⟩,⟨(R u121 Z2943 121),Z7471,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4238 u87 87),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z5114 u93 93) u127 127),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2432,Z6250,Z2432,Z2432⟩,⟨(R Z3209 u110 110),(R (R Z7816 u64 64) u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4530,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u68 Z1862 68),(R Z5414 u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2665,Z6506,Z2665,Z2665⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3801,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1087,(R (R (R Z4782 u14 14) u78 78) u87 87),Z1087,Z1087⟩,⟨Z2065,(R Z5737 u127 127),Z2065,Z2065⟩,⟨(R u53 Z2817 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z277,(R (R (R Z4020 u14 14) u78 78) u109 109),Z277,Z277⟩,⟨Z1329,(R (R (R Z4875 u14 14) u78 78) u127 127),Z1329,Z1329⟩,⟨Z2248,Z6054,Z2248,Z2248⟩,⟨(R u121 Z2979 121),(R (R Z7545 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4296,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1706,(R (R Z5207 u87 87) u127 127),Z1706,Z1706⟩,⟨(R Z2479 u64 64),Z6326,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3341⟩,⟨⟨(R u65 Z849 65),(R Z4622 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R Z5476 u91 91),Z1931,Z1931⟩,⟨Z2693,(R (R Z6567 u64 64) u128 128),Z2693,Z2693⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3841,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1118,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1118,Z1118⟩,⟨(R u57 Z2097 57),(R Z5817 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2892,(R (R Z7201 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4040 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1403,(R (R Z4891 u14 14) u78 78),Z1403,Z1403⟩,⟨(R u106 Z2280 106),Z6118,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z3028 121),(R (R Z7632 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4358 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1787,(R Z5315 u91 91),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6382,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3386⟩,⟨⟨Z911,Z4666,Z911,Z911⟩,⟨(R Z1976 u110 110),(R Z5521 u93 93),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2716,(R (R Z6669 u64 64) u128 128),Z2716,Z2716⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3721,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R Z4732 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2022,(R Z5680 u109 109),Z2022,Z2022⟩,⟨(R u117 Z2749 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3886,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1224,(R (R (R Z4824 u14 14) u78 78) u93 93),Z1224,Z1224⟩,⟨Z2189,(R Z5862 u127 127),Z2189,Z2189⟩,⟨(R u121 Z2931 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4184,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1505,Z5079,Z1505,Z1505⟩,⟨Z2401,Z6206,Z2401,Z2401⟩,⟨Z3105,Z7751,Z3105,Z3105⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),Z4492,(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨(R u4 Z1833 4),Z5398,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2635,Z6466,Z2635,Z2635⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z4768 u14 14) u78 78) u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2047,(R Z5704 u127 127),Z2047,Z2047⟩,⟨(R u117 Z2782 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z3995 u14 14) u78 78) u93 93),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1302,(R (R Z4854 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2224,Z6018,Z2224,Z2224⟩,⟨(R u57 Z2947 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4252 u87 87) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5170 u109 109),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6274,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7831 u64 64) u128 128),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4548,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u53 Z1874 53),(R (R Z5429 u91 91) u93 93),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2670,Z6522,Z2670,Z2670⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3808,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,(R (R Z4787 u14 14) u78 78),Z1093,Z1093⟩,⟨Z2071,(R Z5790 u109 109),Z2071,Z2071⟩,⟨(R u53 Z2821 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4025 u14 14) u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1337,(R (R (R Z4879 u14 14) u78 78) u109 109),Z1337,Z1337⟩,⟨(R Z2266 u42 42),Z6082,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z2999,(R (R Z7566 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z561 4),Z4306,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1736 u42 42),(R Z5283 u87 87),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2498,Z6342,Z2498,Z2498⟩,Z3355⟩,⟨⟨Z882,(R Z4630 u109 109),Z882,Z882⟩,⟨(R u46 Z1942 46),(R (R Z5486 u91 91) u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2700,Z6622,Z2700,Z2700⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3860,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1126,(R (R (R Z4806 u14 14) u78 78) u91 91),Z1126,Z1126⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5823 u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2901,(R (R Z7247 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4044 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1418,(R (R Z4895 u14 14) u78 78),Z1418,Z1418⟩,⟨Z2285,Z6146,Z2285,Z2285⟩,⟨(R Z3073 u64 64),(R (R Z7651 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4366 u91 91) u127 127),Z618,Z618⟩,⟨Z1796,(R (R Z5326 u91 91) u127 127),Z1796,Z1796⟩,⟨Z2576,(R (R Z6400 u64 64) u128 128),Z2576,Z2576⟩,Z3415⟩,⟨⟨Z916,Z4676,Z916,Z916⟩,⟨Z1984,(R Z5530 u93 93),Z1984,Z1984⟩,⟨(R u53 Z2725 53),Z6682,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4754 u14 14) u78 78) u93 93),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2027,Z5688,Z2027,Z2027⟩,⟨Z2753,(R (R Z6838 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z3978 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1235,Z1235⟩,⟨Z2196,Z5954,Z2196,Z2196⟩,⟨(R u121 Z2935 121),(R (R Z7410 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4196 u87 87) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5094 u91 91) u109 109),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2406,Z6222,Z2406,Z2406⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7760,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),Z4502,(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨(R u4 Z1838 4),Z5405,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2648,Z6484,Z2648,Z2648⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4773 u14 14) u78 78) u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2056,Z5720,Z2056,Z2056⟩,⟨(R u117 Z2786 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4003 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1311,(R (R (R Z4858 u14 14) u78 78) u127 127),Z1311,Z1311⟩,⟨Z2236,(R (R Z6028 u64 64) u128 128),Z2236,Z2236⟩,⟨(R u57 Z2953 57),(R (R Z7488 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4270,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1649 96),Z5181,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u46 Z2458 46),Z6298,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3321,(R (R Z7842 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z793 79),Z4594,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u117 Z1900 117),(R Z5447 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2678,(R (R Z6532 u64 64) u128 128),Z2678,Z2678⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R (R Z4792 u14 14) u78 78),Z1101,Z1101⟩,⟨Z2077,(R (R Z5795 u109 109) u127 127),Z2077,Z2077⟩,⟨(R u117 Z2844 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4031 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1344,(R (R Z4883 u14 14) u78 78),Z1344,Z1344⟩,⟨(R u106 Z2270 106),(R (R Z6098 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3003 57),Z7586,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4334 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u106 Z1749 106),(R Z5296 u87 87),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6350,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3373⟩,⟨⟨Z890,(R Z4639 u109 109),Z890,Z890⟩,⟨Z1962,(R (R Z5498 u91 91) u127 127),Z1962,Z1962⟩,⟨Z2705,Z6634,Z2705,Z2705⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3873,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1151 u31 31),(R (R (R Z4810 u14 14) u78 78) u91 91),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u106 Z2166 106),(R (R Z5837 u109 109) u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2908,(R (R Z7277 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z373 68),Z4126,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1432 96),(R (R Z4899 u14 14) u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u46 Z2299 46),Z6160,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3087,(R (R Z7681 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z4396 u93 93),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1808,(R Z5338 u93 93),Z1808,Z1808⟩,⟨Z2585,Z6422,Z2585,Z2585⟩,Z3422⟩,⟨⟨Z935,Z4686,Z935,Z935⟩,⟨Z1998,(R (R Z5551 u93 93) u109 109),Z1998,Z1998⟩,⟨(R u53 Z2736 53),(R (R Z6705 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2031,Z5693,Z2031,Z2031⟩,⟨(R u53 Z2757 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3985 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),(R (R Z4845 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2214,Z5970,Z2214,Z2214⟩,⟨(R u121 Z2939 121),Z7450,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z440,(R Z4220 u87 87),Z440,Z440⟩,⟨(R u96 Z1541 96),(R (R Z5107 u93 93) u109 109),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2413,Z6234,Z2413,Z2413⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7768 u64 64) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),Z4518,(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨(R u68 Z1854 68),Z5409,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2660,(R (R Z6491 u64 64) u128 128),Z2660,Z2660⟩,Z3496⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3789,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R (R Z4778 u14 14) u78 78) u87 87),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2060,(R Z5725 u109 109),Z2060,Z2060⟩,⟨(R u53 Z2807 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z264,(R (R Z4016 u14 14) u78 78),Z264,Z264⟩,⟨Z1317,(R (R Z4871 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2240,Z6042,Z2240,Z2240⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7521 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4290,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u1 Z1677 1),(R Z5189 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u46 Z2465 46),Z6308,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3331⟩,⟨⟨Z811,Z4614,Z811,Z811⟩,⟨(R u117 Z1913 117),(R (R Z5456 u91 91) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2684,Z6557,Z2684,Z2684⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3833,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1113,(R (R Z4796 u14 14) u78 78),Z1113,Z1113⟩,⟨Z2081,(R Z5801 u127 127),Z2081,Z2081⟩,⟨(R Z2880 u64 64),(R (R Z7136 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4036 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1364 u31 31),(R (R Z4887 u14 14) u78 78),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2275,Z6109,Z2275,Z2275⟩,⟨(R u57 Z3013 57),(R (R Z7611 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4346 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1765,(R Z5308 u87 87),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6364,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3380⟩,⟨⟨Z901,Z4652,Z901,Z901⟩,⟨(R Z1972 u110 110),(R (R Z5505 u91 91) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2710,(R (R Z6652 u64 64) u128 128),Z2710,Z2710⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3877,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1186,(R (R (R Z4815 u14 14) u78 78) u93 93),Z1186,Z1186⟩,⟨(R u106 Z2178 106),(R Z5842 u127 127),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2914 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z387,Z4142,Z387,Z387⟩,⟨(R u96 Z1438 96),(R (R (R Z4903 u14 14) u78 78) u127 127),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2313,Z6170,Z2313,Z2313⟩,⟨Z3094,(R (R Z7696 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z735 79),(R Z4406 u93 93),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1816,Z5368,Z1816,Z1816⟩,⟨Z2607,Z6438,Z2607,Z2607⟩,Z3428⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z4702,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2008,(R (R Z5564 u93 93) u109 109),Z2008,Z2008⟩,⟨(R u117 Z2740 117),Z6721,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3701,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,Z4722,Z970,Z970⟩,⟨Z2014,Z5659,Z2014,Z2014⟩,⟨(R u117 Z2745 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3883,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1221,(R (R (R Z4821 u14 14) u78 78) u93 93),Z1221,Z1221⟩,⟨(R u106 Z2186 106),(R Z5856 u127 127),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2927 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4174,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1472,(R Z5073 u91 91),Z1472,Z1472⟩,⟨(R u46 Z2362 46),Z6186,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3102,(R (R Z7731 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u79 Z740 79),Z4478,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u4 Z1827 4),(R Z5390 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2613,(R (R Z6448 u64 64) u128 128),Z2613,Z2613⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R (R Z4765 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2042,Z5698,Z2042,Z2042⟩,⟨(R u53 Z2763 53),Z6910,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1290,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1290,Z1290⟩,⟨Z2221,Z6002,Z2221,Z2221⟩,⟨(R u121 Z2944 121),(R (R Z7473 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4246 u87 87),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5146,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u79 Z2434 79),Z6254,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R Z3232 u64 64),(R (R Z7817 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4532,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1863 68),(R Z5417 u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,Z6510,Z2666,Z2666⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3803,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,(R (R (R (R Z4783 u14 14) u78 78) u87 87) u127 127),Z1088,Z1088⟩,⟨Z2066,(R Z5751 u127 127),Z2066,Z2066⟩,⟨(R u53 Z2818 53),(R (R Z7035 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4021 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1331,(R (R (R Z4876 u14 14) u78 78) u109 109),Z1331,Z1331⟩,⟨(R Z2263 u42 42),Z6058,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7551 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4298,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1712,(R Z5261 u87 87),Z1712,Z1712⟩,⟨Z2485,Z6330,Z2485,Z2485⟩,Z3351⟩,⟨⟨(R u65 Z851 65),(R Z4624 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u46 Z1935 46),(R Z5478 u91 91),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2694,(R (R Z6568 u64 64) u128 128),Z2694,Z2694⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3854,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1123,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1123,Z1123⟩,⟨(R Z2105 u42 42),(R Z5819 u109 109),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2895,(R (R Z7214 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4041 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1404,(R (R Z4892 u14 14) u78 78),Z1404,Z1404⟩,⟨(R u106 Z2281 106),Z6126,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z3039 121),Z7641,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4362 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1788,(R (R Z5319 u91 91) u109 109),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6390,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3390⟩,⟨⟨Z913,Z4668,Z913,Z913⟩,⟨Z1977,(R Z5525 u93 93),Z1977,Z1977⟩,⟨Z2717,(R (R Z6670 u64 64) u128 128),Z2717,Z2717⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4751 u14 14) u78 78) u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2024,(R Z5681 u109 109),Z2024,Z2024⟩,⟨(R u117 Z2750 117),Z6808,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z3895 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1226 96),(R (R (R (R Z4825 u14 14) u78 78) u93 93) u127 127),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2191,(R Z5865 u127 127),Z2191,Z2191⟩,⟨(R u121 Z2932 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4186 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1507,Z5082,Z1507,Z1507⟩,⟨Z2402,Z6210,Z2402,Z2402⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7753 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4494,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1834 4),(R Z5402 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2639,Z6470,Z2639,Z2639⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z4769 u14 14) u78 78) u87 87) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2052,(R Z5717 u109 109),Z2052,Z2052⟩,⟨(R u117 Z2783 117),Z6946,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z225,(R (R (R Z3996 u14 14) u78 78) u93 93),Z225,Z225⟩,⟨Z1303,(R (R Z4855 u14 14) u78 78),Z1303,Z1303⟩,⟨Z2230,Z6020,Z2230,Z2230⟩,⟨(R u57 Z2948 57),Z7480,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,(R Z4254 u91 91),Z493,Z493⟩,⟨(R u96 Z1643 96),(R (R Z5171 u109 109) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2454,Z6286,Z2454,Z2454⟩,⟨(R Z3237 u31 31),(R (R Z7832 u64 64) u128 128),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4550 u127 127),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u53 Z1877 53),(R (R (R Z5430 u91 91) u93 93) u127 127),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2671,Z6526,Z2671,Z2671⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3809,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1095,(R (R Z4788 u14 14) u78 78),Z1095,Z1095⟩,⟨Z2072,(R Z5792 u109 109),Z2072,Z2072⟩,⟨(R u53 Z2822 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4026 u14 14) u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1338,(R (R (R Z4880 u14 14) u78 78) u109 109),Z1338,Z1338⟩,⟨Z2267,Z6090,Z2267,Z2267⟩,⟨(R u57 Z3000 57),Z7567,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4308,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1737 u42 42),(R (R Z5285 u87 87) u109 109),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z6345 u64 64) u128 128),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3357⟩,⟨⟨Z885,(R Z4632 u109 109),Z885,Z885⟩,⟨(R u46 Z1944 46),(R Z5492 u91 91),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨Z2701,(R (R Z6626 u64 64) u128 128),Z2701,Z2701⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3861,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1127,(R (R (R Z4807 u14 14) u78 78) u91 91),Z1127,Z1127⟩,⟨(R u121 Z2123 121),(R Z5826 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2904,Z7254,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4046 u14 14) u78 78) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1419 u32 32),(R (R Z4896 u14 14) u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2287,Z6148,Z2287,Z2287⟩,⟨(R Z3074 u64 64),(R (R Z7666 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z619,(R (R Z4367 u91 91) u127 127),Z619,Z619⟩,⟨Z1799,(R Z5328 u93 93),Z1799,Z1799⟩,⟨Z2577,Z6402,Z2577,Z2577⟩,Z3417⟩,⟨⟨Z917,Z4678,Z917,Z917⟩,⟨Z1986,(R (R Z5531 u93 93) u127 127),Z1986,Z1986⟩,⟨(R u53 Z2726 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3730,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R (R Z4756 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2028,Z5689,Z2028,Z2028⟩,⟨(R u53 Z2754 53),Z6845,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z3980 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),(R (R Z4842 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z5958,Z2198,Z2198⟩,⟨(R u121 Z2936 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4198 u87 87) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5100 u91 91),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2407,Z6226,Z2407,Z2407⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7762 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),Z4504,(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨(R u68 Z1848 68),Z5406,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2649,Z6486,Z2649,Z2649⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3784,Z35,Z35⟩,⟨(R u53 Z1038 53),(R (R (R Z4775 u14 14) u78 78) u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2057,Z5722,Z2057,Z2057⟩,⟨(R u117 Z2787 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4004 u14 14) u78 78),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1312,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1312,Z1312⟩,⟨Z2237,Z6030,Z2237,Z2237⟩,⟨(R u57 Z2955 57),Z7494,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4272,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5182 u127 127),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2459,Z6300,Z2459,Z2459⟩,⟨Z3323,(R (R Z7847 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4596,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u117 Z1903 117),(R Z5450 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2680,Z6546,Z2680,Z2680⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3828,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1103,(R (R Z4793 u14 14) u78 78),Z1103,Z1103⟩,⟨Z2078,Z5796,Z2078,Z2078⟩,⟨(R (R Z2857 u87 87) u127 127),(R (R Z7117 u64 64) u128 128),(R (R Z2857 u87 87) u127 127),(R (R Z2857 u87 87) u127 127)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4032 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1349,(R (R Z4884 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u106 Z2271 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3010 57),(R (R Z7587 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4336 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u106 Z1752 106),(R (R Z5302 u87 87) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2505 u128 128),Z6354,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3375⟩,⟨⟨Z895,(R Z4642 u109 109),Z895,Z895⟩,⟨Z1963,(R Z5500 u91 91),Z1963,Z1963⟩,⟨Z2706,Z6642,Z2706,Z2706⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3874,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1153 u31 31),(R (R (R Z4811 u14 14) u78 78) u91 91),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u106 Z2171 106),Z5838,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2909 u128 128),(R (R Z7282 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4127,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1433 96),(R (R (R Z4900 u14 14) u78 78) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u46 Z2302 46),Z6162,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3088,(R (R Z7686 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z732 79),(R Z4398 u93 93),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1813,(R (R Z5339 u93 93) u127 127),Z1813,Z1813⟩,⟨Z2598,Z6426,Z2598,Z2598⟩,Z3424⟩,⟨⟨Z938,Z4688,Z938,Z938⟩,⟨Z2004,(R Z5552 u93 93),Z2004,Z2004⟩,⟨(R u117 Z2737 117),(R (R Z6706 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3743,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R (R Z4761 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2032,Z5694,Z2032,Z2032⟩,⟨(R u53 Z2758 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3986 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),(R (R Z4846 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,Z5974,Z2216,Z2216⟩,⟨(R u121 Z2940 121),(R (R Z7452 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4228 u87 87),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1544,(R Z5109 u93 93),Z1544,Z1544⟩,⟨Z2415,Z6238,Z2415,Z2415⟩,⟨(R Z3206 u128 128),Z7797,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u79 Z753 79),Z4520,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u68 Z1857 68),Z5410,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2661,(R (R Z6492 u64 64) u128 128),Z2661,Z2661⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3794,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R (R (R Z4779 u14 14) u78 78) u87 87),Z1076,Z1076⟩,⟨Z2061,(R Z5729 u109 109),Z2061,Z2061⟩,⟨(R u53 Z2808 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z270,(R (R (R Z4017 u14 14) u78 78) u109 109),Z270,Z270⟩,⟨Z1325,(R (R Z4872 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2241,Z6044,Z2241,Z2241⟩,⟨(R u121 Z2976 121),Z7528,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z546,Z4291,Z546,Z546⟩,⟨(R u65 Z1689 65),Z5190,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2467 46),Z6317,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3335⟩,⟨⟨(R u1 Z814 1),Z4616,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R Z5462 u91 91),Z1924,Z1924⟩,⟨Z2689,Z6560,Z2689,Z2689⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3835,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1114,(R (R Z4797 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2082,(R Z5806 u127 127),Z2082,Z2082⟩,⟨(R Z2881 u64 64),(R (R Z7171 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4037 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1367 u31 31),(R (R (R Z4888 u14 14) u78 78) u127 127),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2276,Z6110,Z2276,Z2276⟩,⟨(R u57 Z3014 57),(R (R Z7622 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4350 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1770,(R (R Z5309 u87 87) u127 127),Z1770,Z1770⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6374,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3382⟩,⟨⟨Z903,Z4654,Z903,Z903⟩,⟨Z1973,(R Z5506 u91 91),Z1973,Z1973⟩,⟨Z2713,Z6654,Z2713,Z2713⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1189,(R (R (R Z4817 u14 14) u78 78) u93 93),Z1189,Z1189⟩,⟨(R u106 Z2182 106),Z5843,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2916 57),Z7304,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4158 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1439 96),(R Z5057 u87 87),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2321,Z6174,Z2321,Z2321⟩,⟨Z3098,(R (R Z7711 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u79 Z736 79),(R Z4414 u93 93),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1817,Z5371,Z1817,Z1817⟩,⟨Z2608,Z6442,Z2608,Z2608⟩,Z3430⟩,⟨⟨(R Z966 u87 87),Z4704,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2009,(R Z5570 u93 93),Z2009,Z2009⟩,⟨(R u117 Z2741 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30640 ok30640)
