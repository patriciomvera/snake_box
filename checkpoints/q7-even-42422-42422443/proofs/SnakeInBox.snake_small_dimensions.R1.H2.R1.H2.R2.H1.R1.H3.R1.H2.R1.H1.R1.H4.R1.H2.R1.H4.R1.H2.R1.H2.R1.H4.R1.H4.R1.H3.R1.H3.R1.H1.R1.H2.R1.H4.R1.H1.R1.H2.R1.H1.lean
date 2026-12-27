import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s32612 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2072817) (lf 6936696429023057936404) (lf 90117)) (node (lf 105014031999119) (lf 102263507337270) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705591) (lf 7896161313535881281566) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510305365) (lf 1022435872064864268) (lf 6510305365) (lf 6510305365))) (node (node (lf 1646737) (lf 3260721) (lf 7969822184643240591382) (lf 1646737)) (node (lf 1035923583015338118) (lf 125353251864672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 837765194645454894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 1022408385884373028) (lf 6778560549) (lf 6778560549))) (node (node (lf 11879587985) (lf 3391851) (lf 7969822190140798730272) (lf 11879587985)) (node (lf 26941189316623) (lf 116560312827956) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945547) (lf 1080989262411497526) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175177957) (lf 5903633720499123699724) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416458905) (lf 17046683653) (lf 8191201142220318539824) (lf 12416458905)) (node (lf 134702591025301) (lf 14362083414) (lf 134702591025301) (lf 134702591025301)) (node (lf 972894631594852500) (lf 8486529207877977800782) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2007157) (lf 7674521152677973508110) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1138823) (lf 3195149) (lf 7674638249566820237332) (lf 1138823)) (node (lf 1297089471455674384) (lf 1026922978548154426) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 17114325151) (lf 1026907584512950302) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701911) (lf 999877189246369806) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 11476885643) (lf 3440955) (lf 7969930271034297679894) (lf 11476885643)) (node (lf 12416524453) (lf 1135039055815114757) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 9298140893534214635566) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 1022431475763118118) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 3416479) (lf 8191246169420499304480) (lf 14161240211)) (node (lf 8781505959783715651726) (lf 15301640246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125265038) (lf 8855419042361449857082) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 7305631306099873546252) (lf 7449731119) (lf 7449731119))) (node (node (lf 120409073868947) (lf 981871589245796382) (lf 8191210153817619808312) (lf 120409073868947)) (node (lf 1515577) (lf 983136) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 9372026969911710318676) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523817079) (lf 6789140487533087719438) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1220741) (lf 3211543) (lf 8191327227616722354196) (lf 1220741)) (node (lf 55528894341157) (lf 138547391594572) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548473) (lf 94564442882092) (lf 1548473) (lf 1548473)) (node (lf 140202699612375) (lf 1022420479572934678) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 81604190059559036492267526) (lf 3293511) (lf 7010609509406131847194) (lf 81604190059559036492267526)) (node (lf 6862972516324592599178) (lf 131951999451166) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302231115) (lf 8855274923874838855732) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 1022431477239513148) (lf 892971) (lf 892971))) (node (node (lf 30238650327059) (lf 12080021511) (lf 7969840206738331500580) (lf 30238650327059)) (node (lf 11879686313) (lf 138550948364346) (lf 11879686313) (lf 11879686313)) (node (lf 132505178595473) (lf 113257751363660) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 7231952416195958210572) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 34636831121423) (lf 963864884028997637) (lf 7674728344649111994430) (lf 34636831121423)) (node (lf 94905178124558541550600218) (lf 17046683768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002144061571222) (lf 8486529214475047567450) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466033208) (lf 7010591488410552565774) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 598033) (lf 3227941) (lf 6789140491931134230550) (lf 598033)) (node (lf 8412526040113556504708) (lf 1026937272199315540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 9298122878036193493036) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338081) (lf 1022431474957811738) (lf 6510338081) (lf 6510338081))) (node (node (lf 2214731791) (lf 3440987) (lf 6789149504627947126816) (lf 2214731791)) (node (lf 103915728511117) (lf 11543707692) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448781) (lf 102262634922038) (lf 5436448781) (lf 5436448781)) (node (lf 1859787) (lf 999913473130086480) (lf 1859787) (lf 1859787))) (node (node (lf 2214797335) (lf 14630838362) (lf 7010609516003201613862) (lf 2214797335)) (node (lf 1482805) (lf 125358150811726) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 1144052852273938508) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 5682263785514463297550) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521357615255) (lf 95666438078510) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860077) (lf 1144001175226859550) (lf 68723570860077) (lf 68723570860077)) (node (lf 977398781112287384) (lf 1135039055815180400) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1139548161054703804) (lf 8191327224318187470862) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 286727) (lf 3260675) (lf 8191075026037589147668) (lf 286727)) (node (lf 7010483411371519295630) (lf 8926265398) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638307647519) (lf 8043744273325080887326) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389353557) (lf 1022405085873045518) (lf 8389353557) (lf 8389353557))) (node (node (lf 7379454317793767374980) (lf 3473717) (lf 7305757412386998288406) (lf 7379454317793767374980)) (node (lf 3825541159) (lf 138547391594592) (lf 3825541159) (lf 3825541159)) (node (lf 118210990497987) (lf 927837185985052718) (lf 118210990497987) (lf 118210990497987)) (node (lf 1099008066820260004) (lf 1022421580024102948) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1204243) (lf 3408241) (lf 7674692299359418548256) (lf 1204243)) (node (lf 91277957943850287122169894) (lf 126455917625396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 1135033558256894006) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676909) (lf 6936651388628737638412) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738740763) (lf 774706006252159006) (lf 7674728336952530599984) (lf 50031738740763)) (node (lf 9002857885867424759956) (lf 138552827412566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070629994644) (lf 9298122900026426048596) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8121131061) (lf 6493947546356924235790) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1204363) (lf 3162383) (lf 7674674278363839266836) (lf 1204363)) (node (lf 10805829777) (lf 1135009369739460666) (lf 10805829777) (lf 10805829777)) (node (lf 140200551768223) (lf 6862972516317008347180) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825498701855) (lf 1022407285298987028) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 42334217674763) (lf 3162431) (lf 6936696432321592819738) (lf 42334217674763)) (node (lf 3154485291) (lf 139646903238776) (lf 3154485291) (lf 3154485291)) (node (lf 598085) (lf 8486529190285791756334) (lf 598085) (lf 598085)) (node (lf 8121098343) (lf 1022424879364341808) (lf 8121098343) (lf 8121098343))) (node (node (lf 10182981044251920580612) (lf 3359103) (lf 6789194542823244169252) (lf 10182981044251920580612)) (node (lf 26941189365777) (lf 16912449590) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412365) (lf 1080966172667281466) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 6789140486433576091660) (lf 17114718439) (lf 17114718439))) (node (node (lf 981886983952621714) (lf 1080950780913909790) (lf 7969930289725995352120) (lf 981886983952621714)) (node (lf 66524279119897) (lf 131956697071716) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804250415303) (lf 1135024762163822678) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800679) (lf 6936723447322287325198) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 188423) (lf 3326231) (lf 7010456384819777716246) (lf 188423)) (node (lf 88255274414894044227608580) (lf 113258623926350) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1515697) (lf 837764093791649836) (lf 1515697) (lf 1515697)) (node (lf 140202699612319) (lf 1022425977131155478) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 96217938927759) (lf 3408207) (lf 7969849208440028119066) (lf 96217938927759)) (node (lf 26941055082509) (lf 98967589650476) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 8855392017465150701620) (lf 14698537163) (lf 14698537163)) (node (lf 811083) (lf 1022431477373730878) (lf 811083) (lf 811083))) (node (node (lf 84023517546404981246148614) (lf 442375) (lf 8191210142822503530532) (lf 84023517546404981246148614)) (node (lf 16174686353) (lf 14362001484) (lf 16174686353) (lf 16174686353)) (node (lf 131955422773392) (lf 116556286296140) (lf 131955422773392) (lf 131955422773392)) (node (lf 16174948529) (lf 7674692288364302270476) (lf 16174948529) (lf 16174948529))) (node (node (lf 34636696870935) (lf 1135001673023848492) (lf 7969930293024530235454) (lf 34636696870935)) (node (lf 103916399648923) (lf 783713201681711134) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 1135032458745249888) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 7010609502809062080526) (lf 1007675) (lf 1007675)))) (node (node (node (lf 79791760605869320014184452) (lf 3211559) (lf 7305658333195195957270) (lf 79791760605869320014184452)) (node (lf 88858040197222780681601030) (lf 1144030862511161428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111478853827) (lf 8855473077860397006892) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510288977) (lf 1022407286104293408) (lf 6510288977) (lf 6510288977))) (node (node (lf 3288473613) (lf 3473761) (lf 7969741125347505913888) (lf 3288473613)) (node (lf 130303739076749) (lf 102266258800686) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 981897974504865846) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023323630321834) (lf 5903597691702104670220) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3825410069) (lf 15301910628) (lf 7969849215037097885734) (lf 3825410069)) (node (lf 33538661720085) (lf 138552290541646) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 8855401038958056620110) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 7010429358823966933006) (lf 2007219) (lf 2007219))) (node (node (lf 88521357582479) (lf 837768495663366196) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685107373) (lf 8412553054010376405022) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1022399588180606988) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902398014) (lf 6936651393026784149524) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 7674584206371291693076) (lf 548875)) (node (lf 8191210140627843072142) (lf 8926462006) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11732412989545260630046) (lf 963857189729648670) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8389402701) (lf 1022418280012775438) (lf 8389402701) (lf 8389402701))) (node (node (lf 1812062219) (lf 3522871) (lf 7231979443291280621590) (lf 1812062219)) (node (lf 335909) (lf 125353252028516) (lf 335909) (lf 335909)) (node (lf 127008023044291) (lf 9298086850338686091310) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 1022431475628900388) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3539315) (lf 7305766425083811184672) (lf 10134659219)) (node (lf 105015240155303) (lf 139650057355316) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439695047) (lf 139646433427510) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523751535) (lf 8191029985643268849676) (lf 8523751535) (lf 8523751535))) (node (node (lf 10404369013426501148690) (lf 86870344515614) (lf 8191327243009885143088) (lf 10404369013426501148690)) (node (lf 34638441930791) (lf 126458467762266) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 9298140914424935563348) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549861) (lf 6125039686479826386958) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597587) (lf 3293455) (lf 7969840197942238478356) (lf 1597587)) (node (lf 11208532131) (lf 119855693643852) (lf 11208532131) (lf 11208532131)) (node (lf 1564861) (lf 810742496027377708) (lf 1564861) (lf 1564861)) (node (lf 69825364451407) (lf 1022424877485293588) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9887797121270329483268) (lf 3178821) (lf 8191075029336124031002) (lf 9887797121270329483268)) (node (lf 11611234467) (lf 102265185058846) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 9298194936729743179822) (lf 13490512069) (lf 13490512069)) (node (lf 8121098341) (lf 882806688678707256) (lf 8121098341) (lf 8121098341))) (node (node (lf 117110136283283) (lf 3473791) (lf 8191147092427720228900) (lf 117110136283283)) (node (lf 11216124826914795094032) (lf 116560715481146) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434513) (lf 8855464078357723643962) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718383) (lf 7969732107153134878732) (lf 17114718383) (lf 17114718383))) (node (node (lf 1302559) (lf 1134993976576671774) (lf 7674701321951836094524) (lf 1302559)) (node (lf 11511308765289616048152) (lf 131956831289446) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976631447) (lf 8855473100950141190230) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 8191102044336818536462) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1237127) (lf 3277083) (lf 6125039690877872898070) (lf 1237127)) (node (lf 125905692565667) (lf 1080977169327194190) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 1135001672419475500) (lf 4765294659) (lf 4765294659)) (node (lf 140202699514015) (lf 1022405086678351898) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 113811198828687) (lf 3244369) (lf 8191327230915257237530) (lf 113811198828687)) (node (lf 90673421238057828838834188) (lf 113261241024556) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 981897982089117834) (lf 9298140896832749518900) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958125) (lf 1022425980218163268) (lf 1958125) (lf 1958125))) (node (node (lf 118208171532435) (lf 12483354682) (lf 6789194543922755797030) (lf 118208171532435)) (node (lf 3959857203) (lf 15435874380) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 125351037239372) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 7969849200743446724620) (lf 958547) (lf 958547))) (node (node (lf 52231030431771) (lf 837765197128482862) (lf 7969930296323065118788) (lf 52231030431771)) (node (lf 9224227824150620029098) (lf 810734802398773278) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526963769429) (lf 139646433427552) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056379) (lf 7674701296663068655630) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384583) (lf 3326247) (lf 7010555464011580047382) (lf 1384583)) (node (lf 88859811120685952352403462) (lf 1080981567239487574) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 954873085387358340) (lf 9297969756748374245422) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 12986944728738332016672) (lf 1022421579755667488) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 5436219409) (lf 3424613) (lf 7231916398394055458848) (lf 5436219409)) (node (lf 8707655931444491223180) (lf 125356003328046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784527) (lf 117655797940278) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584194637) (lf 7674485122781442850828) (lf 7584194637) (lf 7584194637))) (node (node (lf 5973155865) (lf 16107217008) (lf 6936804530807277813808) (lf 5973155865)) (node (lf 101716973740197) (lf 14227865684) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 981897976518230094) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 5903633721598635327502) (lf 2023603) (lf 2023603))) (node (node (lf 122606352326799) (lf 963869282075574277) (lf 122606352326799) (lf 122606352326799)) (node (lf 12685058221) (lf 9371783745845017919518) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825607806998102042) (lf 1022408384273760268) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783967) (lf 8191029990041315360788) (lf 17114783967) (lf 17114783967))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 6789194534027151147028) (lf 1138821)) (node (lf 53328528793617) (lf 102263507484730) (lf 53328528793617) (lf 53328528793617)) (node (lf 12819325087) (lf 1080950779504492574) (lf 12819325087) (lf 12819325087)) (node (lf 53332690034767) (lf 1022425976594284558) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 13624254603) (lf 3277113) (lf 7674728322658879438870) (lf 13624254603)) (node (lf 11342766245) (lf 1080990363332509798) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 8855401021365870575662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720846534) (lf 1022421580158320678) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10403111059) (lf 3187075) (lf 7305793446681575456800) (lf 10403111059)) (node (lf 131403384938639) (lf 14227767350) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 927843784262795322) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927759) (lf 6789122472035066576908) (lf 7449927759) (lf 7449927759))) (node (node (lf 120407194820755) (lf 927828393717252126) (lf 7969840217733447778360) (lf 120407194820755)) (node (lf 93696104730989123407855654) (lf 139652607492186) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 8855464092651374805076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 7010483402019495477262) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 172037) (lf 3277077) (lf 8191210134026410508308) (lf 172037)) (node (lf 12013854883) (lf 126452897726540) (lf 12013854883) (lf 12013854883)) (node (lf 1564849) (lf 8043591158634331406380) (lf 1564849) (lf 1564849)) (node (lf 52232641437727) (lf 1022401787874983958) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 94567664820356) (lf 3342661) (lf 7674638252865355120666) (lf 94567664820356)) (node (lf 12550791339) (lf 119857371365406) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 98962489393204) (lf 14564270277) (lf 14564270277)) (node (lf 8121098313) (lf 1022431476971077688) (lf 8121098313) (lf 8121098313))) (node (node (lf 7822230218758660702340) (lf 11543814188) (lf 7674674287159932289060) (lf 7822230218758660702340)) (node (lf 132503030849709) (lf 125356808634426) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192721) (lf 1144016568390189114) (lf 62128917192721) (lf 62128917192721)) (node (lf 7583965233) (lf 7010555458514021908492) (lf 7583965233) (lf 7583965233))) (node (node (lf 52229017165851) (lf 94566925910060) (lf 7969885255928744820796) (lf 52229017165851)) (node (lf 1531963) (lf 16107110512) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 1144031961552978006) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 7674638246268285353998) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 204807) (lf 3244321) (lf 7010483406417541988374) (lf 204807)) (node (lf 125906229502117) (lf 963886877416013908) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 8855392013067104190508) (lf 13624729795) (lf 13624729795)) (node (lf 1144036915530023070) (lf 1022421579353014298) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 7600842271574581174406) (lf 3227993) (lf 7010501426313609642016) (lf 7600842271574581174406)) (node (lf 95119232770189) (lf 11543511084) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 8486529193584326639668) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958115) (lf 1022431477910601798) (lf 1958115) (lf 1958115))) (node (node (lf 963857191877664902) (lf 13825531982) (lf 6936804525309719674918) (lf 963857191877664902)) (node (lf 12148170899) (lf 17046683724) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 1035953265466703948) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 7969930265536739541004) (lf 974899) (lf 974899))) (node (node (lf 52231030431759) (lf 95666437881902) (lf 8191327255104513048646) (lf 52231030431759)) (node (lf 9224227823600260169882) (lf 1026907583170396190) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048137830297449857048) (lf 9298240002412830916708) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14020088513050675347516) (lf 7674737325460087685134) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1384581) (lf 3522863) (lf 8191147084731138834454) (lf 1384581)) (node (lf 783718705347707014) (lf 119855827910746) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1026937276696404100) (lf 1026916379263418414) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892579) (lf 936836690067718176) (lf 1892579) (lf 1892579))) (node (node (lf 14026940559) (lf 3457383) (lf 6936804522011184791584) (lf 14026940559)) (node (lf 1433647) (lf 139649654702126) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 125351037239350) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315693613) (lf 6051198665889813790732) (lf 7315693613) (lf 7315693613))) (node (node (lf 14563877015) (lf 983047) (lf 8191183127821809025072) (lf 14563877015)) (node (lf 103916265447589) (lf 14228062292) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771141) (lf 1035941170838765646) (lf 134704738771141) (lf 134704738771141)) (node (lf 1859795) (lf 6789077437138304417806) (lf 1859795) (lf 1859795))) (node (node (lf 122606218076311) (lf 1080962875541815348) (lf 122606218076311) (lf 122606218076311)) (node (lf 1135011022429913260) (lf 8043708244528061857822) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1126021967331868826) (lf 1022421578413490188) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114587327) (lf 8191048004439824875540) (lf 17114587327) (lf 17114587327)))))) (node (node (node (node (node (lf 286725) (lf 17047716080) (lf 7010483405318030360596) (lf 286725)) (node (lf 122606218043535) (lf 8926101558) (lf 122606218043535) (lf 122606218043535)) (node (lf 34638576082975) (lf 954849988864278558) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510305357) (lf 1022439170599796748) (lf 6510305357) (lf 6510305357))) (node (node (lf 1384601) (lf 3309873) (lf 8191183113528157863958) (lf 1384601)) (node (lf 1384489) (lf 126452763508832) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 8412553062806469427246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 1022413883442593828) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14027071633) (lf 3457387) (lf 8191183119025716002848) (lf 14027071633)) (node (lf 61026184060967) (lf 119858847760436) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858300559) (lf 1135032458745249846) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517101) (lf 6051207673089068548108) (lf 16980517101) (lf 16980517101))) (node (node (lf 14563942553) (lf 17046741118) (lf 7674701315354766327856) (lf 14563942553)) (node (lf 103915996881045) (lf 125358687682646) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098997070630109332) (lf 8855464089352839921742) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8389599349) (lf 7969669057857863204878) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1204359) (lf 3244301) (lf 8191147083631627206676) (lf 1204359)) (node (lf 10625756950164884619280) (lf 1080966174076698682) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015911243935) (lf 1035914783767707678) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332690001951) (lf 1022439170734014478) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 13624369291) (lf 3473723) (lf 8191291199919214952470) (lf 13624369291)) (node (lf 12416589993) (lf 1135039056419192944) (lf 12416589993) (lf 12416589993)) (node (lf 5436416071) (lf 9371927869829187059758) (lf 5436416071) (lf 5436416071)) (node (lf 7584145509) (lf 1022435873809694758) (lf 7584145509) (lf 7584145509))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7969930276531855818784) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 15435874358) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092016033906830) (lf 981886981401952314) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 7674566187574735667212) (lf 16175194343) (lf 16175194343))) (node (node (lf 120409073868939) (lf 86870344859678) (lf 7674728341350577111096) (lf 120409073868939)) (node (lf 66524279136309) (lf 16912449632) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610110881991) (lf 1144030862041350228) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 6936714440123032567822) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1351813) (lf 3227927) (lf 5903651740395191353366) (lf 1351813)) (node (lf 88253503491431971867082756) (lf 138547525812300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548465) (lf 1080958476085542956) (lf 1548465) (lf 1548465)) (node (lf 122610245099679) (lf 1130506870629826582) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 81605370651179753903570950) (lf 3342663) (lf 7969840201240773361690) (lf 81605370651179753903570950)) (node (lf 1417261) (lf 10604183582) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 7822347327737772490804) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 1022439173821022268) (lf 909411) (lf 909411))) (node (node (lf 47832447049751) (lf 12080701492) (lf 8191201135623248773156) (lf 47832447049751)) (node (lf 11879686289) (lf 139650460008506) (lf 11879686289) (lf 11879686289)) (node (lf 131955422773448) (lf 116554675683404) (lf 131955422773448) (lf 131955422773448)) (node (lf 16175177937) (lf 7674674273965792755724) (lf 16175177937) (lf 16175177937))) (node (node (lf 52229017165839) (lf 1026915281966759980) (lf 7969876249829001691198) (lf 52229017165839)) (node (lf 94905178115550791936065562) (lf 139654889193596) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076770979996205891734) (lf 1035947769116541018) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 7674674275065304383502) (lf 1024123) (lf 1024123)))) (node (node (node (lf 335897) (lf 3260709) (lf 6936714444521079078934) (lf 335897)) (node (lf 8412526040113757855876) (lf 1035944471454072916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926090784102505085681668) (lf 9298140892434703007788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 1022435873004388378) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 3288473615) (lf 3473755) (lf 6936723457217891975200) (lf 3288473615)) (node (lf 130304007577741) (lf 138550008840236) (lf 130304007577741) (lf 130304007577741)) (node (lf 7315497029) (lf 1135009369000722486) (lf 7315497029) (lf 7315497029)) (node (lf 1859755) (lf 1022439175163199568) (lf 1859755) (lf 1859755))) (node (node (lf 3825410071) (lf 786437) (lf 7674692302657953431590) (lf 3825410071)) (node (lf 33538930286629) (lf 126457662455886) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 8043744299713359953998) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 5903624714399380570126) (lf 2023669) (lf 2023669))) (node (node (lf 88521357615247) (lf 1135002772535476270) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810925) (lf 837756397210255390) (lf 68723570810925) (lf 68723570810925)) (node (lf 119311374647448) (lf 124807724097604) (lf 119311374647448) (lf 119311374647448)) (node (lf 2089087) (lf 5682272796012252938260) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548871) (lf 3326211) (lf 6493992585651732906004) (lf 548871)) (node (lf 8191075032088930599054) (lf 9060483126) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216672815) (lf 963857188119035934) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389353549) (lf 1022407284896333838) (lf 8389353549) (lf 8389353549))) (node (node (lf 1138699) (lf 3408183) (lf 7674692293861860409366) (lf 1138699)) (node (lf 335911) (lf 1035953267547095140) (lf 335911) (lf 335911)) (node (lf 127008023060679) (lf 95663954690094) (lf 127008023060679) (lf 127008023060679)) (node (lf 1062975421309026468) (lf 1022424878559035428) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1543675923) (lf 3457393) (lf 7969840204539308245024) (lf 1543675923)) (node (lf 91277957943850287122169870) (lf 131953475846196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131406606508239) (lf 1144040757645852726) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980484269) (lf 7010438364923710062604) (lf 16980484269) (lf 16980484269))) (node (node (lf 50031738707979) (lf 783713205506916382) (lf 7674737344151785357360) (lf 50031738707979)) (node (lf 9002839869819446395028) (lf 139652339056726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 9371909876321398472788) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 7010456380421731205134) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1335435) (lf 3211535) (lf 7969822183543728963604) (lf 1335435)) (node (lf 88521290481808) (lf 1144016568860000314) (lf 88521290481808) (lf 88521290481808)) (node (lf 1144019321196232862) (lf 8855220876281263800364) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 52232909938767) (lf 1022408384810631188) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 42334217707533) (lf 3309887) (lf 7010483408616565243930) (lf 42334217707533)) (node (lf 3959791659) (lf 95668115193886) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 1026916380605972526) (lf 5973352521) (lf 5973352521)) (node (lf 7584145481) (lf 936845486160740400) (lf 7584145481) (lf 7584145481))) (node (node (lf 83418980840614172431630340) (lf 3383707) (lf 6936768495413189017636) (lf 83418980840614172431630340)) (node (lf 62125695688749) (lf 17046683702) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 1135009369001033786) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 6936714439023520940044) (lf 16040911055) (lf 16040911055))) (node (node (lf 981886983952621706) (lf 1080950781048127518) (lf 8191291218610912624696) (lf 981886983952621706)) (node (lf 11511025036863824265240) (lf 15301804132) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441649815) (lf 1144031961552781398) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 7305658328797149446158) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 319495) (lf 3162395) (lf 7674539171474529533974) (lf 319495)) (node (lf 99517145063587) (lf 113258758144078) (lf 99517145063587) (lf 99517145063587)) (node (lf 1515681) (lf 837764095133827116) (lf 1515681) (lf 1515681)) (node (lf 140202699579599) (lf 1022431474689376278) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 113810124972175) (lf 3440975) (lf 8191210137324945391642) (lf 113810124972175)) (node (lf 33538393350157) (lf 11543167020) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 8855401024664405458996) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 1022435875420307518) (lf 811051) (lf 811051))) (node (node (lf 84023517546408279848181766) (lf 1105974) (lf 7674728330355460833316) (lf 84023517546408279848181766)) (node (lf 8855234388183685070992) (lf 14630469708) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1080978823360086160) (lf 1135023662652096588) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1085498367919390896) (lf 7969840193544191967244) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 52228882915351) (lf 95661135872005) (lf 8191291221909447508030) (lf 52228882915351)) (node (lf 103916399583387) (lf 8855220868584682405918) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287348821) (lf 1144039658134208608) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072827) (lf 7674692289463813898254) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1106053) (lf 3227943) (lf 7674593214670058078230) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 981902375571374166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907571876035) (lf 9298239971626505338924) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510288929) (lf 1022408385615937568) (lf 6510288929) (lf 6510288929))) (node (node (lf 5435957261) (lf 3490145) (lf 6789194540624220913696) (lf 5435957261)) (node (lf 130304812884109) (lf 11677564974) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 1144027563506122806) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 6051171644292049518604) (lf 1941613) (lf 1941613))) (node (node (lf 5972893717) (lf 15301927012) (lf 8191210143922015158310) (lf 5972893717)) (node (lf 93091568025198314593337380) (lf 139651802185806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369429) (lf 9298122896727891165262) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056439) (lf 7674512145478718750734) (lf 2056439) (lf 2056439))) (node (node (lf 105014166282391) (lf 98964972601396) (lf 105014166282391) (lf 105014166282391)) (node (lf 16980091067) (lf 8855274911780210950174) (lf 16980091067) (lf 16980091067)) (node (lf 6376087579) (lf 1022401787203895308) (lf 6376087579) (lf 6376087579)) (node (lf 14093884496544365527102) (lf 7010438369321756573716) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 7969732111551181389844) (lf 286739)) (node (lf 8191210140077751713934) (lf 138547391594550) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11732696719070832541726) (lf 981871586628550686) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 8389304397) (lf 1022420479036063758) (lf 8389304397) (lf 8389304397))) (node (node (lf 9597722763) (lf 3178809) (lf 7674701301061115166742) (lf 9597722763)) (node (lf 3825606697) (lf 1135032459349426276) (lf 3825606697) (lf 3825606697)) (node (lf 127008023109831) (lf 9371873826633658515502) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 1022439172210409508) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403094675) (lf 3252619) (lf 7674701306558673305632) (lf 10403094675)) (node (lf 97318524477583) (lf 12482723894) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 927843783054819386) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211023) (lf 8191048000041778364428) (lf 7584211023) (lf 7584211023))) (node (node (lf 10404369013426501148682) (lf 86870478733342) (lf 7010609525898806263864) (lf 10404369013426501148682)) (node (lf 34638441930775) (lf 131956025983066) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 1026937269984690260) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549845) (lf 6493974567954688507918) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597603) (lf 3178773) (lf 8191201126827155750932) (lf 1597603)) (node (lf 11476967587) (lf 8926265420) (lf 11476967587) (lf 11476967587)) (node (lf 12819308721) (lf 7600869300864496861228) (lf 12819308721) (lf 12819308721)) (node (lf 52232909873183) (lf 1022425976996937748) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 774698310208405636) (lf 3195205) (lf 8191093043734633545754) (lf 774698310208405636)) (node (lf 12550774955) (lf 10603823134) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 9298239972726016966702) (lf 14027399367) (lf 14027399367)) (node (lf 7584129097) (lf 1022424879901212728) (lf 7584129097) (lf 7584129097))) (node (node (lf 117110136316053) (lf 3506559) (lf 6936804524210208047140) (lf 117110136316053)) (node (lf 11216124826914660876304) (lf 117660227125306) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843418185) (lf 1026922977675739194) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040714415) (lf 8191093036038052151308) (lf 16040714415) (lf 16040714415))) (node (node (lf 18144022454295) (lf 783720902088310828) (lf 7969849227131725791292) (lf 18144022454295)) (node (lf 12416622761) (lf 15436021862) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 1035945570093285462) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 6789194530728616263694) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1368199) (lf 3490079) (lf 6493974572352735019030) (lf 1368199)) (node (lf 125906229436579) (lf 113258758340686) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 927836087681400876) (lf 13356277955) (lf 13356277955)) (node (lf 1144036915530088654) (lf 1130491477735243802) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 6420178585566483398790) (lf 3424599) (lf 6493992592248802672672) (lf 6420178585566483398790)) (node (lf 97318390292645) (lf 116559775957036) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448843) (lf 1080962874132398132) (lf 5436448843) (lf 5436448843)) (node (lf 1941731) (lf 1022431477776384068) (lf 1941731) (lf 1941731))) (node (node (lf 711652314142883974) (lf 1089612) (lf 6936768496512700645414) (lf 711652314142883974)) (node (lf 3959873587) (lf 16107044940) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 126450683084876) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 8191210129628363997196) (lf 958515) (lf 958515))) (node (node (lf 34636696838159) (lf 95666437718062) (lf 8191291225207982391364) (lf 34636696838159)) (node (lf 9224227824150620029082) (lf 86866519310366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769417) (lf 1144052852273938528) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072701) (lf 7969849201842958352398) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646727) (lf 3457325) (lf 7231916392896497319958) (lf 1646727)) (node (lf 96218610196643) (lf 1135024762768031830) (lf 96218610196643) (lf 96218610196643)) (node (lf 1026930679425286276) (lf 95662612332590) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827491) (lf 1130507970812559392) (lf 827491) (lf 827491))) (node (node (lf 9731956877) (lf 3457381) (lf 7674638256163890004000) (lf 9731956877)) (node (lf 8707709976289488486540) (lf 131953073193006) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 1026940568519524406) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194605) (lf 7969633027961332547596) (lf 7584194605) (lf 7584194605))) (node (node (lf 10268893333) (lf 16107233392) (lf 7010591507102250238000) (lf 10268893333)) (node (lf 103915996995749) (lf 125358553464916) (lf 103915996995749) (lf 103915996995749)) (node (lf 5704818709) (lf 9298140911126400680014) (lf 5704818709) (lf 5704818709)) (node (lf 2056419) (lf 6051207674188580175886) (lf 2056419) (lf 2056419))) (node (node (lf 122608365609119) (lf 981883683739484212) (lf 122608365609119) (lf 122608365609119)) (node (lf 16980091061) (lf 927828389892030494) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066907) (lf 1022413881831981068) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783935) (lf 5903651739295679725588) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 6936768486617095995412) (lf 1204357)) (node (lf 1297054836638023696) (lf 927843786880041018) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 17114325179) (lf 1134993975838244894) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701915) (lf 936826794463068174) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 10403045515) (lf 3309881) (lf 7674737329858134196246) (lf 10403045515)) (node (lf 11879653543) (lf 126452763656294) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489772093574) (lf 963865985822670894) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108016365720846502) (lf 1022424878693253158) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 12013723795) (lf 3219847) (lf 7674728328156437577760) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 14362001462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8191291231262545068174) (lf 8855364999165921312826) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927727) (lf 6936696424625011425292) (lf 7449927727) (lf 7449927727))) (node (node (lf 102815008776331) (lf 954849991481524254) (lf 8191201146618365050936) (lf 102815008776331)) (node (lf 93696104730989123407855638) (lf 15301640288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 9298185950421209350228) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443416757) (lf 7674566188674247294990) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 303109) (lf 3293461) (lf 7674728321559367811092) (lf 303109)) (node (lf 12013887651) (lf 131950321729612) (lf 12013887651) (lf 12013887651)) (node (lf 1564833) (lf 810742497369554988) (lf 1564833) (lf 1564833)) (node (lf 69825364418591) (lf 1022405086409916438) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1171471) (lf 3162439) (lf 8191147086930162090010) (lf 1171471)) (node (lf 11745452171) (lf 10603986974) (lf 11745452171) (lf 11745452171)) (node (lf 14564335817) (lf 1135006070465806388) (lf 14564335817) (lf 14564335817)) (node (lf 8121098281) (lf 1022439173552586808) (lf 8121098281) (lf 8121098281))) (node (node (lf 954862087049461892) (lf 11678031918) (lf 7969822192339821985828) (lf 954862087049461892)) (node (lf 11879702697) (lf 126456320278586) (lf 11879702697) (lf 11879702697)) (node (lf 101553901350691461298454544) (lf 113256140750924) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 7674638245168773726220) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 18144022421519) (lf 837764097616855084) (lf 7969930291925018607676) (lf 18144022421519)) (node (lf 34638710399003) (lf 138554572243056) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804116066455) (lf 1026940568519573594) (lf 135804116066455) (lf 135804116066455)) (node (lf 139654554501334) (lf 7969786151448175050766) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 335879) (lf 3277089) (lf 7674566193072293806102) (lf 335879)) (node (lf 6641602578041397330052) (lf 981901275925528660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 954857687056285740) (lf 14161600707) (lf 14161600707)) (node (lf 1144036915261587614) (lf 1130507970409906202) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 7600842271574514024582) (lf 3277145) (lf 7674584212968361459744) (lf 7600842271574514024582)) (node (lf 103915728511141) (lf 125355869110316) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167996941) (lf 8855473082258443518004) (lf 5167996941) (lf 5167996941)) (node (lf 2056431) (lf 1022435875957178438) (lf 2056431) (lf 2056431))) (node (node (lf 963857191810515078) (lf 14228168788) (lf 7010591501604692099110) (lf 963857191810515078)) (node (lf 12550824099) (lf 117661569302606) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 125352379449420) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 8191291194421656813580) (lf 811091) (lf 811091))) (node (node (lf 86441664369572614550798358) (lf 95666572099630) (lf 8191327260602071187536) (lf 86441664369572614550798358)) (node (lf 1548349) (lf 1035914782559354910) (lf 1548349) (lf 1548349)) (node (lf 119311441764553) (lf 1135032458745413732) (lf 119311441764553) (lf 119311441764553)) (node (lf 16980549869) (lf 7969885230639977381902) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1646725) (lf 3178801) (lf 6936804516513626652694) (lf 1646725)) (node (lf 8486285992611741450374) (lf 1026940570734198874) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 1035923578652377134) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 1022431475360464928) (lf 1859779) (lf 1859779))) (node (node (lf 10805715085) (lf 3539303) (lf 7010591498306157215776) (lf 10805715085)) (node (lf 26941189349415) (lf 12080037940) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 138546787385398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501005) (lf 6493920523659648335884) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805780629) (lf 1106040) (lf 7010609521500759752752) (lf 10805780629)) (node (lf 103916265447573) (lf 138552693194836) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 1080977167783559246) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859763) (lf 6936651389728249266190) (lf 1859763) (lf 1859763))) (node (node (lf 105014032031887) (lf 98964972961844) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 927828391100006430) (lf 1564735) (lf 1564735)) (node (lf 1126021967331803290) (lf 1022424876948422668) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9408965512754617893054) (lf 6051252713483388846100) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 7674566191972782178324) (lf 90119)) (node (lf 122608365592727) (lf 113258757996598) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216705583) (lf 954849990474891294) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389402715) (lf 1022399588314824718) (lf 8389402715) (lf 8389402715))) (node (node (lf 1646745) (lf 3375413) (lf 7010609507207108591638) (lf 1646745)) (node (lf 2751782949) (lf 131950321729632) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 8855274920576303972398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497435301) (lf 1022418281489170468) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14027202705) (lf 3285391) (lf 7010609512704666730528) (lf 14027202705)) (node (lf 34637904994319) (lf 12080382004) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609573945543) (lf 1080990361923141686) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177901) (lf 6493929530858903093260) (lf 16175177901) (lf 16175177901))) (node (node (lf 14564139161) (lf 17046683655) (lf 7969849220534656024624) (lf 14564139161)) (node (lf 6936804533563976614036) (lf 131955757547606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 1026933972792016974) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121131109) (lf 8191029986742780477454) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1335431) (lf 3260685) (lf 7010591491709087449108) (lf 1335431)) (node (lf 1297089471455625232) (lf 102263507845178) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140200551866543) (lf 1144001175227400222) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701903) (lf 1022399588717477908) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 7453250302387237781643) (lf 3522875) (lf 8191327228716233981974) (lf 7453250302387237781643)) (node (lf 828759099802173604) (lf 138547391594616) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 598087) (lf 1080959575597514798) (lf 598087) (lf 598087)) (node (lf 8121016421) (lf 1022439172344627238) (lf 8121016421) (lf 8121016421))) (node (node (lf 1220629) (lf 3473789) (lf 8191291205416773091360) (lf 1220629)) (node (lf 8781505959233624260750) (lf 16107044918) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 9371927876426256826426) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 7969714092754625363980) (lf 16175194319) (lf 16175194319))) (node (node (lf 837756402512576650) (lf 86870479077406) (lf 7969876246530466807864) (lf 837756402512576650)) (node (lf 66524279136297) (lf 17046683744) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804653084887) (lf 9298140915524447191126) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147479) (lf 7969732108252646506510) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1613957) (lf 3277079) (lf 6493947550754970746902) (lf 1613957)) (node (lf 88255274378863047984037892) (lf 981897977390645326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548449) (lf 1135001672419295276) (lf 1548449) (lf 1548449)) (node (lf 140202699612367) (lf 855766399216762902) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 81605370723237347941498886) (lf 3457357) (lf 8191201130125690634266) (lf 81605370723237347941498886)) (node (lf 26941055131661) (lf 138549069316126) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107553867) (lf 8855364995867386429492) (lf 6107553867) (lf 6107553867)) (node (lf 909387) (lf 1022424880303865918) (lf 909387) (lf 909387))) (node (node (lf 84022336846697872777953286) (lf 442373) (lf 7674701308757696561188) (lf 84022336846697872777953286)) (node (lf 16174686381) (lf 13825065036) (lf 16174686381) (lf 16174686381)) (node (lf 114912791167120) (lf 1026937269984591948) (lf 114912791167120) (lf 114912791167120)) (node (lf 16175177905) (lf 7969822179145682452492) (lf 16175177905) (lf 16175177905))) (node (node (lf 52231030448159) (lf 1080958477495304236) (lf 7674737351848366751806) (lf 52231030448159)) (node (lf 94905178124557991190806554) (lf 774706003769131038) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798002144061472918) (lf 9298194960918998990938) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 7969822180245194080270) (lf 1040507) (lf 1040507)))) (node (node (node (lf 598041) (lf 3309861) (lf 7674584207470803320854) (lf 598041)) (node (lf 1368103) (lf 1080980467727859796) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 1135001672419639340) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690018337) (lf 1022439171539320858) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 5435957263) (lf 3539291) (lf 7010510433512864399392) (lf 5435957263)) (node (lf 103915460010125) (lf 139649520484396) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167947789) (lf 126450682921014) (lf 5167947789) (lf 5167947789)) (node (lf 2056363) (lf 999917871176597592) (lf 2056363) (lf 2056363))) (node (node (lf 5972893719) (lf 1089632) (lf 8191201136722760400934) (lf 5972893719)) (node (lf 33538930286613) (lf 131955220676686) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569923) (lf 963883576398102606) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 6124985643284297842702) (lf 2007267) (lf 2007267))) (node (node (lf 105014166282395) (lf 1135002772669693998) (lf 105014166282395) (lf 105014166282395)) (node (lf 1423205656064114732) (lf 7896044219945569435678) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 119311374549144) (lf 1022395190134030348) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902529118) (lf 5903633724897170210836) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 6789140490831622602772) (lf 155659)) (node (lf 8191210140627843104918) (lf 125353251864630) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216672799) (lf 8412679154799943008286) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510256205) (lf 1022408384407977998) (lf 6510256205) (lf 6510256205))) (node (node (lf 1006739467) (lf 3424567) (lf 7969840199041750106134) (lf 1006739467)) (node (lf 3288670245) (lf 1035953267681312868) (lf 3288670245) (lf 3288670245)) (node (lf 118211393151171) (lf 8043708253324154880046) (lf 118211393151171) (lf 118211393151171)) (node (lf 1099004218327990436) (lf 1022425978070679588) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1812111379) (lf 3482023) (lf 8191201133424225517600) (lf 1812111379)) (node (lf 91277957943849737030778894) (lf 12080578612) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609573945487) (lf 1135039055815114806) (lf 122609573945487) (lf 122609573945487)) (node (lf 1135039063399366828) (lf 7674521151578461880332) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10404224882845061103626) (lf 810734803271188510) (lf 7969930285327948841008) (lf 10404224882845061103626)) (node (lf 9002857884217955877012) (lf 14630518874) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587159) (lf 8412697198885266473044) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566517) (lf 7969687072256372719630) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597579) (lf 3244303) (lf 7010609506107596963860) (lf 1597579)) (node (lf 2617548835) (lf 113258623778892) (lf 2617548835) (lf 2617548835)) (node (lf 12819341489) (lf 9371729710346070769708) (lf 12819341489) (lf 12819341489)) (node (lf 69825364451415) (lf 1022418280415428628) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 9887652990688889487364) (lf 3350935) (lf 7674566195271317061658) (lf 9887652990688889487364)) (node (lf 3959808043) (lf 98966650126366) (lf 3959808043) (lf 3959808043)) (node (lf 663625) (lf 9371972905825460846638) (lf 663625) (lf 663625)) (node (lf 7584145449) (lf 1022420481854636088) (lf 7584145449) (lf 7584145449))) (node (node (lf 10182981059645284720644) (lf 3408255) (lf 7674638258362913259556) (lf 10182981059645284720644)) (node (lf 11215841098488869093392) (lf 12482871354) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750412361) (lf 1144016568389992506) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911023) (lf 7305649320498383061004) (lf 16040911023) (lf 16040911023))) (node (node (lf 981886983751221386) (lf 86870345056286) (lf 8191327247407931654200) (lf 981886983751221386)) (node (lf 94300641405253634983526424) (lf 138553766936676) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804250415255) (lf 8486529212276024311894) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 7674593210272011567118) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 581639) (lf 3195163) (lf 7969687076654419230742) (lf 581639)) (node (lf 125905424130211) (lf 1026933973798649934) (lf 125905424130211) (lf 125905424130211)) (node (lf 1450145) (lf 8855274919476792344620) (lf 1450145) (lf 1450145)) (node (lf 122609976598687) (lf 1022435872735952918) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 96217938911371) (lf 3457359) (lf 7969930273233320935450) (lf 96217938911371)) (node (lf 33538124849165) (lf 102266124582956) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504387) (lf 9298122882434240004148) (lf 14698504387) (lf 14698504387)) (node (lf 614443) (lf 1022439173955239998) (lf 614443) (lf 614443))) (node (node (lf 118207768879251) (lf 12482723845) (lf 7969930278730879074340) (lf 118207768879251)) (node (lf 1466419) (lf 786508) (lf 1466419) (lf 1466419)) (node (lf 131955422724240) (lf 119854821228620) (lf 131955422724240) (lf 131955422724240)) (node (lf 974965) (lf 8191201122429109239820) (lf 974965) (lf 974965))) (node (node (lf 34636696870927) (lf 95666437537838) (lf 8191327250706466537534) (lf 34636696870927)) (node (lf 105015911276699) (lf 783713204634501150) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882133) (lf 1135033558256894048) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089211) (lf 7969840194643703595022) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1187975) (lf 3260711) (lf 6789194535126662774806) (lf 1187975)) (node (lf 88859811120682653817520134) (lf 117656670437462) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182403) (lf 8412526041208705155118) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510223393) (lf 1022413883174158368) (lf 6510223393) (lf 6510223393))) (node (node (lf 3288604689) (lf 3514795) (lf 6936768493214165762080) (lf 3288604689)) (node (lf 6936768500368374268044) (lf 119858445107246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784583) (lf 1035945568885194806) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194661) (lf 6493893502061884063756) (lf 7584194661) (lf 7584194661))) (node (node (lf 3825475609) (lf 15435874309) (lf 7969930279830390702118) (lf 3825475609)) (node (lf 93091568025198314593337364) (lf 117661971955796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385285) (lf 9371909873022863589454) (lf 5973385285) (lf 5973385285)) (node (lf 2023651) (lf 8191020979543525720078) (lf 2023651) (lf 2023651))) (node (node (lf 122606352326807) (lf 927840488345157684) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399665325) (lf 837756400163045406) (lf 103916399665325) (lf 103916399665325)) (node (lf 6107586587) (lf 1022405085738827788) (lf 6107586587) (lf 6107586587)) (node (lf 115457101795695841518534718) (lf 7674521155976508391444) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 548899) (lf 3178761) (lf 6494001592850987663380) (lf 548899)) (node (lf 1318945) (lf 138547525812278) (lf 1318945) (lf 1318945)) (node (lf 11732696719070832476190) (lf 8412697169198452523038) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1826911) (lf 1022421578547707918) (lf 1826911) (lf 1826911))) (node (node (lf 10403029131) (lf 3211577) (lf 7969849206241004863510) (lf 10403029131)) (node (lf 401449) (lf 1144039658604183652) (lf 401449) (lf 401449)) (node (lf 7896134315035445444742) (lf 7896161322331974303790) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563297027211302) (lf 1022418281623388198) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013707411) (lf 3424633) (lf 7969849211738563002400) (lf 12013707411)) (node (lf 105015240155279) (lf 622646) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439662223) (lf 102261024456762) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584210991) (lf 6051252709085342334988) (lf 7584210991) (lf 7584210991))) (node (node (lf 85232590957989897410068490) (lf 837756401035460638) (lf 7231970454783723536440) (lf 85232590957989897410068490)) (node (lf 31339772698647) (lf 14630715482) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 1035944469373648980) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549813) (lf 6789122473134578204686) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 7674701299961603538964) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 125353251864652) (lf 12013838499) (lf 12013838499)) (node (lf 12819308705) (lf 7822230229749414133804) (lf 12819308705) (lf 12819308705)) (node (lf 69825364451359) (lf 1022431474555158548) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 79174300680324) (lf 3227973) (lf 7010510430214329516058) (lf 79174300680324)) (node (lf 11611234443) (lf 113260301500446) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 1144009971320422446) (lf 14564270279) (lf 14564270279)) (node (lf 7584129065) (lf 1022425979412856888) (lf 7584129065) (lf 7584129065))) (node (node (lf 810731505810817156) (lf 3539327) (lf 7010591500505180471332) (lf 810731505810817156)) (node (lf 97318524526761) (lf 119859250413626) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192781) (lf 9298239979323086733370) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 7674593209172499939340) (lf 1974385) (lf 1974385))) (node (node (lf 18144022454287) (lf 810742499852582956) (lf 8191210156016643063868) (lf 18144022454287)) (node (lf 12416622745) (lf 138553901154406) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 9298239994716249522262) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783975) (lf 6936768483318561112078) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1630343) (lf 3178785) (lf 6789122477532624715798) (lf 1630343)) (node (lf 99517413531813) (lf 1135020364721520718) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 7896161321232462676012) (lf 13624713411) (lf 13624713411)) (node (lf 1004422578034032798) (lf 1022407285701640218) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 7600770206283894702214) (lf 3178841) (lf 6789140497428692369440) (lf 7600770206283894702214)) (node (lf 97318390292621) (lf 117659287601196) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 1135006070466150452) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941707) (lf 1022435875822960708) (lf 1941707) (lf 1941707))) (node (node (lf 7895918115861830975622) (lf 1105996) (lf 7674638259462424887334) (lf 7895918115861830975622)) (node (lf 12550840499) (lf 983116) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 138546787385420) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 7674728317161321299980) (lf 974947) (lf 974947))) (node (node (lf 52228882882575) (lf 954858787440328750) (lf 8191327254005001420868) (lf 52228882882575)) (node (lf 9224227824150619963546) (lf 963857187447685150) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769369) (lf 1035953266674679908) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389566525) (lf 8191210130727875624974) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1187973) (lf 3522861) (lf 7674638250666331865110) (lf 1187973)) (node (lf 127005338443943) (lf 1135024762902249558) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670170696942895236) (lf 981880382318624814) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843875) (lf 1022424878290599968) (lf 843875) (lf 843875))) (node (node (lf 10805715087) (lf 3408231) (lf 7969786161343779700768) (lf 10805715087)) (node (lf 8707709974640019669132) (lf 11677925422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 1080983764853276726) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501029) (lf 8190993956846249820172) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805780631) (lf 983045) (lf 7231952435987167510576) (lf 10805780631)) (node (lf 103915996995733) (lf 126458065109076) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307530437) (lf 9371927887421373104206) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056403) (lf 6124994650483552600078) (lf 2056403) (lf 2056403))) (node (node (lf 87421577519247) (lf 98964972765236) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091053) (lf 86867861667870) (lf 16980091053) (lf 16980091053)) (node (lf 122610245001371) (lf 1022418279878557708) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114718431) (lf 7305604288900155785236) (lf 17114718431) (lf 17114718431))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 7010555462912068419604) (lf 1335429)) (node (lf 10625756950164884619280) (lf 954865384510095418) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12819226783) (lf 1144001175227203614) (lf 12819226783) (lf 12819226783)) (node (lf 53332690034719) (lf 1022431474152505358) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 11476787339) (lf 3359035) (lf 7969885235038023893014) (lf 11476787339)) (node (lf 12416524455) (lf 1135033558861054054) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489704943750) (lf 9298122879135705120814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071983720075411622) (lf 1022425978204897318) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161207443) (lf 3375485) (lf 7969876233336327274528) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 14630469686) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781587041621250719886) (lf 9371873833230728282170) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 7010483400919983849484) (lf 8523735119) (lf 8523735119))) (node (node (lf 120407194820747) (lf 963857190736281630) (lf 7674701319752812838968) (lf 120407194820747)) (node (lf 93696104703966975552176150) (lf 15435874400) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110882003) (lf 9298194957620464107604) (lf 122610110882003) (lf 122610110882003)) (node (lf 1135041811574325428) (lf 7969714093854136991758) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 565253) (lf 3326229) (lf 7969930269934786052116) (lf 565253)) (node (lf 8338730055520019054755) (lf 8926462028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685090993) (lf 810742498980167724) (lf 12685090993) (lf 12685090993)) (node (lf 69825364353055) (lf 1022407285433204758) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 25840603766799) (lf 3211591) (lf 7674674281662374150170) (lf 25840603766799)) (node (lf 12550758563) (lf 125354929586206) (lf 12550758563) (lf 12550758563)) (node (lf 972891882211819716) (lf 837768491838160948) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13282196226605658701864) (lf 1022424880169648188) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 954862087250813060) (lf 11678048302) (lf 7010609514903689986084) (lf 954862087250813060)) (node (lf 11879702673) (lf 131953878499386) (lf 11879702673) (lf 11879702673)) (node (lf 101553901350691461164236816) (lf 1026933971449659468) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194321) (lf 7969786150348663422988) (lf 16175194321) (lf 16175194321))) (node (node (lf 34636831121431) (lf 94566926090284) (lf 8191291220809935880252) (lf 34636831121431)) (node (lf 94905178124558541550665770) (lf 139654083887216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061571270) (lf 1135026961187078234) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131065) (lf 8191147080333092323342) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 204817) (lf 3178789) (lf 7969714098252183502870) (lf 204817)) (node (lf 8412490009117514285188) (lf 116557158809684) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8338874188302428700867) (lf 8855401020266358947884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338137) (lf 1022424877887946778) (lf 6510338137) (lf 6510338137))) (node (node (lf 1187857) (lf 3293529) (lf 7969732118148251156512) (lf 1187857)) (node (lf 97318390243469) (lf 126455380754476) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448837) (lf 102261024309302) (lf 5436448837) (lf 5436448837)) (node (lf 1958091) (lf 1022439174492110918) (lf 1958091) (lf 1958091))) (node (node (lf 1253401) (lf 14228185172) (lf 7674674288259443916838) (lf 1253401)) (node (lf 12550824083) (lf 119860592590926) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 1080990361923141708) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 8191327223218675843084) (lf 811059) (lf 811059))) (node (node (lf 86441664369572614550798350) (lf 1026916381478387758) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 33539064504365) (lf 86869472100382) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311441764505) (lf 9298240003512342544486) (lf 119311441764505) (lf 119311441764505)) (node (lf 16980549821) (lf 7969930266636251168782) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1253521) (lf 3211569) (lf 7010591492808599076886) (lf 1253521)) (node (lf 1035920284480454790) (lf 1035947769988956250) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687899719) (lf 1080959575597170734) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859747) (lf 1022435873407041568) (lf 1859747) (lf 1859747))) (node (node (lf 11879456909) (lf 3228009) (lf 7231952427191074488352) (lf 11879456909)) (node (lf 26941189349391) (lf 102266661453876) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644899552838074382) (lf 139646433230902) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389500973) (lf 7231790286609372577804) (lf 8389500973) (lf 8389500973))) (node (node (lf 12416393365) (lf 16912523388) (lf 7674692308155511570480) (lf 12416393365)) (node (lf 101716973625493) (lf 139652204838996) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 1135020364117311566) (lf 134704738771093) (lf 134704738771093)) (node (lf 1728691) (lf 7010438366023221690382) (lf 1728691) (lf 1728691))) (node (node (lf 122606218076303) (lf 1135006071070359604) (lf 122606218076303) (lf 122606218076303)) (node (lf 34638576148527) (lf 8855364983772758523934) (lf 34638576148527) (lf 34638576148527)) (node (lf 1126020317460381850) (lf 1022425976460066828) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089213) (lf 6493974571253223391252) (lf 2089213) (lf 2089213)))))) (node (node (node (node (node (lf 155655) (lf 3227907) (lf 7969714097152671875092) (lf 155655)) (node (lf 122608365592719) (lf 116557158711350) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216705567) (lf 9371900839435329765406) (lf 69823216705567) (lf 69823216705567)) (node (lf 6107603021) (lf 1022401787338113038) (lf 6107603021) (lf 6107603021))) (node (node (lf 1646761) (lf 3424565) (lf 7231970436092025864214) (lf 1646761)) (node (lf 3288670247) (lf 8926462048) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 837765196256067630) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099008066820260036) (lf 1022420480512458788) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7674638256168252850316) (lf 3375473) (lf 7305757417884556427296) (lf 7674638256168252850316)) (node (lf 34637770711055) (lf 125356405981236) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 126451891093558) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 6789077436038792790028) (lf 16980484325) (lf 16980484325))) (node (node (lf 1269787) (lf 17046757502) (lf 8191210149419573297200) (lf 1269787)) (node (lf 9002857885867424759972) (lf 14362280022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 9298194954321929224270) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131093) (lf 5903651735997144842254) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1597575) (lf 3293453) (lf 7231952420594004721684) (lf 1597575)) (node (lf 10805829785) (lf 1135009369605242938) (lf 10805829785) (lf 10805829785)) (node (lf 140200551866527) (lf 783720896786710572) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332689936415) (lf 1022405086275698708) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 1155085) (lf 3195197) (lf 6493974574551758274586) (lf 1155085)) (node (lf 1400875) (lf 138547525812344) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 1144009971320225838) (lf 5436416069) (lf 5436416069)) (node (lf 6913040457) (lf 1022418282294476848) (lf 6913040457) (lf 6913040457))) (node (node (lf 10182836929063844724740) (lf 3539325) (lf 8191327234213792120864) (lf 10182836929063844724740)) (node (lf 1450033) (lf 983094) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 1026922976333529146) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194287) (lf 8191075021639542636556) (lf 16175194287) (lf 16175194287))) (node (node (lf 981871590588432522) (lf 1026907585519583262) (lf 7674737348549831868472) (lf 981871590588432522)) (node (lf 66524279136281) (lf 126459138850916) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610110881943) (lf 1080981565830070358) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 6789149494732342476814) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 122887) (lf 3293463) (lf 6936669408524805292054) (lf 122887)) (node (lf 88255274414891845003001860) (lf 981897977524863054) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12416589985) (lf 1144008871808253996) (lf 12416589985) (lf 12416589985)) (node (lf 122610245034143) (lf 1022424877619511318) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 81605370723245044590043142) (lf 3359055) (lf 7674701303260138422298) (lf 81605370723245044590043142)) (node (lf 33538393350181) (lf 139648580960286) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198019) (lf 9298086853637220974644) (lf 13893198019) (lf 13893198019)) (node (lf 909355) (lf 1022425979815510078) (lf 909355) (lf 909355))) (node (node (lf 84023517438318590189256710) (lf 1089590) (lf 7969849213937586257956) (lf 84023517438318590189256710)) (node (lf 16174686377) (lf 14227767372) (lf 16174686377) (lf 16174686377)) (node (lf 1080978823360086160) (lf 1035944469373550668) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507057660081) (lf 7010609501709550452748) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 17044242358287) (lf 94566926450732) (lf 8191246185913173721150) (lf 17044242358287)) (node (lf 103916399648939) (lf 774706005379743774) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798001593970114710) (lf 1035953265466703968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 8191183109130111352846) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598057) (lf 3162407) (lf 6936723451720333836310) (lf 598057)) (node (lf 56628540203047) (lf 116557159006292) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943860034904068) (lf 1144008871808598060) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332689952801) (lf 1130525562596212762) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 2214731789) (lf 3318163) (lf 7674593220167616217120) (lf 2214731789)) (node (lf 130304812884133) (lf 11677384750) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315496973) (lf 131948912148534) (lf 7315496973) (lf 7315496973)) (node (lf 1663147) (lf 1022439175700070488) (lf 1663147) (lf 1663147))) (node (node (lf 2214797333) (lf 1106016) (lf 7674701309857208188966) (lf 2214797333)) (node (lf 31339638464533) (lf 13825409102) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 8412679181188222074958) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 6493920524759159963662) (lf 2007251) (lf 2007251))) (node (node (lf 122606352326811) (lf 98964972421172) (lf 122606352326811) (lf 122606352326811)) (node (lf 12685107381) (lf 837756398552432670) (lf 12685107381) (lf 12685107381)) (node (lf 119311240331416) (lf 1022398488668962828) (lf 119311240331416) (lf 119311240331416)) (node (lf 14093884496544902529086) (lf 6789077440436839301140) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 7010501419716539875348) (lf 286731)) (node (lf 8191210140627843104910) (lf 131950321729590) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216607263) (lf 8855401012569777553438) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389402709) (lf 1022413881966198798) (lf 8389402709) (lf 8389402709))) (node (node (lf 1812045835) (lf 3473719) (lf 8191201127926667378710) (lf 1812045835)) (node (lf 3825541157) (lf 1080989263820882020) (lf 3825541157) (lf 3825541157)) (node (lf 127007486173379) (lf 927837187193028654) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074083391570215076) (lf 936838889090973732) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812127763) (lf 3424627) (lf 7231979448788838760480) (lf 1812127763)) (node (lf 97318524510351) (lf 138550545711156) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 138546787582006) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 7969669056758351577100) (lf 1957999) (lf 1957999))) (node (node (lf 10404368998033136959498) (lf 810734803405406238) (lf 8191291214212866113584) (lf 10404368998033136959498)) (node (lf 9002857885867424645268) (lf 125358956118106) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775721031) (lf 981901275053113428) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 8191048001141289992206) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335443) (lf 3260687) (lf 7674692292762348781588) (lf 1335443)) (node (lf 2886000675) (lf 116557158711372) (lf 2886000675) (lf 2886000675)) (node (lf 12819341473) (lf 810742494550982700) (lf 12819341473) (lf 12819341473)) (node (lf 52232909938719) (lf 1022420479438716948) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 9887797105876965343236) (lf 3547567) (lf 7969714100451206758426) (lf 9887797105876965343236)) (node (lf 11745468587) (lf 10603642910) (lf 11745468587) (lf 11745468587)) (node (lf 729161) (lf 8855473078959908634670) (lf 729161) (lf 729161)) (node (lf 8121016393) (lf 1022421581366280248) (lf 8121016393) (lf 8121016393))) (node (node (lf 99516071190675) (lf 3441023) (lf 7969786163542802956324) (lf 99516071190675)) (node (lf 91882494582086001678942224) (lf 113262180548666) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192783) (lf 8486529196882861523002) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718415) (lf 7674584201973245181964) (lf 17114718415) (lf 17114718415))) (node (node (lf 8043618172539877081226) (lf 1134993976442454046) (lf 7231979464182001549372) (lf 8043618172539877081226)) (node (lf 11511308765289750265880) (lf 139653278580836) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122609976631495) (lf 8855464093750886432854) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 7969741115451901263886) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1171591) (lf 3244315) (lf 8191048005539336503318) (lf 1171591)) (node (lf 99517413499043) (lf 1080977169192976462) (lf 99517413499043) (lf 99517413499043)) (node (lf 855787295642878112) (lf 9371783753541599313964) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 140202699579551) (lf 1022439171270885398) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 113810124955787) (lf 3490127) (lf 8191291202118238208026) (lf 113810124955787)) (node (lf 90673421238059478307651620) (lf 11543347244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 8855419039062914973748) (lf 14698504331) (lf 14698504331)) (node (lf 109412288176133264657432618) (lf 1130525565012131902) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 118208171548823) (lf 12483338298) (lf 8191327236412815376420) (lf 118208171548823)) (node (lf 3691421747) (lf 15301640268) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1135026961187029068) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 7674701295563557027852) (lf 958563) (lf 958563))) (node (node (lf 52228882915343) (lf 95666571755566) (lf 7674737355146901635140) (lf 52228882915343)) (node (lf 105015911211163) (lf 8412526032412612132894) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769431) (lf 1135039055815114848) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 8191201123528620867598) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253511) (lf 3309863) (lf 6936768487716607623190) (lf 1253511)) (node (lf 88859811120685952419553286) (lf 117656804655190) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125908377215173) (lf 810743598491795502) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332287299617) (lf 1022418281220735008) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5436088337) (lf 3375461) (lf 7010555469509138186272) (lf 5436088337)) (node (lf 8707709976289488486564) (lf 11677728814) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 1080981565829988406) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389533805) (lf 6936615359831718608908) (lf 8389533805) (lf 8389533805))) (node (node (lf 5972959257) (lf 15436144742) (lf 8191327237512327004198) (lf 5972959257)) (node (lf 93091568007182266614972436) (lf 119860995244116) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5973385237) (lf 981897974907617358) (lf 5973385237) (lf 5973385237)) (node (lf 2023635) (lf 5682272792713718054926) (lf 2023635) (lf 2023635))) (node (node (lf 105014166282383) (lf 954862085975212084) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021045) (lf 9297996769550045495326) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232909905947) (lf 1022407284762116108) (lf 52232909905947) (lf 52232909905947)) (node (lf 17114783983) (lf 7969669061156398088212) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 7010510426915794632724) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 139646903238710) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 9298140884738121613342) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034775) (lf 1022424877082640398) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 11476770955) (lf 3227961) (lf 8191210135125922136086) (lf 11476770955)) (node (lf 466985) (lf 1144039658738401380) (lf 466985) (lf 466985)) (node (lf 8486430125394151096454) (lf 954858786567913518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 1022420480646676518) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3449251) (lf 8191210140623480274976) (lf 14161191059)) (node (lf 96218744414351) (lf 13825065014) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491791) (lf 8043708259921224646714) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523735143) (lf 6493974566855176880140) (lf 8523735143) (lf 8523735143))) (node (node (lf 102815008776339) (lf 86870344695838) (lf 7674692312553558081592) (lf 102815008776339)) (node (lf 34638307581975) (lf 138553095848026) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 1135023662652194900) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547861) (lf 6936696425724523053070) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 106501) (lf 3227925) (lf 7969849205141493235732) (lf 106501)) (node (lf 11476983971) (lf 125353386082380) (lf 11476983971) (lf 11476983971)) (node (lf 1564857) (lf 7896017206044386557996) (lf 1564857) (lf 1564857)) (node (lf 69825364418639) (lf 1022439171136667668) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 94567463469188) (lf 3260741) (lf 7010555466210603302938) (lf 94567463469188)) (node (lf 11745452195) (lf 117658348077086) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 837768490630168628) (lf 14027399365) (lf 14027399365)) (node (lf 8121000009) (lf 936849884207251512) (lf 8121000009) (lf 8121000009))) (node (node (lf 954846693886673028) (lf 10604306462) (lf 7231952429390097743908) (lf 954846693886673028)) (node (lf 11879702701) (lf 12483035194) (lf 11879702701) (lf 11879702701)) (node (lf 62127843418129) (lf 1135009369001230394) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722499121) (lf 6789194529629104635916) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 34636831121435) (lf 810742494416699399) (lf 7674737350748855124028) (lf 34636831121435)) (node (lf 101716906541208) (lf 139653412798566) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976533143) (lf 1135024762164019286) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 7010555459613533536270) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 139271) (lf 3211553) (lf 6936696430122569564182) (lf 139271)) (node (lf 125906229469349) (lf 1135020364855738446) (lf 125906229469349) (lf 125906229469349)) (node (lf 14161584323) (lf 8412670155297269645356) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530088606) (lf 1022408385213284378) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 7600842263877932630150) (lf 3211609) (lf 6936714450018637217824) (lf 7600842263877932630150)) (node (lf 103915460059301) (lf 119858310889516) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167996997) (lf 1144013269855109172) (lf 5167996997) (lf 5167996997)) (node (lf 1941675) (lf 1022439174357893188) (lf 1941675) (lf 1941675))) (node (node (lf 963853893275631750) (lf 13825064965) (lf 8191147093527231856678) (lf 963853893275631750)) (node (lf 12148170915) (lf 16912449612) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 139646433230924) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 8191237151226128269324) (lf 974931) (lf 974931))) (node (node (lf 52231030431767) (lf 963865986695086126) (lf 7969930297422576746566) (lf 52231030431767)) (node (lf 9224218816401005428890) (lf 86867861487646) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103971162662587912732344344) (lf 9298194966416557129828) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389500989) (lf 7674728318260832927758) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1253509) (lf 3457327) (lf 7969786155846221561878) (lf 1253509)) (node (lf 127005338427555) (lf 119855693693018) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026937276495052932) (lf 95663954509870) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876195) (lf 1022425977802244128) (lf 1876195) (lf 1876195))) (node (node (lf 11879456911) (lf 3424615) (lf 8191147090228696973344) (lf 11879456911)) (node (lf 8707709976289488437388) (lf 138550143057966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364581849158054887438) (lf 1144034160575987766) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315693645) (lf 5903624713299868942348) (lf 7315693645) (lf 7315693645))) (node (node (lf 12416393367) (lf 1089656) (lf 7674674293757002055728) (lf 12416393367)) (node (lf 99517816152213) (lf 131955623329876) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 1026933971449806926) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056371) (lf 6493929531958414721038) (lf 2056371) (lf 2056371))) (node (node (lf 105014032031895) (lf 1026919680013271092) (lf 105014032031895) (lf 105014032031895)) (node (lf 139100905971885) (lf 7896134291938117009438) (lf 139100905971885) (lf 139100905971885)) (node (lf 1126021967331868874) (lf 1022420478901846028) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114718399) (lf 7674539170375017906196) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 7231916391796985692180) (lf 1597573)) (node (lf 1297089471455674392) (lf 963872580610506757) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 17114325167) (lf 8486529181489698734110) (lf 17114325167) (lf 17114325167)) (node (lf 53332690001999) (lf 1022435872199081998) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 13624270987) (lf 3391803) (lf 8191246163922941165590) (lf 13624270987)) (node (lf 11879653541) (lf 1135033558995271782) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 8855419035764380090414) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 936839988602601510) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 12013756563) (lf 3391869) (lf 7674737335355692335136) (lf 12013756563)) (node (lf 8781442908838841073806) (lf 786486) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297806) (lf 8855401027962940342330) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735087) (lf 7231844329804901122060) (lf 8523735087) (lf 8523735087))) (node (node (lf 120409073901723) (lf 981871589111578654) (lf 7969849224932702535736) (lf 120409073901723)) (node (lf 93696104730988573316399126) (lf 16107044960) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748167) (lf 1080980466855444564) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 8191075022739054264334) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1155205) (lf 3162391) (lf 8191291198819703324692) (lf 1155205)) (node (lf 1351717) (lf 9060679756) (lf 1351717) (lf 1351717)) (node (lf 12685090977) (lf 837764092583657516) (lf 12685090977) (lf 12685090977)) (node (lf 122610245099727) (lf 1022408384944848918) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 43433863667727) (lf 3260743) (lf 8191183115727181119514) (lf 43433863667727)) (node (lf 12550758539) (lf 126454441230366) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 837768493180338228) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 1022425979681292348) (lf 909421) (lf 909421))) (node (node (lf 1237015) (lf 12080685108) (lf 7674692301558441803812) (lf 1237015)) (node (lf 16174686383) (lf 12483231802) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595529) (lf 1035941170838618188) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194289) (lf 8191147079233580695564) (lf 16175194289) (lf 16175194289))) (node (node (lf 52229017165847) (lf 954857687928700972) (lf 8191327249606954909756) (lf 52229017165847)) (node (lf 94905178124558541550665754) (lf 16912449656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191327264458147414166) (lf 1144034160576036954) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8120901689) (lf 6936804512115580141582) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 335889) (lf 3195173) (lf 8191075027137100775446) (lf 335889)) (node (lf 8412526037914533249156) (lf 116557293027412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 963864886311043116) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 1022425977399590938) (lf 6510338129) (lf 6510338129))) (node (node (lf 1140973581) (lf 3391835) (lf 6494001599448057430048) (lf 1140973581)) (node (lf 130304007577765) (lf 131952938975276) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 1080966172666970166) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958059) (lf 1022435876628267088) (lf 1958059) (lf 1958059))) (node (node (lf 1677910037) (lf 14630821978) (lf 7969822193439333613606) (lf 1677910037)) (node (lf 837768498751226002) (lf 13825212494) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698602707) (lf 126451891093580) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 5534689832924518449166) (lf 679987) (lf 679987))) (node (node (lf 86441664369572064459407374) (lf 1080959577006932014) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570860085) (lf 1134993975837900830) (lf 68723570860085) (lf 68723570860085)) (node (lf 119311374647496) (lf 1135033558257041510) (lf 119311374647496) (lf 119311374647496)) (node (lf 16980484285) (lf 8191291195521168441358) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1384593) (lf 3244337) (lf 7674674279463350894614) (lf 1384593)) (node (lf 1035923583082487942) (lf 1080983766262743130) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 56630687948871) (lf 95665565122606) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 1130525562998865952) (lf 1876069) (lf 1876069))) (node (node (lf 14026940557) (lf 3359083) (lf 7674674284960909033504) (lf 14026940557)) (node (lf 34637904994343) (lf 12080218164) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300615) (lf 1035953265466703926) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315497005) (lf 7674512144379207122956) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563877013) (lf 16912539772) (lf 7969840213335401267248) (lf 14563877013)) (node (lf 134702591025317) (lf 119861129461846) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070630109380) (lf 1144027563506270286) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9224480056518695862450) (lf 7305586271203111387150) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122608365592731) (lf 1135006071204577332) (lf 122608365592731) (lf 122608365592731)) (node (lf 34638576148511) (lf 9298086841542593069086) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956382669815962) (lf 1022431474018287628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089201) (lf 6789122476433113088020) (lf 2089201) (lf 2089201)))))))
set_option maxRecDepth 524288 in
private def p32612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c0e6be86371b5132c638f871719614b8601684cb25c14c06312861b1ae54bfe25a84b908b94bf6038802504bd471e7ea91cb09de471a97dc0210046069a409c7c310254be64dc89b307fa26ea97bc78b055a4bce20292f2a5eb0d1417b52f38e3e1f9e3e187e6a5e328643098a1ca4a71e2c37a87d98f861f628f8c34505660bc2446c143122e22341cd4873921a21ca466c2ad23e11f9e3ec92530fcd227648688cc9027204c44e459f8b3e1dfa977c35f0efd4bb63e482ad07fa0ef219cc03f00860ce415782f0a5d721dc451520ba4161d826c8cd9100d14ba6187831507b102c60348d9101612a5e391869a91e72434479481992262064034453b8a762a5c03452e78b4616ac10848d591aa20fe48c883ea5cb087496cd2d91085235e46b8835923620d26c8c821102d35b642c82248c1318143044d439106239c41846098c1618246a14d558216051a6a7cd4f0c2e186430d8d6c9a9f353c6bf862b1b55353e31686311ac9352e6a78d4b1aaa181c6cb4d4b8c02180c6a54d4f9b7a353c3068d90a5c705e40a952e18932148a96fc92f25bb245c446490f922e243c3b048d99226236296dc8551053246441452d992262162410c91b10414b5e08180889acf18b43188d66a5ab227c445481b80d2206c46d4a979032244c46848619226218254aca95152e0222969c0f9011106ae0c28088835306ac01481a886930d241a38088a5a30aac1f083c0a59f0ce4966c727064116261e088a50be116062c087670b114b2e3e7872f09921fec3b785f6a5771f3c2fd85f90dba4aea964c45b08a615fa452c8a5115e2392963c7c9080223aa959c7b32565234e48b88d2a58b041404452c3915e2292960c33706394afe19b832091f3243447c52598f92100492c49298f920d4c1ff83bc8fcf24a444e87c50fce1d641de52bda406247295dc76f0ff524ae93786e8918f24ac463525b8cea496a95cc7a90e2e1f9295bc0f701a94ad637087790bf94ace0a1839ea3c31f448ef83d723c20d6c1ae92769097246442552b190b64abe40d8068a3bf1f4437382bd057e477a44bc913112d237646e889b91ce226a481c7110fc91b3e48186cea55b1c14943c4c9250d49ce3e8877d06b60d7493985fea557159401a52a98fa217e43be83d8923f15642fb480d901a247a953c52b0e75204e409891d0fb14a963e882b9082e0f52951c7d10572109439887fb0ee20f62950c0d10a3d4a7e3e882b9084a1cc41e887710ff54a762e485828fd71f143f5529b8fa20afc0d183d6a5330204042822aa52f1c743f547e18fa21f82475c7ad0fd1203e40788eaa52b04640d352938232056a948c7930b05178e2e585988bbf177c04285e2a51f156c2ae8034a51b1f4421387faa5171f4420d87fa8b8b1f440cf926c8b7f17143b785bea5131c7c3e287ad08161f9a943c7250dd14a1626584c700694a0e3e287a90e2e1f9a34ac6750d294a0633c872b09261ee4350527f85321a2293ec6790cfa09ea47fc81311fe1b3a93dc6cf123a24ac47f52799242237a93bc4cf24e549d605181a124e7133401a52718062069a47bc8f7125d49be33d867d006949b62af86430bfd49ae3d586370fc9231648688c4a4d30a5c1489134a4cf479c48352658f8a1f9a931c6770f221c1c344526181a20ae42118320a4bf0ae4190525d8cee1c249144879a4a624a2408c81110f123de48b88f692032404367525b88fe1a5292cc3530779495e36086cd0e760bf427c5255855a0d4c1e247e58f8a1f92929c92b123921de4868876a4a321dc4868930a49f036c06c802900fa0552926c2790e5a09f2925c1110271492602982790e5a484a40dc9051035491e2298496871f010c14c823104bd0e161c28769071d02ce01f82e10165491641a891b10ad064e2af85f88323064c0068190a487039c10d4117822e04543bf524186aa0f4291fc7710efa16f291ec59d0b4a1dfa91dc295052e43aa91cc04102fa022234bc6790d2e1ba291bc23104ba096c3cc8388a46b08c412e52338cee19ec2395231894a444288cd1190946128488d5119a23e129c88c522f8a22116424a522d846e0b02915c4ad0952446a914c7d105661ba22dac0530b69489e029829d011148960898134a4470a4c1d55221834a069c1e785f50dd14856089817d02690006146800f00020b1c1219215065916d613e8033093116be2da85af0efd487e25985050a95487633c87cd0f6a1dfa90dc2e5242d4866089837d0269485e01f80b2a42b21f442fc91b10bd48460299210a4270a64029823104f9484613e801d0111483e029829b04fd22ee48c88baa41b1f143d6840d0fd9482e48789171141482620c91eca40f1ccc29152058332067401a5203925622722a4c7c506a61eb41e291f50fcd150e2a180810a9147768ee85fea35f123401a4f47a35e3d1c26f91b0a3db1f4415983e907a91e3e339878f0df247b2900c35507191a1e33b86868fc30f4c1ea87690dae1f828ffc189078947f60a181daa3e71f3c8f951fb8f9e157c31f84c90bfd47e63c686fd07c61f628fbc7c50fd21fac3a686bf0fb147d6496889f9242227a8f9c55f099218fc2fb51f186a20ef28f7c7cb0fc147b61208682a3d71b3c4968901924224028f4c7830df61f628f3c92b125147963c987e0a3c7203c49951e18bfa1df41eb51df8bfa47762b285670069) (ReplayFast.packedGroup 6 0x483638e920ca753050c2e6859899830d4c66053a782e6054a9d2c2590d114e8e33a87b1121d4e861aa83d2a4331c8490c539f857e0f529cec2b926994e6e45c87c0a73302fc390830aa72f06cc0db9094a72b050c2e79094a727056c949811b07a54ac6958821aa7232064416538f810e4e3604185e6a71702fc3909302a71311ec2cd5387872a1f022f1c1430f6615442f14cc1869e33029c2c6e705e50efe1a983bea70705e40ac538188120ffc642537f853a09fa9bec07f010608aa9bdc26722c124ae0d181a1079e24aa9bcc08108e54dde2588472a6eb160c2c0879708e54dce2ab8582a6e301f42a6536f86aa0e22991d3230ff54db617386e8a6d705d40a95369883e1fea9b3c83510294d9612c87090d1d4d8e03e85e6a6c3106c9ab535f8e661ba29aec2b307a14d6e1aa877ea6b3027406d535785664d329aac2bd26a70afc9475351812e485a9a7c24f05dd4d361f39240a697105c98d534980560d7a9a3c47b0d314cee93f933b04f14d162ac857ea68721e43ec53418e5a1a6299fc23504b54cf638686e8a67708c4344533988a6125299bc7d9257a0efa99ac7290f6a12d434c53338e521ed434c53318aae15fa997c1530052036a996c463115a01a2995cd550a394ba638392e8a653026c069532782324c960bb8152a6471b7c1ea532186420c8c15b827ca63f220c40b531d82fa04d298dc2b907a14c6604d80daa62f045c09a5305902e0cc64418330a5eb1e5c34352e98f221a1a970c09b01a90cf619e833b01114b4607c80d8a52f040c11552578b46179292ac29f04c549461a183410111493e08c8152a46f205c44183329197157c2fb45979196234c2cb522181ee036290cc2a90d9d146e36e851aa3ff114c24c51f183fe4882058c037016116263e48588a3bb1c8492b4d55809e4c5a490c6772609246e01092e092331f3c8ee4917808648da48ac40924a1244e3e491fe8a9310042a449118fa24ba2466c7c9119924360248d5492171c1497a49058e0a47c247ec7c925a123c6028924e91db0ff492a48eb8f8a23aa473c17d2431049e01c8126848b00ec12242478076091a121c03b0485118e01e846288cb00f423240ad806e02b2057c037015d05260248148828f01240a3414b8092052a0a2c049028904ae01c812a8183011c06040c5808e0312061c0470185031e02380c684d7012c135426d809609b2134c04b04d109c60258270825b00e40964467807a119a124c03b049109be025826e825300e40944483809a120a242c04d090912060268480890f013424347e98f8a1fa2404c905101122de48288b690db24144364863920a218a412c905104922064828880905f241441748bf920a22fa403c913100d22d648988fc915f244c45a486b922621aa421c913108520de4898836912322bc4484875915e21d2429c8ed10a51b3e48686ce9187243448548b9922e2452443c917110d22ce48b88f0915b22b445c48ab915a230a454c8e71155220e473888290df239c437486591ce2192402c91b1009229e48d88b290cf246c453484d9236213240fc9191151207648c88668ec324443b04069903e01a240bc81d00d1205640b80689017205403440179016005a404c809002d201e4038016900b201400b48df926a1f1a1e0c635080e06241df875f0f8a0f0436687590d8e1f1c496892111be17c28f4c7c5252d0ef63e483bc878b1f241e243bf8f920efa1e1c7c907851fb63e191e88f8f1f143f645f18f8e17c2341c6730d054c2e02a930aa613013c98452ff8cf64bfa971c05125c54ade02792b6952f19e454b52cf855e4b3a965c6452595492614c9248a49b014c92640b381fa02ca8f2c7cb23c949fe33b927ea4970104925524780aa491a930c73324c14a4e0289292a4d71c74935526d8f9e49b20c9c7cf032549063e89240a45f01549175235853248d290ac041242948960209224a437025490d427980a609e213dc05304f509f6029827c8503014c140449980aa126224ec0550939125e02a8496892b015424a449b80aa126a3fdc7cd0ff509fe029827e84bb010c12e45fb8f9e17ea2fcc7cf0bf10f663e883d88bff1f3c2ff45f78f9e17da2fec7cf0bf9247e3e7891e816f00fc05b40b5807e02d211ec67d0479117633d845c8277010409d4137808204da09ac0410269035e02780d681b7013c06d46a18cf21a820aac05102a9055e028815682b701440ad415980a2056206cc04f01b1034e02780d281ab013c06a40b9807e02e209cc0410271054e0288152827b010409e46898cee1a22346c6770d191a7e33c869e8d3b19e434e469b8cf21a6a34cc6790d31096e021825a84c7010c131425f8086097a130c04304c111ce022847288e301142384477808a11da23ac04508e911e6022847887a31f441e843d38fa20f4a1eac7d107a90f5e3e883d6a3f31f0c8fc468b8cee1a2a347c6770d1d4bf602192fc86731c1419c52b58f9e4ad293ec05324f948ce0229232a62f034c04e9315813e1ba2989c4990cf6116c3bf53118efe048c8f1530f8dc60afc15e877f261b15842b18034a3c71b8c37080a524dd233e3e2871d09f21fb48f188cea61713fc22c8496a613027c06a52518e3e18f405f920d24a20c32983d3070c52186c60b53079b7a18d460d53058cfa1b8c12f82f0a607130429484f89ad74c0c31286211ad5)) (q (ReplayFast.packedGroup 6 0xf62578caf528e22bdc1f594910d622bc4a49c79123dd524638386b115e1523e0cf83d2a91b4b0c49a9264a913067c9fd432f852a03a40569489065d522e074832d015a5226410887ca90f499436383bc8ad7221c45c890f06da15ac3e054858f721a629fcd3f924c9520e15583bca9032bc457986b115e9518617782f5068602d29a9c77d28c24d4c1eb547f899a11ca8fec40d23f951f63b88386a8f30d54a3c547b81fe485aa3cd201070e05f409b547784b21c2417754758aae1792a39c78d07be1f62933d2670fc951c63088aeaa74b1c249d253b58fa24ed2a37c5430a9a51b607c8522a8d7055ca34c11d02361dfaa33c09301e602d2a32c72d0639518ea29880aa8c30d6c15e83d6a8bf049ca2ec3ab28b7226c41d483d89421144094883d08c55166349826aa8af1c24344545582ee0a741db4871915621c2a29c83f103a051413481b105f2034aa28c0e7006e0124085942da85a2052424c7990d1d148645588488a37146c290544f8e521feaa24c81711060cbaa1dc0830bc950c6082854ca84f01f42f24c5f81fe152a62dc145002609a262ac7630ede160a456c8ad0ba2173c62a48ad98b6172c62f483d915a20f2a10c1830bc9507e043807f0a9548c608c92e2a21f129440c50038daa1b9c1774bc58e161e548f7413982d6042c2c98148825715d42bc877e80cf019c877812b020a509a095c1392462019c877849f008a04ac02a8089053e436414d90e5045a0a8c87d8453095e445423884730ad215ec33f941f20051af61958bc480cf019c78e849f1ce239cc91884ad0952444c88780ff08a611cc23887970a8a141c27f86bd0171019e24f80672841508e08f877e80cf51240848029005e00c42b480672006508c86c8043095e4454095806500c2127c7388e73246212b42549113221e04a44198829289e3e640469431287647fc99c847305860b2c39584eb0a0a13fc3429105018a030c88b86e905f2073c16083cb2155513e014802301f2142406b80892672491c39682750b521a6aa24c56900ce508c86c84af222a127c91884ad0952444c887944900fe0a64a278f990a124ce492385a9152e152aa27d0e50952443c9188067200604ac0328061093e0234a188301267213ac062882d02ae20dc82c944b821604a2a24d231095a444c02a9003008612bc88a812b093e022407c8f990bca50c6257911500ca162c2d185ab222e41640859430a83708d412f4067895e4454033857b0271492e1bb813480cf019c09cc4a9221d019ea1190d90256127c03391050706512409c4067a8464364095806721f60df409e4067a89642ac0478061059602b441388831046225ca1190d902560194033941b06660be435c83b1075e0d84925813920b200bc1ca90e5289b0a6413c544ba84643640958043064e239c9128383089d51260188470a88f15ec09b544580ca0184033824310ca20ec4139443824e00340565423859212bc88a806500c2019c24f92310952443c22994230ad215ec8019443104602b4006800f025211cc41c867f10c60912a21c4af222a12a4887857b200615a40958065106e04a4084810b20b251062d58156a87f044c09b543d904602b2a1dc4af222a019403085690af6400c05693d7025150e60868128a86f0fd48f254358a0a16dc24a5433812a02d2095c12b095e4452a0fc367283d50c60ea890d285f2104a16c835025150ae05081a6a853127c238541f80ca019c123941f025904ae0959427895a444aa0fc865107504ae095941f0bbd50961ca822d04d9508e24f9421a46212a4a105111811a030c0578821105504ae88884eb283e05e482c817f2006061487d807d00c2127c7388e730ad248c425485050a12141c27f910f222e3e642bc845323fe0754348854d08e61cd433f812b105a030c045808d1e3a22d690b86bd8e121ba416c86888257042c0328067106e210c45a812b028a0e8c35e5111a83e4444889807d093e15129f5c12727d6051a888c49f0946129c8889339221d507e03e849f0bba507c2a291130946129c8889421a21e114c238541f893e48c4254848d08e2443aa0ec08d0189506e030806705960cb2a0cc09301e60352a0bc7550eba50569329413a3ea0ef2a08c097281f03fc05a53fb8992191c2ff51afa61a4fec2de8151235d503614f825ea8174a149f4540985420972a03c60b169950160dd816127fe043c4168843028d14ee255866f01de14eaa01d1bf2376199c8854dbb8c4218b46dd47598eb20ef2a00c0e301c243ca9ffc09101854ff607780e51f254fee98685c0a3ff12c48ff53f9917224ba9fbc22d04850b7616e825ca7eb099c48a53f382fe04f29f8c35d07ad4fbe0ba8158a7db049c9f5c83510814fa639586e8a7cf02540d353e58136069a9f1c0f301714f8638f87c6a7bf071c7cc53dd910e0db29edc291255d4ea62a893a8a7b302b49ebc82510714f5615c83d8a7a71e843f44d9f8b9e172c6cf530fa61e0f429e8c11902a94f3e1a7839aa79b1e6c3bf53cb8e564f263dc84930d3123ae20688eaa78f103c3f453c1881e4f029e2c7590f8d4f0e1ef88cca7831c7c3f553bf87d24d729dec403055a244a9ddc2af06414ee615786e8a76f1cc421287faa76b0d549879240a7670f243bf53b1a50a1ba29d7c7990d0d4da63989368a75b173c3e053ab8e3e32ba9cec4172739) (ReplayFast.packedGroup 6 0x581607b8d54ac0712cc24b56018b0215fc3cd9224a84f20a441f80c3001a0512191c081284d0c6e19186df063557fe38a830aa9271c1ca4955fd8ed247baafdd2410f2a57e636b91eeabef17ec2fe855f0cb557d6398841f0572113419055f38876352a8fec63b23f957c61f08b36abdf103459444758cf619dc23a55ed8abe19042fb51fd91d647f44298932abd70cfc96655e98ec61dc41c455e7805a00c42b281a50bf95796226874aabc7025490b55e1aba2577eaed8ba2abbb1e0ca3855db96e2184c5a655d9855a15228eccfe123b613bc8ec55d1aba2575e30795d58c1a2d5aae9c5fd03ce17da465c643119557465bd95cf8c222d1aa17c10b285d512e0af944aab9b11c4ad084550a31572e3808688ab931a941d85423892a55dc24c41218242508aae3c4e12b8b023406f80ae85b30b6437455c38cc20872ae0c22d04d156fe011801b02fe12ec04455bd896a0222ab3c0912acd56ee0f6822aa9ef080ca7b55b98e6a150aadbc66d043956d62b4847085ef15a42f342ed85da1b5c17b55b1ab62097aad9c521090956c63cd8582ab5f519c9dd55ad830a0edaad5c25b2996097aa87d50f043556a607d80b4ab4f049c922821aab4b20b441b8126ab4703ec90b55a188a612c4238559f81d6137c057559d811e02baac8c167037e5642acdc7b70c96352a972c16103664b940a355398ab217f2a17c15f285e54e2accc08d2b2f037c0615595896a1252ac9c857044956460859544ab1f04640ab558d822208040aa558b8222055aac4c5590bf1561e25d85e4a21f01348875585846a0d7a1bfc117026d0dc61bf83710efd55c60fc9570a8872084a21545ba8b604b2ac1c4e5015d560603e80810bca155c2f3557fa8d2553aabec4bb02061512abdc45508e555e625d85050b461252abbc72b0d3555d60b39438aae704842ac81ac86f70dec90a4097812e026437455718b4e4f42ab7c4bb02f2169c2f0556d8072089442b8859106a2064003812891bb176446e83b0aad713c40e180c2aad30c1c06054bd853252f2ab3c4ef018555960e393fea85b00e4a16556388a21a4c241556183f64ca2a23c113288d4f460bc93d0aabf2ad455c8631158d55762ab85c6aab7140c28786e8aab312ec2a64d4b8e5e1fea5e2c7830fb10fde1fb8bc496df115c23b46099a9618245b7861316952dbe3048b6eaaaf191c2fb483d821a15cc41e555583f24f42aa9c593028d55460868367024d54de1449536aa9f05e42d38154aa9b205c44d83aa91af04a446b85d68b6316c408e8154aa97144c98455498a2a1252aa3c285045a091a187c09d061e035aaa2c21d248a04a2aa1c4b10a2a4ce2a71c091018150165638ab1080a2aaa756c09b24dd3a16a718b9a9c5f0384a024e2d9c5e3a1475683691c5955060708e1caa7f1ce473d553d86ca05a4093553b82be54e60858144aa6f0e441d54d5f8d46357aa9ac36927ed54ce021803f05e954c695787bf11320ec2a97c0e72a5b023c056540d8cee19f4a06552b82e6044409b4e2faa5638bc1b18e28aa570d941b38e86aa530a441458e80aa4f00f401d8e8aaa4b12b42548ed2aa3f547c40a552381ce03bc6ff5521aa1a2e82a21c8352885547e41a812caa3b2d443528b4eaa37008403680b4aa331c2c3b283f523dd545e1be94d6aa2b024c06b54f18e7253c2a79c4b529e553ae42281469a8f19dc33c94ea9a8b35246a386a51a8923560a388d50bad544e09a8582a9ff044c09d54eba9d653fc5d3c6a90d622e9a66dc6a519b553260b994c8aa2320a4060550f90aa20fc0a254d78cee19f4a6b550d8cee19e45ce86a51735542e01480b4aa13142424b550782c2051aa82c04d00923922a81c0ed246d54063b687790cf219ec2e185c10a0a125aa7fc6770cf253f65d886a5175153ee33c867d04f953e6336866b1dbd53de2869418a9eb01d403f80ff020a2482a79c6790cf6168c24c54f1860251224a1c821015924fe49f8943011153be49d893d011153b625b8472a9ab0104a6a54eb8cee19e4a74cbab17721a8c5d954e781fe1532a72d2150b05538e5ce86a3173d530e40c94c2a63f4c7c19654e1871e0c72a6fc0ff0a8953762598522a9b718dc5fd54d9833a06649374d658c7a3592a6bc2a104bd3b9e76e8ee70b26393aa6ac113012a49baa69c1050a95534638887a124c94e963cc93a49037206c2eb54cf8da21b5c19054cd871e52f4a65c7090d0d51060bc9440a993044409a54c78aba055aa62c4c90a3d16ce2d985bb0efd530e42c8222a9830a7413e54bf822205cc0ab54bd8462096aa5dc0fd242d454e1839152a9730d6c15e83d0991314d42978c88a96f068c9cf54b582fe48928c0cf4d22860b248c047478e92113a3a0c7470e821ba2a59c051009e084aa58c19f24e652c2955c6e7057a4aac2fb54afa95e0f5aa58c19f295e0f62939c77d24e552be37382bd057e2462a56c5550be14e6e9cd892ea9571eb493254a98542098aa53c02f04bd52960ff8658a94719e43dc93cca53b049494e54a18c0a2bb29e6c557279951c69a187e495e32bc45798aef100251c28efc77d0be6477c1ec549f8c821feaa4ecaef0ffa51c6a388af6a93705dc0ac528b8e5e4a2a939c5ff099e49ca578caf115dd51e61279478a933124c3dc85bca92f17cc8f04d6d903235b2a4ac4c109e952462e2819f0dce))) (q (q (ReplayFast.packedGroup 6 0x4bbab57c2bb056e00d2b56c12103495aae2af877ead53061c1e145cd8f0e1732b53c09f09a15a9639984c90dd159be04a81acab5f0abcb3795af24920bbab26c3572c99239639487b50d3523863e488e111ca243c96186cb078915ae3c3856aad2b12e4238456f8ade5a52b26c2b12c995a8e36a86e705e95a86021803f05d95a7e0c48b96ad3b099434d569b805a00c40d2569983863edab4bc031035d2a5e3dc8a96ac6743dc85381cb20a5469637f86cea11f3e5c82b81d52219115622a84d08adf15bc2b991a49ef73f3c84781c31ef53f3e0df81bb1f9d420e8419632ad2b409c2b6902aac67440c82a81d51f29420eb19908303863de2b49cfe5201207547b1569185660d541f683d6ad1f1aa45da52a78e264a9ab46c1c31eed5a2e15c83d4ad1317e42fd877d1bc31b9c1eb4dd99bc237643528ddcad0f1ac46ef568587b21b7c37387fb0ede17fa9eac42527a95a0e461873aad03518404a82f4acff03f405c55f9abf20f5ab3ec253006959ee343966708e149c601692708f4b115423845cd8f4a17343e0567980aa124401a56778dba17fab3ac0ff2bc559ce18e831b0e664b82995c6df0dc61b9c995567184ee00d2b37c2f328ce0c6aad7d5af05e559b6028804f042159aead08686a5534aa437385faacd348fc97185c6accf021cb32527fa4fe09eab32c25b0d11598e38482db0d114a8639992a0acc30ae421183d8acbf025405b565d91fe241a447c2ad06a6099c1cc830910ee223aa3ec76328f94d3e158934eacb71cb434d54af833e52bab2cc11102a9595ea4d815902e60e2293bc77d06b249dc2ff5655899224aab29c5f90bf6159cb28c4cf0069593e2b284cd0bed5936127823c92531f6495e8928ac971c1415982ee8d8b0abc38286e88b1318d40c487eb0fd21b1c36287570b1159263ec887911d5591e015802f034d591601582b128c121d643a8926ac870e3c2835343a6864992aeed473257a4f0aa41c35107ba520aab6c1672ad923760b888dca81719e4a0551af8c9a46ba987c7d1261d24ae3e8892aaa8b059caa252ab857e4aaaa2fc16928bd14ee0b7853aa6270154989548d8f5a5232721c0df1c854b9608792e4ab231e84aee54518cc25642a0bc16128a14e9e08893a68d871b0ca0b53a98f664ea2490c6d31241245e14c8916ac6b0d4cb1a54ab8e2252aa7f4c1691fd14b5e02892d6aaa305a4aa8556781ca559aab5c0e52ad5558e2549562aaa70594aa955e7899a579aa9ac2852a6959060b38128a223037c888563f82f64a5aa2cc28b28b158f631488eaac771814a03538b8c4e4e2ab16c7b52c5958862869620abf70fbcafd558d8306561aaabc1732b19511e0bf9446aa231324aab53f7850a4fdaa7ac6d329e950d62599434a83b037ca0e42dd853e0b72a00c0e528014ff607893fca41b18f4906490d82be2432476c7c911d9239e02088e690f7544443d4ae995e22ba2b1cc17b287d0c3e07b830eaa2b03cca8a544f8f6a513a9b2c79926c94ce62589338a61712cc985524984624922923c4b1248d48d60219234ac6f1ccc0688324a91b1004a469258ac6b0aac20083bcac6706ec0df8fc6916b0d6445a5631895e235e0b588d68d7f1afc3609414ac5f1e541f991ee89fb02fc390840f0c7a1f1c4988877113a0c3436684fcac5b193ca27562b9a1a34d41fe8cb283570a8c0d556298e5a1a721c0c29f04b504f60be813d07020dfab13c0ff017158963cb868cac471ee434f562184064b42b0fc087010a09e4b0ec02f02ad586e024816510314ebe12d93af04b958661458681045a0912b0bc0f701ae0c3c98a56158c9a16fa062c01101890c6615d83192629584607c850d2b6b07f4970540f8e661472844c7050e9522be01e88af1032002c231508781fa578a837c0f72651411e36f86e70a4513fe27f84a9210d3fa61b3812c9c87139488844ff89fe12948444527836a538a283c6d10dbe0bba27fc49f08a656d47219047093e13fc28384af211a41bc784808f00ca0184ad085270af6503c7f4882d106e50e2837c0ff20dd570e07c80d6aaf303fca14c0970169503e27585050a12423cb0b8f7aa0c7028c05086e89c87390c78484af211a418c28384ff093e41be22995a108e615343cb95caa0c7114c2839579211e13fc831806500c2041408180f920de415c7bd82c903860234056882110ae570a9ecc1030a99390e2838e41812a503a45ac357006913fe27f8507895a422a27fd61108a655e484788b51e120154022806500c2127c7218e412b4211cc2b4857b0d0a3fa429384eb0a0e142427f8f7b0dd202349ec82332c2a50a441980a11052411cb0bc1cf01854f66032806105860ac49ec96148a4f3c242299579211e127c2a2810301f2415c7bd81c30cc2149c5a6542980aa01940308e431c8213ac283850909fe1ba47bd8233011a58544198829018a030c17c81d9039e0b0484283cf208d22d6229849f1c863904a1484ad211603fc23987970d0a151428384ff012e22d2b0ad4390252411c08480a100695846257908c8a4f02340328061043a215442b88291042030c05684eb0a4e422cb0a80c12c2241bab0ac49f2c2704142a2561185f20c0483382c920c65136118944cac1f1434b06c0f90a89582e48c9609834200d296bc17525ad4b561a9839f25aa0ef29adc7d126b5581e1ab83592509) (ReplayFast.packedGroup 6 0x491c2c24bff8aa20efc1ed8d9710cb1e9c3c186be8aa71e242a946c38ab21324905458d90de219413586a5048915461ed83bf07ea0fcc2a88789186a30e42ac86c28aa30fcc1fa83db08020d4c3d386cb1172221ca43854f0aa216343c98bff1873200456482ab2c6a52349618711126a334c667861b258d16361ed83f307ea0efc2c68c35986a0aaca468711100233222a8c3db0f4e10041a994870a9e1b2c45c88870aa21e4c3618bff87460db446bd29d0f811b0e1f983f507b61e9c40086c305562b22361d48d24161c4438e84c9198915461ed87a708020d4ca43854f07e60fd41df858d0aa230d426482ab241516361fa83db08020d4c3d386cb110e0efc1d1836b047e200493184010b1a315c3588c588b1b5adc1208d988aa70f6c3d3840106a6521c36588b925ba221c1df83a306da1f041cd810b095e163446b455199862ffc61a44918926171a1dfc7e3077e200c1df87a70f0e0f6c2008353290e15442a9854f2ece1b0c1f884911872318c6d282ab2796523438b8dc4987313248f98c61241512463d3878708020d4ca4385532ece12446318d7317ff0aac38e948c892317343c39767092224b444f963515c5124620087a724ca4b1c941871d192235ac3148d8714ae295419f8bff083a1242361c3bf0b9a1e9c3c383db08020d4ca4385510aa61b0cbb38c7119a23334393833f24b242242928431259e02ec61c91f3198d30e6200871d0c4a523436688ce877f1e9c3c383db08020d4ca4385510aa61b0c1fa83f310025da4bb5892d113e0efcb1a8187186e47ec61c576ba9a24a0c66593cb17615da636184010f4e5da4496889f2c6a2b22bb4d4d124ca1c7466257678f4e1afabadc71d0c6e1f1a92cc3b907f131c63d38353282a1b0c6384c918e3e3242630c2ab18c11afe1a984010d7e1f6492c975aacb71ee4b2d576580fe01f41db42df8f72122c2de42d385a60b7c3744c918e3a3242bb1c7230d395d863dc872309161a62bafc40129062c3aaecc71f2bb15cce03e9732a79f0e8c9e7575d8e0237863cc8de0aeb71afc9a15259923a1b1c9019258aeb317d449549138e664ee22e6c9132bbe173421894932e7552163969484aeaf1b7493657558fc6200aba9c35307895d4608d815aad3b1ca43da969cae9f221c1b552bf8e624afa9f2c1fd27c95d360fc9392ae9701f41a545cd8b9a577cba4c3eb2e8b524cba2574787d6524aba2c8012e755d0e246845cae830d740d083d2ae7b01440278208a7bb4f74491572d8816536ab8cc3372e5917362e695df0ffa2e92b5bd71929a1173658f8b370802244caef85692e820e8c36183db07ba5cf43c88707173e2b64a6895af125e1aa445c86870d122e742e695a1289a588c5c046c3874610041a987a10f921b2c36196b6ae835cf458295df2e7f0fcca4955af866e56ba905c40106a617dc2fe8615030e482c3f4573d92265cee5cf97398d622e6ab9bc24122695cd613388a125ba0e62b99c14f044e5ba2b98c02f03494d1e260934709e9244e40095de819301fc06493208443157c31f891323f5087e10f805d044159c6a34815a89231c9c321855f290a12442fb81930dce133c0cc967106394fd615493f4ae5f484c18e572d855e51dab95c7ff174952663e482ab234b13048d2520ba3ea0f12489c7b90926526491885c68d931b34364920b122552460cf864324e65242b94c3ff06a6062447057278f42240ab92d063035956a604a95a8ae47103c9325721880e520aa0ac4050e3e0ab4a0a571fa0c60692b8ec0d10e664a84b8dc6e7064157b6a4f86dd2bd95c66496889f29055c5e39084c111fd5aee26296baae2b03441085713a5b2052ab88c6df05e55c3e38f9590ae1b1c043435651ac9e59442fb570b8e0a0bca979c3e105561bf4979570986a20ab41e14dc78d62371ab83c4032bb95c1614d834aabbf15a4aef57038dce1334267953300695c0605b965f013217f2b7fc19f2df15bf63db877ead5b1f3c3db86412bda064c37084cf2d595bee26486470bf55be63218192acfb5b8c9a14de1ad9259f22e2c19f1bc21712b7bc55f0c8217fab7ac04300820e32b79c731293d5bc63228d4aa93f1edca4f565982e65962b77d0ef20e206ec7db56ed87b25bae3b887faadcb034418d5661833e5982a43c7c5290d5abe41480c6a9b71c7c9324d65a56a5abc2fe4c0b981618eca6d4c0b9aca302ab71c71f2dc91b2e45086caa90f1b0c3b0890f25861b2e49794868d871b2c3614dbf81760c326b7d6e31b7e18f431a8d6e9b7f36fc3198d7eadd3084410696e78136035ab72c71d191d5b8e60e8c130c622fea362c7270d895b860d181a124dd5b7e2b58922ad0b1924213819f2d095abe2b285672d5e1ba2b6ec4b708f15b6e11f87910d115b66336918cadaf08243fc820aa7db042c0af93ecadab19446a556d3acf21a62b68c42526354ee6385951927715b3e25c847888531edc3988428ad9b193c3fd56cb8ca2513a214c64f08515b2602280430d1d59f6b3e8688ad8f1edc2de56c58e6210a621487faad87025c05b56c18dc21dfa93bc35724ed5afe45a877ea9871b2c3ae83bc8a6714cca6156bd895a2062b5dc7210d9d5ae637382f090db09a44368844ad6f1e9c1a7856aad6b1e649ad4231846209eab59d2e106415ac63098b14a5b74b6c10e53eda7da0512977c0310066)) (q (ReplayFast.packedGroup 6 0x235e15683bc90cb1bc495344918f7212423ccc91f0d971b548f246c3856209e22f6c45308e5153e3cb94ca877f31c46c388651962219463887a7077e153cb968af68a9f0efc2f6886518e21e9c1a987c9126224bc36186730f0a243c2a78ae30df235f457b46c390ca31c42f683bf125a227c3d389311b0e1f2457182ab2ebe2eb45ab87990d9618343618b7a8d972bdc38f8b57113a2da4baa86250d9614a426087010cea13d45da847b26765d8a3b5c52f0e75154629a86f10e750efe638886508020efc94187a724ca1c746c38bff258d0efe2f6886518e21dac3e48353125e0efc33987a70f0a243c2a7892d113e234c96e89310bda21946c38c7108020f140c38ae316ae1b2c5b484c923f64fec2ff8b89158a18542e792b3028609942cd86a508f615421dfc5ed10ca31c41df876b85562b8a1dfc8651b0e31c41df95d516f50efe1a98401125a227c1e281871b120cfc39385ed10ca31c41df8ae32ebe25f44bf8bad0f321c0434386890e9611bc2368253067e1c9c3e795891aca583c37384cf064200d445a843702620e22365c71d234917b61a987a718e2361c432876b11ae2eb43658ca1125e2bdc3e487850ce6243caec85ed172d1dae36588651b0e31c420087a7193a24bc3d383530f9233543398785121e153c3b54cd591ae21946388bac8ed71e9c638886511ae1b2c5d6893115ee2d5c6b98cd48d9721946c38c71260e4c0463893070c120efc1a9840118e2219446b8bad125e4b743588bbb0e0a36a458787a7066e0abc17994670e4e0c7c132839907420bbc90982552a361e6cb508dbd21121dac3bb80ff0d320e2425986caa60f4c1c3e78c71077e36f619b82af05e60bbc3f18dbd10054c1e3828d889b7b519c393874b063e03fc90980b50cf2025a5ffc621176a2ffc5b44da98f120e8c46b88651b0e31c420087a706a624bc96e88b907321f0413285cf17122eb4b2d8d6b8d4a2ed246bcc711b0e219446b8cb1972e31663018b5691af1c2446b8cb118b2219463893a5161d32c64328d8718e210043d38c9da4ca4b1cb968c91196218849e58c9c98b31e241d188651b0e31c420087a706a624c4497889d110e4b7445c8da907360e643e0816504ca0a2c2e885d30b9e2e245bd8af70f2e1c7caec82670d122d5c0c3810f176a08fc8fd9623152e0dbc5b4847b177650b431284c11b79235e4328c71077e5c6458788d70e120efc157833705de08fc4328d8718e210043d3835307464c1c4978c591ad64b1a983c78911721f042e885cf16f62e243cb930691af0efcb8c886518e22c3c38482af0cee1f3cb5288651b0e31c420087a707461e2462c88b90f8217445bd879711ad31664978c5924c9235e2ac878907460efc157833705de08fc3d3835311ad35ce3668d72a92b14a4a4a53078aae235a980d2c7260235ae2c6930691af221c45c88d706dd3286963972d0c363282432cd871ad621949e4c611159d4a76391874aa4171bec37a8b4e90cb361c3088d8710ca183c5a34d8998e25d52432d63510ca4a741df87a70ab22d4c1a28d8904b251dc801920a9b13254c4aa929d16a658d42ac8865077e1e9c1dc8b4f0ce61bd46c493c915d5362638283450f36156415795af083a579c21b8d8902620d641c456359b0e18145a554878c0a2e4a432c86507be2bfaa0ac185089d4ec639293b0a7935cb46be8930a4170a9c905529d9b0e184443283df15fe4e946c3861124b31ac45a74d8798e21f8c6c38dc58e6a200a46ac16511a936f629884f49b53012c024839e9b4b182c5674b738d624e945b94d879b0e2e7a6c4c2ef05e6093c01a9703012a17f26c3cd89280e361c6c4886507be35ac1df87a7171a2b6458287cf068a1c146d28aef0e4e0abc17995212af21d2a6d2c559055a5cb44988b4d0df6482c6be86e70ce651dc5cd4cd58ce61bdc66a4d9d8efe3666090835e9b2f11cc2c34d8998e22e8a6c3c5cd16e135f61568cd51ae712fc9054d6b87c2219266ac7c90e3e0ab43674cd1ae9e2282638ccd118e235ac66a86b10c062d3a6b5ccd119aa5ce269ec24f2c8931c666883bf18e233263588cc899ab0efca494cd38e164792668c80119a22e7c3018b5299a320046388b92999b0e9c1d292b09993524c5c74c71877e1e9c4008c710ab2524c8f286d50e16482c1558cc795be1ac456d4c71877e524c638880118c931c640083bf2926173466386b118e1331e66185cc998b14bc29a8d3c998718345a94c718c1a2d3a489c7cb122531965bb8c638d622dca61cc4b90b0d24d6265851e8d9704cc044458988be161a2a9cadf07ba2c2a2a8d62917690efe2a983bf07b621942a88c38877f0f6c20083530f4e1b2c96e8887282a0efc2c4458d81a2107419b8733277516261d1878906da0dac1cd83990516162441d944a8b1308b42c6455387b6154c4328551055658d4a4692c30e2e1c7449a92c70c42186c5b485891b4a4f2c6e24589877e15442a983db0f4e2194155948d0e2e1c74b1a92c3126a4b1c5b486210e1e1b0c2c44bffa7962e222c4cd9d279236222a9c55107b61e9c5ff855310ca162466a4c61895e20622c4c3db07e231941559635291a4b0c38b871d126a37346be92c70b1236f431693cb1b511626155948d0e3a1b0c6be43c1878247d42c44c3998722c3a62cc71d16d1315e2e087b9248d30e61f88ae2986b) (q (ReplayFast.packedGroup 6 0x18c2008ae880c709a463a80630c36088abfcc6790cfa0be418397f8aad319e433e80c12ad20be4bfcc2811d35383e07080ed1c1d5fde35286a317715fd633c867d053609f29b3c12d009a12949b357f3808219f433d809b022600d2bf8c20102455fbe07097ed81825fae41497e990aa086abf3cb112fcb2f0c1ef8b42afc738fc3498e48afc319dc33c97b4afa35f4457257df895e12b476f57dd895212bc76a57db9d16551c74d57d98cf219f4a6057d78cf219ec24c863f092d5f5676886811d195f4e0cb819b24dd5f465a183e117855f3e33b867d2f7d5f366fd84e11da55f2e6f68e6d059239a21bcc25d06f20bcabe4c29301da0ccabe3c6790cf616ac24c57c59d021a0474d44758af611d2be1c36728bd5f061f8825c88eb12e423a42db8cee19f416d97bf853e0972a9fd53f1cd9588e73a8dfb1cba039c0b39622af7b0034b2057bb89d60362756c1191d595ee666a97b78976152abdacbc1175e1a945db53b58f2a5bd49da57b3976e2f043548bbcaf63039cbd7c16704355eb625d85e6a5a712ec96957ab8b9a2e8252ec5cd14b95d7e1f1893eacd325944be860512bd594e2ab9290ac8b06a40d2855900565942a47c71d2ebd369e25a84bb0a3135a6b2792052ca5346e1aa948e981f1c24128964497fb346c6b48bfd181d35ee02880550b8d30661a783a30ad52ff65de8d7b183218948f98bfc9af72ef4314863d23e635ea607cd1b1ad22ef4b348c0f0c52369ab34c6210c763062a3cc7712cd135a659e819f0c2a4aa420c8b3c9a5315649fd4d1b9ad21084a3c8beb1a52188c3138d1f23e6346aa3cc41b1ad14ef693787cf0f2a1dfc2b2855928f200d26b4d3bd1ad15a1633191129ad357b46b496852f5618e46d357ab9ad23064b42c6270c3e303a6b4d68525962ff43118d68ad0b4b2c6bd53bd8c2a139c9de92cb1a354ef630a84e71a52187caf68d1e89cf067cb4287710efa4ef226dc4e709b61b3abd4c64d041956f602a95bcaf0703d463fd765089d2f3663f840d08162f3263fcc7f081e2f72b7bc3552f05527e149950289232324770890089075bdc36e949e8443157c2648491044103160bb955480d301a440c88ab105a031424157a7a526425a184c71b06115e961f082ab080a5e8e38f874cad83034c994939ead7f06d47ea54138966126292dc7af24b549ee3ca87cf0dc2133cb5f4de18f9e5b042ff49298dfa24a22b3c5650ace1b546f052658f624b1a459c4cb019e148a409c32b10c91f9e33986f524f6494a1e1c81307851d4e34188b31246494a3a6c7e70e9a1d4ca09474da4ca1d343f354ab880252aa975c6ef0fb10c261fe8bff04ce4bac1844cd186a24f0c1ef878d19a14b0615792c0af431e54a268279053a0e1abcfc35b057a0f629f8c46d0b0d496e38c925a827704eca7f93f0a5831cc4960579d8e1647bab5dc09500695aae1f696ba9ba31f3cb554db98f3637442e58db897cb083404d821097ab2f946c48bd4827b1e541c3813d071937862678de0af0f48d434d56bb8f2a0d54b7a9786acef199c8e448d7a57a235a403cf9d03a6417202cc837100e0164093475f8f921d7a9ded6770ff523f62aa81890be1238e1f088fd257a494a3afc63303121314b5d88a311c64ef43af85f0af0f5e1cb48579b85920cb2bccc23305815e1ebc393569aeb189c6ba4d178ffe2c92248c72b092612440fa852299d333a41df8d16aefb0efc58e57238e3e5c8a3cdc5d10b991e56bbe87950b9a1e6abcbc40f08162ababcac48d0a3113f63918a970d32099427e5793877e2ca2bc8c3bf16491e6e3ca879b16e11e56bc887950c221e6c5a34795af221e543cd8b7aaf231e54aeb44fd88f613f29e0c629278121e643c87ea8d7f0f8435f4c8798fe1004643475995ea4a2459346c78fd61fa43638758af1f1924b6256bb855a5aea470c8e10be15dfe49893c0a78b1f1438e84c10d9e228c49893c507795df63cd977d16f1308e3518c22a91f0f9ca47577daefa5dfabc6c7110fd524a615583e11251569e0b395a6af171914bc4c4c90bfd5e1e1e7892b2d02093c93a548f8832523abc2c41b269a1b7c3fd578387ce0f4abc0c5a70bbd5dfe3ca8bbeaefb184c5aa577b8e261c546494ddb8d521a8c6ed57798e5e1462bbbc7110c761eac3f25775896a1262bb9c4c90c8a17dabb8c3452e155dbe04d81aeaedb18f48f4576b903220b4b96576989923282bb3c6210f56240abafc7a10fc950de3859436aeb70adca3157558842566aba7c183011212d425d851aae7300ac01781acae6b034432684c9240a12349034c5b908621ac62d572d811a0302b8cc2e1210d5c0e25c8045009e03dc0d556db82f64892b64c35d07b15ade9318baead6b484c34456a5a0c6069ab2dc663232d58d6ba78922a6bf0ae49af562d8ab25442b11cd912a5d5756922812ca997042ca1643c1880e0f02a31c7cf2d494a76380929ca7d71eacbad53b98cee5ad29b1c7cb27714cee0259462a60f059ca165301add203dc10852ed910e5b6c1b552c786a65cd45ff52b3813e1152953c4bb0a8936f601782c09b531fe48524d89877e36a42e6860f0ffa36245ab4da996b2362630685cc878b0ffc1e24d87883e57b25e5c3fd179535f638396c89ae701f42a24cd581024d8a650c0d1240d3276210962c98e351a40a94bff86a64bb2487c10b27d5) (ReplayFast.packedGroup 6 0x125c41784eb0a12559470b437b8096121a0c0c4471d5206041bd843f821a005441a812706c20da4a6b8e8a830306040a580ff007e005442f816b02be3b5472384bb244e4b5c74d82a11d1610fc75e82c72a690bde72e810d002a20d473a8167024e0d84a6b8e8b06d23af417b853b887a3aa217bce7502ce397401c80ed103220b417b8e170a4e0c04243d7d91d350bde01c8e7502ce03b440c88591cba005441a95750ad200fc0a581250ef21dec33e867b009e024c01a812302ee53dc76b81b9043a1994bd68ed48297005442f812500721de43bd867d0cf63b4ca9297d91d36012c09c814b1d520a1c2258e7502ce121c762889305f20c0470b804f05ee14ec01f80f3012600d4bf880d28a770bdc22597d91d36052c75482870096549401c8dfb050a588a17bc14b1d525f6474d80390096005442f8139050e112c73a81671da654942438ec511260c0470b804f05f21ce441a867d0cf607ecab0809b2632020403a807d006a13ac084853b2c820bdc76a48939da61ce4a929304890f0a1c02582ff0e724c121bdc43f1d790a1633b867d05860b24a048e8a829710d41bd8e17090e37ec046801510be5f6474d81390096549476988210072059c0a58e8b2b8a0a1440c8859105a4e440e08892a723030c294821c890f10f433e867705ba3a2cbec8e9b002a217c41a8ebd06d254d416194bb012a3974086812702ce10d2111c10d04450dee00a885f2fb23a6c09c8835009e121c74584471cea059c1bd803f012649bc08486af1d7a21ae1b4812686f75f6474d801510be04e42438e8b1bf60dec2f0c43d1d79121e02782a3002a208433b867d0086535c12e82dd06c20b0c6fd94432a5a057c72e8ead1c8d0dee166953482733b4c33b867d01e203940758ea91c2e37ec35782dd06f63af474582c32a690056bec884100723a6c025886b1c8e057c14589cb102a00542f08ed2802b005474d886b1c8e057c1458039009621044e58815021604e417c80dd108222f425d84b31daa3b44aa985930d2606c405e84872f76385a00ace9b10d6391c0af828b0072012c42089cb102a178400a8ed28bc303c40778ea9086b111c73a4015908221ac4e58e471d3621a445e8139097612cc76a8ed10b2651643498015090904e674d886b1c8e057c1458039009621044e588150eda1dec3b986790eca178476a950126263b4421a81388bc33a6c4358e4702be0a2c01c804b1082272c40a81250ef21d940c293910b16161c2f053918216057c0a48435872e3b1421984351d51272e72386790cf6127ca9284a51da2125c24c85050a12162c76b8e1703aa243221ac0ed086a39d2449c4331d8921ae74d84491d520a1c0258039103a224c40a80ed10d5224e0b3886b889639d21d7c58b0cf219ec2c885951daa5dd4768426980960a2c40a40639c2e06c403195a52e59019671897f51d361dec33c87650742019423e82671d160e2c1b38b0880cb01940b68c7480cb0194723800318e9019602882690082044493783af00ca0a2402593a710d6224c4e58e1701c231d62268e749397024c0f48dfb01ce39d2449d3a703620144020811124de022c144804b112603340f489cb256239d2449cec504ca012c36c86e31c2e0c94ab489cb272121ae0d880510cee19f410081eb03ee385c8f18e751cba038416e8892875f019413480410512012c37086e30cee19f41ca83911c8e3b140288111274e49bc1d781b1040207dc0528e751c2e397416e816d10d6224ea71952727210196144881d1c8e0e5440e8e4700ca018424f9525094a04143a48ed10a96487c27585091dae385c0ea80c718b620b2435c0e101ce385c6fd8201062a024c06e80d284d30e8423e8269072210e4762481d893e5f742528817af8e3b4223ec77b0eca0b6c1c4940c84d338c40b482891d1608b41b38269103a224c1d543af872a0e447238ec502ea07ac0a9437b812652ea001c003072a0a2402583ab075e0dec7459527045a0d8c1348ebd10de11f407080e701da385c6fd8ea90d5f024c059447d8cee19e440b86af0d6e33fa001c3950512012c3b6877b0ee619e43b28893113220fc40e8c7504de000c0098149028a162c0df81bb03663b5c70b8e5d2c223b4c07792af093e11f21bdc3950512012c33b867d07560ebc1b0940d04c23aa416180ed065a21fc4358c7504de000c35788188447059c093414baf9e0b0c05640639c2e037c0538047036219e433e801300c65e6c0fb81ff03ca391c76b8e7502160584718826d105a21ac0a58e9b05020be4111426d811a19e433d956b2b2e3b4c27584f32c063b420a5c03710c2052c1bd8eb28297210c3b6877b0ee619e43b28289072a09b440c814b093e162c23ec47d26263b42bcdc1091cba04340878e311c8e010402891e286f70dec75e88e7242a3a2c1b082cd27ed31d6144839504d1088e0d88e1701be5cb441888830cf219f413e92132fea0a0c745979b1d51018e36c86e300c60c94bfa832080c7385c76297f9011a037c0d89569105a21ac00986790cfa0a0474d80631c8e043c08583971cba38c41348289050a3acc4738e8a80c7385c76297f9011a037c0d8956910522154416886b0212029c02880631cba478c08680411c61018e0288ec503621db436c81f903c23b5c3fd8e752fc2018c02097b11c61018e33c867d05023a6c00981b129b2))))) (q (q (q (ReplayFast.packedGroup 6 0x20e41bd82691c2e011c40a885f085e3a2c1c583672aa2049c72e81090026090c12384351bf60b247548b0900ca1a941d644358cfa19ec01f96ba885f000c769837b0072018c00a8eb302d209a470b8047102a20840a4883900a2049436c86e30cee1b4c33e867b008611f4754842f06c2049c084800d021a00d472e80951bf602b416192350e963a6c18f873906022bca217c015024a11f475480471d6605a401c86770cfa0e3c1308e9b058653c2134c0031da60dec0a4883900c6014400a8eb302d200e433b867d085e3aa421a8e8b00863ab472e810d024e0d841b2838f04c23af474d82c305ca09a46fd8821011d10d60a48839085e3aa40018ed306f6018c02880151d6605a401c83672aa2049c72e800700263ab440a803f10be37ec1648242885f014400a8eb302d2049423e8e8b06ce55440938e5d0212121c756437b81e203bc63a8ea88293000c7698863029204e607880e502723aa470b8e9b03030a6c189927c829300e40018ed300c600547598169255e012c74d80151d6619dc0a4838f1d160d9c4a04149824a1dec33c876524260e2a031c49f0956128c40b8ed48007000c72e810d002a3acc0b4806306c2049c41d889b024a1dec3b2838b071219e49098e9b2a6e3b140a4842f1ce905260018e5d021a0054759806306c20a5ca2f81250ef61d941c5867924263a6c1ca8e47009605a4093883b11360ec441a885708fa3aa441c803901da089410d92af0372127c2e98ed71daa05e42d385e480c7000c72e810d002a3acc14b8169007219ec0318127107220d442b81491cea060475480ed043606e40d98ed71c8e50d47688249809a12949574181802a049423e80031cba0434759816900c6049c41d889b1072218c14b867907625fd4bed87490d62336a0a4c44d02923a2c0018e5d021a0054759816900c6049c41c88251d5206046fd82c9011d0606b1381491d16000c72e810d002a3acc0b48063024e20ec44d883910c60a5c33c82c304922c2400a8eb302d257220a4c0031cba043400a8eb302d2018c093883b1136049433b847d071e3aa474d9223072210ec762408f811e03a405640638006397400a8eb3052e05a409280390eda1de43bd87730cee19e433e867b0eca0d9c1b28e8b1d7a010c23e825f25fa09841c782e51d52021c1618e9b1bf603a4025952d10462064887881d1da254249884003802a3acc0018e7500c60d942228ebc80c70054092877b0eca018c1c581811d6605240328afa82933a2c6fd86e30da63aa417882c91591018e0018e75030237ec1bd80151d660a5c0b480390cee19e433e806304c20e3c1618e9b2886012c40a8b090d4e2c1a031c0031cea06046fd837b002a3acc0b481491c2e10d40f28ec52ff2018a21ac1491c2e00543bd81250eca0e240018e751d6610fc72384350a764fb221fc10302ea08aa21ac1d3085e3b120a4c0150ef604943b283890086000c73a8eb302d2013cb08809b03c63ab49378ed71c8e04241d78127106620fc29d81488303000c73a8103002a04943bd876503020e2c90d838886f703a42268ea88303000c73a8103024a1de43b285872bc62c04a8c8b0f0c1e2c12001c0151d6605a4092800301da039c0708ea91bf6385c23e803f2e32013cb088ead1c5a3b5c72383af037e243a001c0151d660a5c0b486770cfa0dec10d84351d8a06041b0836706ca3a2c75e804304be4bf4130838f05ca01fc1618e9b1bf610fc056808b011a49bc70b81192ac2391c17c8002887f208c4138883087d060600a8eb302d20dec10d84351d8a06c41128447104621fc0c08439002a04943bd876507163a2c75981691d52178435b96751bf51ade01c82c9015a510c4db800f288a20522f0c7790eca54642c38b010c1e2c3a0c0c015024a19dc33e847d1d520604130838f058653d474d832d05f20c049948e16830300540928eb302d200e43bd8765071214ec1d5945f1132001c0858181255d14ee33b86790cfa484c74d83951c8e04640a980832f81111e00a8eb302d2225c41b83b1024e04b42e8810b1daa48c4723437b802a3acc42c885b1102052c745843f06c20dea21fc0151d66049423e8ea9052605a401c86770cf219f433d8261071e097c1618e9b010e443c1968ed10602125c2848e1686f70054759812502963a2c23e8ea90526216442b883502d200e40938007021620640c0c81d1c8d052e42c889710ae217c41a816900720a3c1b381270762001c00988190d6e091a00ac14b03020054754844b1cea059c21f837b10b110fe076821b086e3b1421ac1c503823b5cb088e1686f700547548295089639d4076816706f600e44218819103a272a142c0ff01f237ec70b8285011a02b200ac181002a20d433b867d086a37ec01f809505ba5c647458ebd06d2111c73a8167024e0424085926f00a2391a21ac015104210d421f8e17011a02b416197cf1d160b342f0443f887e060400a8835009e026c2238e7502ce049c084810b24de391c243c07703ea054a21ac0e7086910fe1b094d71d160da42f042f7862a55820c0c2f71cea00544108e5d030237ec21f84471d5110fe07482852a590bde72e81811bf6005441081672a5e10fc142853b1d79060672e810d06f6005441a81811cea059c093836129ae3a2c243829105ed121e0a586790cf6127c030881d094a391c4e58ed1108a) (ReplayFast.packedGroup 6 0x149a115c0ef2a8107be6ca86a51b25079600181e5087e03d402780450ef619e433e867b0eca111c22281ef08ea12e422680890a76112c2788389006a13540668281054907be22380f5045611143b686d90ef219e40f781e903e217043fd91ff2fc210bc3bd86e307a214f65c384ed96360efc59944d58dc619dc369867d04be09849be86a705e510fe0f284d500060eb437087790cf211d40bd8e1f0a7a10fc8ff8e19108613b4ae9853a9087163c2c98e232b76381221fc53d02f611d421f876d0ef2170cadd85bc89db11d470f84af0876385442186770cf611cc33c91ff1c3215a423a8e1f0db21b8403984b71c3a14742768e0729aa37942708b4889db19a44278e052cb207b42768e22909f043c0e488d4908719dc33d847689db17ac2768d628a7b19dc33d937885ef111417941e5800613547048195108639a4148803b009e011433c867d1cf612b417b84751cfa2204736953f109e03c429e88612c3638ec088926f01265f2ca608e6b03ca4fda29ec0f111a211d473e86690a7a1384a338dec91030bdc23a8e7d1cf619a42248e6f0f7e2e8217bce7b095a389ca338ded01d6220c17b816902d639bcb818e7c85ef210c73481811cd608b402582910076011433b867b102a20d417b8e51110250e217bc1811cd603dc027867d0cf6026c75680351c76042499d839705ee39c2441d46710861b6437186d32a7e1d2cbe582f115bd22062b484769087210c1d6484f9cde1efc4274843908639bc0ca8e7b0cee19f423a8e7d0f7e213c16e8ded09c22d52427c6d90da654fc3a58bb89087545c1d646a78cfa19ec0278093006a13c63bc877b03d2078c09144d58006135427886a7090e351a41dc6770cf60dea41bcafb077e2bf2415c95112f60efc4a5482788025f8240ec395285d205e37c83e125ed1ade27586251add1a9e0ca800289e319e427592470cee19ec73b84ef09e1135600186770cf653b400180bb0db21b8433b8679087e147426a45e182be532a29dc447045513c6a768e7a875b1de433b867b0eca11dc1d6847289ab2d845b186a516cd12ae5ae8b450172182ca8c8b68890f1b6436995e4888f19dc33d808508e510fe33b867b26ed10d620297e0885f3b9c217858f0b223922217cedb0b2a39321d7c051023210d21d6c4b90b050dee25c8472832b19dc33d94ec824b078411541018b264b9200ac7492861000e0ca8ba1020239d400a8125000638c402086e10ef219f433d897b0bfa19ac0898065240a3b5470b954f158606ec7234195800638c40808e75032a049400a864306f63b543cd8ed5000638c402086e10ef219f433d87650bfa15fc3358a5f24090dee02086e10ef205fc2f2807329b217f20cac125000638c40ca804f2fe64ad20cac1951c2d07ce0bf9586832b000c7188195274e391a0cac1011cea19dc33c81bb157a1a9455f4101824a00540018e310db21b8433b86d30cf205ec0ca822b2532040408180f52fae3aa47698e170a3a3b443a5873909de2ec4bfb8d82832b17a400a86790cf606c432381f103ce07cc0f68643093a385c72e8ec51c8e3b44048810f088a3af41dd8195109e2144421882f2aa6559c76a958d1da504960928d46850b04449374125824a2004121426d8cee19e4a8e42698cda2d32121d63b18b22e8a0f2c361299104965c6812502932e5c09cc6111695049636995192c5e2b5c33b8b8f0cfa2c0c13082411d15018e3698765088a47ba00ac6e10ef23b5c2fb80151cba17ac0318b8d1696197433097cd0c223b5473a81032ab220045cb4063a8ce005472e80031c621db436c86e10ef2385c09284eb0a3e148c07f84b30026162c09c8e4700c61704717817f045639d209cc7790eca54acbe3857e824b385c76b80031c621de43b281252a5615fc09c84f109e63b4c76884bb2f8d04e676b80151cba17ac37087790bee2d72092c0151cba3b5c70b81cf0bd61b843bc85f70eda19e433d8e47075e018c6098c090cbe17042e38ed30976125a031c015042610ec10540158dc21de42fb8ed7000638c43b686d90226019400a8dfb29aa0254028805525f635ec0d68e470a464a341d78d4f14d500560018e3100ca029c00a86e11c2e3b5c36c8ed30a3e5f3432f84f11a7500560018e3100ca385c06f8ed7002a040c0828e751d52070c330826d105620a44108855050a08740b68eb2802b000c718806302fe48941b084bb0dc2019470b80df011a3b5c02086d90a9a1514275852300aa5f1c72381d5018620b4414889710aa049473a963f089607941a48eb3002a3b140b195371d35049633081610439018e76b80031c621db43bc87651daa15fc031865d2a5617045c04065809e5fca031c58b0b1e3b44009c6790cf6504a001c0130005005636c86e30cf219f4a7d937d03ca078c190828080270054759812505260a3c754847d1d15000e0018ed3002a3acc0b480131c8e042c0328dfb0292049c41c806310c604e20a4c0151d6619dc33e836106ce0d947458ebd05ca0982032c0131c8e042c02480031da600547598169024a00e46f186d90cee1b4c33e80eb00c6049c1b0836706ca3a2c23e838f04c23aa474d95250e960b0ca8c83950e7202c468094491a1a135418182fb0fcd018e02480151d6605a401c88392a4a4aba009c0031da600547598169024a00e43bd86790eca014403181491132)) (q (ReplayFast.packedGroup 6 0x5fd4706839517b250cc10540b38166049e284814c81671b4c15280b32e321d948f7800308be013ca6a87790b0e1b84b0885f7075e00fc049926f0212060433e867705ba1db433c85c7024e13ac0a28e251c6e38a47158e330d021a4c2ca8dac828b017403080030cee15cc0948833107222ec45b81451b1a366c3058466828b000c22f97d52ac65f12093c2a50126037406b8337210d02ce027803f012649bc15281810cfa19dc16e805701ba1dec33c80b3028a035c17c8315122205340a381271d0239547468e890d262cec1dd84431d0d051e08480030dc21de433c8e391c7a38fc72497e3045a1144a2c8b3b0bfa051c434414d8cf219ecb01412780061a0404980dd028a035c15292b7009e00fc93781810eda1de43bd86770cf21d9414294f702a23784b6280132fc2049c71b8e2b029a38ca093c093256e1db406e80d72d8a5f843bd87650ef2378400186810362013c01f926f0212060433b8679024e0da43578ec31d2e3afc0a6cd670d263702093c05d00be19dc09388331072212c4319547048e395c752800f1ace063a0a2c67d054a19dc16e8093009e00fc9378109016613ac2868509028a03740be81b9029905f60c080030eda1b64371877b0cf2395c72a8e391cbe558c116818d0d2623043fd83d91cb22cec43797e1080a51620a6c67d054a19dc16e8093009e00fc9378109016613ac2868509028a1dec3b2876d0ef237840c0805f01ba000c22f86d90dc619e40c5818d0ff60f640be97e101a60be40a697c50d025f54ab18e890d26230459d886f080209ba0a6c5090a1a013c01f809324de1db43bc8677182a18b460685bd029a4b4c19a93e2831b080418a80d28317000c33b86791c7a5f8c34085eb1b8105f6068867d054a19dc16e8093009e00fc9378109016613ac2868509028a1dec3b2876d0ef237840c0821500ba000c22f86d90dc61fec10683d92fc20a140be8e331d3a3a34bea818d10c620e4093955106d2062a0c6d54706d20d9c0c5cebf087a3ad20bec04f007e024c9378109054a060433e867705ba015c02e80610006117c228817d1c565f140c58833117636ec240418b830219f433b82dd1d02013c01f809324de0424093955106d23a5421e8e9682fb000c22886790d26558c59d88bd028e3a24202840118f5051e001803d0cee19e41168681100a062c6e041458ef61d943b687791bc20a940c0805701ba000c01e86e30cee19e47528e931cca393c76e822d028a114434086932ac6307c6e088bd040220141ec818b1a5d05160d881b701a60c5476640b3816606c40d981bf2832143473240b3854a024c027803f24de04240c0805d00c2037400180b301ae13ac2868509028a3a9474e84510b2a0b840a341458ef21dec09f812302120a9402e80dd02fa541c0a2842f072a56fc1518ebb0b2a3ad20bec845107e22fc42a817d1dba198410f417daac6000a059c67d054a19dc16e8093009e00fc93787790ef604fc091818100be0be418a817d108e02cc4378e571caa09acae0417d82120a940c0804f00ba0374a8381450b16004c0c68397072a3b1c7579553054605f49698eca831b042474c8e9d0726554c74a8ea3054656fa059c2a5062a0be404980b3009e00fc9378109030219f433b82dd00c2017c0018847108220fc437884d114e21541d6826b1d323a5c1dd821f0322063430186010022118a135c67d0cee0b7401f805f01ba0e5c1ca8e891d5e08b4151817d04d6022425986931d8d0eb6454886f08220eb474495c11d31104674b95c11d0d0eb61dd841086f321b40a242e1908a22fc24042a588ea519c707419585060a5414b8291032a3a9a080c821106a5ef40574003800620ec080421d89464aba0f2c12d106a564a0cac6e30cee1b4c33e8e8306f2535a088c81510425672080c003032a0874080811105c23802088c1e50202000c33b867b08e6127c23b856929f205bc08885d711b2216407782248223079408080030cee19ec10e84730962127c043808508ee15a41d68111052e0a4415282e189c209b61368b54854b37bca8b8df48223162c17094f90cee19f40888037054a545c12f8df506c21efc46e42e1ab165412088c16f01de53e495788db0bb253e4a864101800619dc33d821d08e612c424f808500e611dc2b483ad03ca53e40228edf1bfe3b640b7803701ce013408082e11036162c2c9858f0222392c771955523c50b8614b82911d72545c74841118b16164c2c78e4b1dc6080cb2c4101822604440808e60843b07940018195043a519c115421d80060eb410e951b29a9087636982e12a2e1de437085fd00060654bef81e529f2011436c8d470e960a8c07e84d5043a05bc21f8edf00a20a1491c80930962387c28e8edb09de12aa10ec6d90da6000c0ca874b2a2e079410e84f12a52519c70584471c1913c615194fa89ab0a8c33c867d1cc639540b78291088e09f472b44478076012c6b6428580a20a12170c4471a8e000c0ca86d90ef619dc369867d0eca1d2c16e838705c259fa223c447000604d46a38029032a1b6437186770da619f43a580b305ba5184a5d4447888e000a080c1011c9511d607680e71be510fe0b781611c990a9601d80371bdd087602381e5000619e40da82a5043a0be442a885b10524ffc2759247087e4abc01d8e912ace3a3221fc28324fa54a2152c1b525b6) (ReplayFast.packedGroup 6 0x17949e58a7c8a770e8c1a7836a8a4f13c429086b112ca01d403d85450ada14ec30883390a4d15b63ca84748a7701dc02180790a7618444e48a55048214a41db8285227114ee30889fc844318fc11091fa845713c437b8521048a19cc3e28019003e17a426186030a7608ac2688a490d621c74a47860b150a24c454487270e061b3c3e582a70dd21a9433c8a828a7701dc03d84f10a42180c29d85e50d4a4f2c541453b808201142c0452783222a8a290cba1147a14843088aa48a431e4c23a44f1848a1f8c03b80750082010c022807900f6589451a8a81152213c4547854d0a6a28341df8a21273a27dc1db83a3227240a41b4880307d6465a278c045008658945408a350c22200454944d58c4a523a255c62509471c74a38447d8d522a2a23bca7f0d6229ea23ac0770082011403d858128ea161a233c043008a1e5c219c7010d1d091612284331305118e2ac8041008a1e4c2c3444780ee0104022807b0b0247cc2f2443f8ab2161a21ec2cb226110be03b8041008a01ec3b1842e886b267c30289a28867107c03b8041008a01ec21a96f308661f4cb3444358bca16021d6c7690759087e1f4821e88671ff44be442f8ede1edc2f28584885b073c0e3905e88233e7c0e58f70875f43541b490f8875b1df42c343ab8ec61dbc2c34335a1564f7c82c42dd852209be254941683230fd40c8424584de0b74122431582da40aa16ec95b05ba2a1c3fe860f15490b865118d89141d0b764ad85cd04de256c30787fd1426362451342db9442080451342a5941a0804509426f84de260a14dc6f50dfa270a137d39d0ffa01dc03d85e700f20edc020804512b615bc1378285942627f41d18aa484df183caef426b8c8a0352123c41f2b35091650b8a6915523624515422b845629dc3128a44845b28cc30d8a308457186c3188a48843f0cdcb5042018f2235f20c8c2af0e1654ca0c7c053009e1b9c36e8324831b063431a863d148d06364cc86311341062e07b9704830312c42f6417da49a4eec13c414da7e61e541bf414783660584a874145a5b2086a093c5770afa1dfa059d7ab16e1022ebc98bbe80bf019459e8b3f0d62017c59c406580c220045a0406180ae2cda02fcb370f221e5c5a0860f166101765a080578c222cb200bcb390d622cf2009c06101ba000c07380e1054a0174a918de5030237c40938dfd08a21a4c0098de9002e37ac08781b300ae1214290950680af049c6fe85950b26380c700850d254d005e00181271bfa114403296111bce380c0df85952b662432009c0e700ba0a94a9180e11bca06046f881271bfa1a4c00b804f1d5a004a00bc0030cee19e402180571515004e02e80e7054a03846f281811be2548c0938dfd0d26013c001876d0ef21b8c3bd86770cf237ac009804102e6005c6fb83d716760eec6fc83150402555cb1085bd1c064b4c0dc829f183e015e3408dee802f004c020828500ba039c15280e11bca06046f89523024e37f4349800305b637bc340842d1bd61db436c86e30ef619dc33c8df907b206dc59d8c1f040603343fd84351951004e073805d1bd60a940708de5030237c4a9181271bfa1a4c06e80030eda1b64371877b0cee19e400982db1bde1a0400b818d1bf20f640db8b3b183e080c3fd882719fd005e02e80e7054a03846f281811be237bc11680032a461a046f3810d024e37f4349845100ae018401e86770cf200a4045805f1bf206dc00b8809183e22ac42882032ac612140c7862b1c05017e0018def0d02379c3bd86770eca0c541009621264a380c6fa838b03720d9c5e740139bd606046f886e30ef61d946fb83d7002600a402f8df9062a0804b1093251c0611f41c38e2d03722ab202fc679077606dc59d8ab10d26033c0a68dfc802706046f8804f0cf206346fc83bb036e253c59d8ab124de1a4c0a880131bf9017615280ef000619dc33e82dd01663a4434080ef0cfa0a9433b82dd01663a4411581811d4208b4027803f012649bc08486af1d8201740a28ec9028e2174431883900be392c142886b1c69017e02e805f01ba0e5ca294147845a017c12282c3297505161528433016603bc152822b03023a843578ec10cfa19dc16e8e9100ba017c3bd86790eca3ae41c3836319b2551c42f8895075654dc1338ec9062a31b2059c2a52fea03840598147028a386400182a50cfa19dc16e8e0b0d02383434984491c3e19dc33c8e110f7e37520a3c4bb29be000c07080b3028a386422882a50cfa19dc16e8e0b0d0200fc03080dd0db21b842758523028e01440be84bb2ade05e42b4808908ca0a6c4588e0d1176558a0bec03f016619f4152867705ba03847058145028e0ebc2758e1900061a04371877b0cf205f4bec843d1c1a384c1eb95630d2622f459d885f2a8e0f74b0c417d81c202cc70f8003054a19f433b82dd1c161a0470887bf1755051e27580e11c32000c340876d0ef219dc70281470976387c2e185931705051e0708e0500060a9434086770cf2051c70f95010b2636b434997f51c19051e0708e0500061a04152805f01ba19dc33c97f51c1a558c34988c1151a21bc0d594251c21051600182a501c202cc33e867705ba382c34080dd002612cc0a685051c460154001845f0ef219dc3b291f3028a0ebcbe38e071c3e15fc2f5856d1b190516711803f042a1db43bc86771c0a17040df81ab1c22))) (q (q (ReplayFast.packedGroup 6 0x57cc21b908288cf1ec4447443f854a10fa230c309054a2a8c2108651087f513c55286a915390db64fa82a513fa18444f543098ffe090216dca5d150d0b4615683088403080423e42a58ffa090600f898284031ac43528a98803f25dc23b836d040210fc230819100ee01d401f804300f20a941db801f0696119c1f58241151e270c4fb832b074645c489482cd1e6d090621f82d10d6201e403b83b7007e010c4fc89c504820e8c89982cb1e510b4603a843f032201e41a58077076e1ac44fc89c507460b4200fc2a5077e0db400f870b07ea54cc15982db09b10a9600f82a5087e283a26cc43f12e111de21f801f0a4e25dc2338a0f054b1ac41524467887e007c1df8a2305b71ac416d444780860114346443f90020db600f897c85a3010c2788681225109161ef821e803f254c00f861312b5087e202857080d70fa4176401f92a6007c0358797088e25a2035c43f0c16257a00fc01f00d6087a116c7ab0ad501ae3088a84803f087c37d8477032208b400f852100d619fc233856d14ce27544df83e30f421c7c9a1840b140d01ae230822d1272007c23b806b0ada47e448e91e725122832035c07700ea01e403d975f05521c7c10f87c500ee01d403c807b24a61f9c49288f300d613643c7893e80d7494c48e91e725122494439821f05521bec168824113cd007e1168191003e149c0358245136501ae116821f003e149c37d871f00d6270c51082a907c215ba035c01f0a4e0db43c592f3129d007e035801b0032007cbae422d858608b4022936506d908b601f8043045a0f6c485422d88ee1484230871f045a087c37d93430f421eb450845218f161e342b64461832224ea116c191045a101449d422d832200fc021822d120a2742116c40b08c2280210fc477032200fc021821f045a28ec4e989eb137a163c20285208b1f28bc2338a350dea06444e9803f00865774290c9051431118601f8043120908b610f8043008a08b4290884906db0644293836d07b60fc4230829b13664be42b8c2ad2f450db601f804312160db44dc422d843e0db4507421f88ee087c1168a3a8adf10143a6422d945e119c0c88527045a09164ee89d1139a1e2c122422d88ce28d440b8a18843f11dc10f8191008601142b78a3d13d647e41a783a307c6248c48e888723ce0dac944824113aa58944ee421f88ee15bc4f58a0723f224748f383e30dfa064451e89d314661e8438f92f32e461354ac88a19132e28b410f822c8adf1e0c3c689fa8adb27bc23389f68ad718843f245278082010c3ca83e72401148638289bc88ef184c4a94463949e29c49e58a9886db1e54020803f00860db41df8461240226ec4858a2288c30fc41f389ba86db00fc0218bb9138e0fc44854339a406479c31484070d8d0b86804903f0cde4102122c7ad0d7d08ae02485e0843f1564a444191848a08ac0c889770f06087c1708339140e0efc50e939d13de47e41f1824107460d3cb1a4339867214840c84339848a25dc1df8339273a253a19cc19112ee09143d082e10ce61f1410f83390c2627aa19cd1f907c60e8c1a796de85c3087c122819112ee1e0c3d0822b0f8a01dc02280790672248c45c8461076e0b845308a0d13ee0e8c1f1836d0f810b86170897708c60912170c461067224748f3892311724b741708245032225dc3c1822b00860114346868b0ec61d9c3b486d10e0211dc29389e713d227e44f594d1081a181c4c6966113e5149e19c8923117209140c889770f061e8429387c107461482293c191043e0f8c03c807708c20edc19c8923048a25dc3c187a10f8a01141b685218c26280a1b6c88707460d3c2b5836d0ae23ac223bc7a1140e298c4f78a650d360e8c1a7972704ca1f0430a839d0b9204fc2c885c114b111864bb822b008601143ca939d0d1a29845068d8914410ce60c8821f0dfa25dc3c1822b08ed0b860c8821f0dfa09144bb87830f4208ac3e28339125e24b440691f90fb20f8417084608673064410f86fd12ee1e0c115833908ef1f641f08477273a4bc223bc19112ee1e0c10f86fd0fb201dc03a807900f65d7a230c9f7273a288219cc245032225dc94183fb00ea01e403b807b0d22484410f87a104561f1449186a905c22a3c5308a0d0e4e0cfc6c4831d05722882170c67500860114354868b0d1a1c043ca8a0f14ca27e41f18c18843f0b8410f893885c325dc01f804305c226ec1578339066e288c17887090d622882170c24512ee00fc02183bf13720abc19c8337141e0bc438486b11419064623b82e108c206444de42e185c211de2308a4085c31184170820114690b861158a3d08ee28bc4f586b110024e7417044778456256c23b824106c228f4115807700f20edc03b8041008601ec2f3879b202645041b2913a88ef28f412283eb129e118e1df894688c325f42938977032211dc23080770082010c022807908c626e46c489bb273a0fac1db89b50746409c89b83692329118e4a384771b12118c9ce88010d62288a231c47708c2080403b8079076e148440084628a43010c02283a30a41149e4be820112d11486120913689e300fc0218045226e3d04164917488ef08ac533820114c21ac44008a6488c727dc35889f8887f0104022843e888f1ac44bb422b92a61484278867f0456111c231880108ed111e27885210d4a08ac29380770082011403d8581088e) (ReplayFast.packedGroup 6 0x15ae4d2805500a6013c226843b238e0c6c20789da8a8f151c0c6805500a6013c2b5856f0ae2149c226843b238e0c6c2b64571809e01443368fdf0376428a2b7c9a10c0a26c22b5ca470c0a295a2a3c18d1002151c4cc8a470ad6524c1ed83eb0782286a2b5ca5314a21ac4526454790020154029804f0a8e149c22684450876524c18d91c7179a15ac2b6c40d081e273a2b5c9ab0d62269a2a3c04f00a219b47ef90a3037624da293c055009e44947cf84ef22411486334912489ef006415e960889e30b5c17384a78a2e144c374438b8f2a0e2a249c5a727051206240879b1742172c6084481980630042e78c0488fb2f9c5f1861117dd11d60bb815302b216e4a344467a442145cb02408f8596023a232c24317462e34a9c95da88c34a642f2412782fe049c0a64111806e04420a5c16901ce052c9214447977e2d543058b94886b20bc45f80c300221202217c451094211921cdc4a7007a03bc0b6881486db00dc06f880a8613589c05a82e3012d0bf63e8835529450bee00c87330f72124c3508ca1116609dc942930d02a2171a00ac4bb00290bd601c80371ded0b6e0bf857702990a96389889d0a564d1a14dd2dd0f4e0e8cb4e839884f7026c48d4201978606463088ba480f70cdc9dd831b2492141a03cc02d006206b203bc79507da0e1a03ac03b27b501ae29a852b1a31011615c831c80871c2c17682f30466097a020c437277d00fe7ca90e1060243aa00fc3932a75007601e84df094e4cb200dc6d10dbe0bd200cc01f00d6006c1ed80190c2600745014019808a010400c87952dea1df42c3895a8037007c00d806b24a62474901801900d61e540c8847505b6183c5038bff13a9007e13d894e803b36244bb401b84f6253c00c801f032201dc03a8041007e0074021804500f201ec152820126ca2a541f8801b04f228341c2890b064e0ff41d08a8f11ca1c542338a8a84030a9403580190086011414d82011092270c1f08a0d17fe4b0c4938a91178a01aa100c20112710a165ff92bd0fd9080614d806b07c20a940c8801d00f209e410082fb17fe4b0c49387d90f060a1454842fb941a1c04507420180321e5400f807700ea01e403d8735088e2a5454888e504010a9600c87950322010c022868d13b90a6e035801900860114375884905350a16021804500322124380806b0f062ee213dc527003109067b39015060e407200dc01907e25a8200cc019061228ec00c8a3d048201d403d801b0612152c00c819100ee010c02280790d62274c5198a350a5e589434585e7145e1c243cd834b137a0cac8c64241803628b400cc01b054a006452a86111491006600c8191054a278c30889d880330064184897080330064035c2a512f9006629586f100ea01ec184801b0a8e0db40208043008a1f0c3c680190fb201ac272914b06d240ea035c041007e010c77f83691e5d006629586f10e42130403a807b0612006c2a382410032064406b801d00f2249448e889d11861cec03584f71c3611ecb8b933305f609ec7d6406b8a561bc40c8801d00f20bf4180971704f23a7a00dc241032201ac00d89e080d710bc00d839b050a0c9c1b682a506562a94377806b144a5c1c4d6406b80d6271a217c4610ca2006c1cd872f06da1bbc217819113c228442318a24885f010c022928d0ec61ed454d868d0d462a4200dc39b050a1cbc23e843500361944946842709ce0a942178608886b0c9c152819113c60cac03589c8803711f41b68285064e064403b801b086a262c20d806b2b3626cc0aa89d707c647e4491888706da1e240c88077007e01e41db89cd069e0e8c0a1836b05923c1a21ac39b0032064403a80d308fa0a14193832b083601ac4c4836d032201dc00e807904f20edc4dc83a3081210d2035c03f008601aa26cc6ef2e0d11f6152897d073611f41b68285032201dc03a807900f60edca7786ef09b20e8c03c8191003a09e400c807501a60c9c01f80430656118c4ca89bb08120bb4218843489b306444e68a012e0e264223ec39b0612010c02284212daa5b2c3b1868d040111de377846387fa57721cdc39b06122ee41b6807700f201ec23184212eaa283c1db8a71150a17941d185cf233d118e1cd830917720a94551819113be0a14275836d00ee01d400c801d00f2034c4d48279141e0edc1a783a30f4e10d420d8a2307be4f0c96388a1111a118a21acfc10602456a1cdc3090322277c1cd89a90812283a1cdc30907f6566c53882850322277c17f8bb906da01dc00e807900f65b5413c8a0f076e10bc54285e50746367c8af428589d60db41848191050a10d41fd847713be108420d89a9141e288c66083df27860b44450846325ba050c3d9839b07462ee223bc2850dde10d41b6819100ee01d403c807b08ee53bc37783fb2bba064400e8079083609e435488e5167511de1fd819113c2577420d8a24886b10d4acd8285085e4b2c16d807700f6179423e4435adaa5bc4acd828500ee01ec2f2843508ee11f4536447780ee01ec2f2801b02ae06441b6847d150e276450483a308ed11f602080450c1e18142c08a5a887f07040e99052850b0a9414282a508c20c2455182a5135e06444f18077003610fc3258a7302aa1fe450984778812050c838844920f910fe15289af0032064403a80d313c61c5403b801b087e0fec20d8a1302a6289c2338a9d0f6a)) (q (ReplayFast.packedGroup 6 0x323a294c5350a522d924b8cb9f169a14ac5af496988162ba24b2c52b18a525865cc8b3508022c724afc3691591257656d83dd160d1a06166868115b5256e0408087069501ae0358d150a5e344a4acd13f05923d224aac2c91e95254e3718fa305923bba4a0cc29081630fa49fc93f1281253e4a78d2d19fa0ff4653494f929e32042058cdc929f10142008c769297302c31486250c422fda4a3c033058117662ec861b0c522fe24a0cc4707fa30b249fc4050802309a49dc79506aa0fbcafc4939a27a464c1b3902c926f0d5c12e492b899a2262493c77f0afe117c00149218c8e21e248dcf0503763bb248cc35d032e0f4a488c4192bf5243e8198367228524365d28bbd0a6a2d62482d43108de4ba247bc3a30f4e1f0246ec6b11781236e40083eb29261ff446ccbc1175e1ac45de48d58ffa2d6243dd6831261165696a85950d291c5e04293708d8730e42c144718a0a194a1bcc7170e224eaa086c2c92a5d000616380e3051a0c14196800110f5016615786c28017039c087400985460a841764007821a5f0a002c00b0012001c0028059287908be1c3835704f1030623884730f2e160a007c3df045d00361438c5b105a0304006800f06f1234620293e091930a7c1c348c18572105c19048bf89661424b0648bd9ea60b348a448bb87e62c2a45bcae1161a520c59f40cb819608a41084231853208c245ac229044e0222458c46d026200d2455c03b006e22ac79589c1143e0f744f84137826a00bc12d4031806200cc22e879d026d22be04a81a4915700dc01d8f2d1e62164c78147af806e00f426086f10a5613a2345c40b0d151c6638482b307da5a4412c96808c570e549f6459781da043a23fc7af08fe1c6431584c50aaa165c27a401980324b4a454c0192fa5226e00c93bc9133006493d4897803256f244ac0192c89224e00c8d68911f0064b9a488d80325d3a441c0192761220600c96d290f30064a58487380325d62438c019240921be00c965090db0064a48486b80323592434c0192cf1218e00c927690c30064b2a485f803252ba42ec0192c0d214600c88b4909f0064b0541ab803206aa426c0192555212e00c94d8909300648ef484780324d52422c01926a5210e00c927290830064a4b483b8032502a417c019235d209e00c930e90370064986433d80320cf240bc0191255202e00c892090130064928434980320d22402c01923c11f9e00c92848f63006493a479d80324a3a3c7c01924dd1dd600c89188eaf00649134035803200d2044c01901111d363e887cf03511a2e133868a8def0a1c1498fa68dc70b2c1638eea8d8f0b2c1638f2e8d7f0bcc15a82b303491ade643840b080a3382268c0a309a116263bc858900051abe3e696fc8d4f00643bb835d06b60acc9d8468ba4b623dc9f54607864655622f8c7790ede1dd43b396708bdb21e497545eb803212ec962446181ee5e0a02cc03900b10876026821c828f060c230410181ce0402087c10f028d05360bf814c8bd30d549da426989c209a22f0c77d28f11216372848489ef028427b42fb8c9a0bea16dc77505b505d63e8935e824b05d409245d98fc61ada2ebc1752b7516e636e869a8b230ff4932458f821a54f203bc35500ed062e189818a8ae3191cbb444e7884e139a2b0c5612e8515be20f92c08adb1c44bbd456b81be5cb2057c41f015d151e3ca936e8a4f1e549ad43878f2a0e1a1c6c79507190e263ca838889c71e543ce44df868a0fa4b2544a1a0c647c2242c6d7265510d63ca9656815f0abc95f401d89be22bc41180af000a004400e421d81de08721dec1d502be042c2ca843529d509c61f18b10845f203444f835128e61b041de402580325b8495a402392ce008c4aa860d12b9008e0278055004a063428d82710cae13241cc8023004254e40d2822f12fd09c601291f312c209c44b343998c222552138c60312a908be1f591e4831b1b4436a851c804b261c49b802512a901c60e081d320b500964b389590c4a1c7401287c500aa014c013804f00e614a4260847300e24c0c7ef8fd91f5a386c7eb88c9113a196c271845109422404498858b045e48349e092b9090a21c413840718a520144038909909ca546c78640718a5206ec0e9951b00e2139488d843b238101c67a7843b1e4500964aa89670c2219dc4b3818d009e00943ca973f14ae26c4312807106aa290c29484c1273a279420780bf1fbe233c32d879f1ba101c6012973f145228541df8aa6804b25ec4b380251332295c4f6949307b61e243838629140a23ac1d1834f25da24ba012c7a112ce135449788b9004a26c44c787910f1201c42e4839880e3263c3c4896709aa24bc45c87a1031a01c41ccc7c10746264a038c06f0046173c3cd899d1336157ca89402592ce135449788b925ba18943d0818d00de01540288071004a27fc3c485270abe151c2e187b9142a0edc54f840d07460d3c3e083990d2619a48d345478f1217243e083a31429149e0378055009e01cc32d8a750bca173c8ec4025804a009c039847125d10096012807124c650dc12d44ef82de05b43e0418d8cb2261c0c68547134a29e452584c50ad6149c2b691e9125e24b445c92790ade015402881bb213e13bc851456f94f2269402a8053009e01447d88f85036617c43a887570aaa29bc2df85c917424e1c505456d809e01440e081bd1f09) (q (ReplayFast.packedGroup 6 0x30ebf580c293df05840b78fee93db06ec0e08fea93d7059caea97b093d312a411549e7895e54c24f2c1bd1ed1278e17f83051ec92786330903e83ef07dc94949df889e107c40149dd82d2517409649db8c42185c5cc48ff91fe208a4ecc4b50b56275e0bc85e4939f1f2c30449cb8c3618946748d70938b257c49f49bf8c3a35d24d3c7cd0f9e195a4c2c79506ee1dfa4a8c04b008e3e4249ec295052e0a2c8a8490d86ca0da489a439b808e3c2c8489093011a0a5cacf88210735241608997248117022c5a048ff852e5af2434c897268120f69cf8034905b45e439c91aa8bc30d742f04787977214d42978d408f0b2e541f5880119922e4a216d049215606ec7c54411882207340db81c91ee1104619a81b503663df2006c3010019102e1de842d036606e47c243bd877a10b420843bd9f0e410c0ea90b086e7426c83f8fed21323c34825816909ca20f219ec57309ca2d1a17dc4f3077904e64169598819b0efc5de40978ffa2ef2032c0651002025c0668b25077e2ee2066c80106e627141b9949300ca025c1df80cd12620fdc57082ab10021f243b8923517562d543398711234a5fdc5b395771765033604b806500ba5344a558b268157186c5bf4097812e1c1c385877110021b44bc387fd175e5fdc5db409786e657f2032c35500ca2d0404b88011679025e1aa8b3f00ca2d041f986b129262ce2032c355012e2cda02ec35706b20d543be89bf01562544589805d15d2102c5a187fd1682019447f8b3480cb181459b405d86aa02ac59f805d0f061e143c38b4116722cc41f9870723c901760558355166e02ac1aa805d16662c4c59f87a700ca2cf43b885cf027203345a087fd16865d9c49788d311721aa43e08b3b07264e249a041398c2a18849b48b42819b02ac04bc35500ad01761aa80ab00ba0d540558b3f166e0d540558065167a26fc2148b430e2225441ab83590efa1dec3b8877702725c9c498889d0d621aa459c8b3b0e0e1cb49a082fb10d211ec59780cd0576025c831852f014a12fc27a413988522d0c4a886250c362cbc59a888f27f50196055835500c902ae4df877101560cf4bc787fd027232c45d141398ee226fc055833d2f1e04e434dd407171904e63028138867b02ac4df87fd067a0d5c1ac877d10ca0ff449e869b11ff1924437486593862c7a34dd4a115dd16163008b1c8ad718145c4447f962e2c7c5928b1b163a2c8c297847e88a72bb4577860315d50cf659483fd15ed02ae4df83fb069a273c1fe840115f202ac1ed837506e60fc41f98ae517860aac37e833d178236243c18b7d0fb20f0c491818725ba234c45c856b019a261c1ab8359006a2f043d389bf07f61df43b887690d36114c2c285c90f820e4cbda934108f65104434820d171618542cd445388a6275a34dc46d0d1915ae5e087690ad65ed4ae597b28ad7083c30a8209027e1e9c3b8834d0e5a1a6c9a0826508f6269c1ce8b8b0f7e166a19ec4450155064625b854c815702ac4e78401174a26fc1aa877d0ed22684100860323de258436a95d28157273c20083fd15f20fec0558ae52b5e1c14385880281570d544d089cf08022f046c48b7d137e0ff457c87c903620b0c15581911786200448689db2cfe24142b5844910020b0c57c898706ae0cf4055456b86aa26845d289bf0a8658b44e540ab8dfe0b0c4c0898515f226fc0d880ab10ca15aa19ec33b093e0cf40998385292609722b5c56b21fe3e6c79183a5074e5daa2b5cccd1f863d0c2b582cd105244e442a83772f6240a2432c327177a062c0688b6b0e262194260890711fe3adc1c88e9e81570b0c0558f431e460e440708f3503163bc2482c2c3100224345de8bc11b122df44c089850efa1dec3b887770d721ac4bd989d9175e1cb434d8371120a062c88489dd01c23f2a4eed109199a465a4edc801177a2f041fd877d0ef61dc43bb844f06e2276635896b683230d544d089cf080206424ebd3412f69275603d82ed01e650ca4e9c48f281d273e4e78b2906aa2c7c30889a093a32c7c4e18b28939f20041f989c49397180c4b049c5964e2c943589493164126fe4df89c51396101c4e6c3ff1655272e5638401155d27164df89cb138a27343fe8ac4939b0ffc3fe8b2893972aec1ff8b1e9393272420183ff15cd272655583fd155d27164df89c5138f184455949c587fe270e3088b149383181458e49bf86aa2ac4589840d168626f63fe805d80ba2cda4ddc2af0cee1c2437449b98dfa5e924dbc2ab07c252324dac11327cd00660278018877b037c1de49b3896e50c24d8c23304b526be3b4877d0afd26b614b803902d2443a0b5c16b02de05c47ff49ab8dc21b6428e49a98136028419049a7841e16dc104442d836a10b24d2c0832e9526467c490a7037641124a0c73313210d7e015835e927f24fc4a049a3847209f24d0cb1516b21004596499f87fa2caa4ced11b09ca3c8a4cdcf9b21ce0c048794999a17e3fe41b390b2932f021c2a64995a28a3d3c16491829327021409a86c28c5b2e043168b8c8f531eb43d487ab19d9259629a8964928325046274989824226221afc02906bd26460689320931f08d4130498d8242262e3bf8989a69206b24c1c1ff0cad25f6155975292b31b1c4ac495fa30210f621e82c7059a3cfa21ec43d1e6522f681c91b5229222f44af48cf817e233a4bbcca50a56) (ReplayFast.packedGroup 6 0x446c791905b01d2004229cd23b01d627e407485391e45037606e80ea951f00b4b4b4a7d9446288453e89650d461ac46834a8daeaa03444fb4a8b8cc23f7a50cc3cd0efd1ad691d8a430d6a43aa4f4ca190e7229b233eca29003b27a400e82970cf92a2628d84b514e5285e7e7908a8e6f2a2450b46bd8e6e1af2298c857106a216401c944b221e426a06ec735247627e429880dc95132a240768739239640d4a28909295131ce488940eba476299487980eb1e2d296652c8a1c950f0614542c2a1076d29fe53f8c210d52307a541c4b524ad1ace35986b90d563752540c7650b1129f653e89650a5e36143548d8092cb25948ce9093072a459a53eccf30c0a340a4b2c96520fe0e44835496587260e5c8ae447d87260e5c870442d88fa29f44b2842d179129f65fa8a7d182510b61fe8bd2866b10b419a4a7f8d62308a53ec60b183528ae50a8a3b144a28ac0dd81c3214528ee51d8f9a94f73fdca17904a94f329b41de49658c06184460b47378e6e01ac4bb832b12ca3144b838c3094ef05840b6907e8cf719ec97746bd92ee291c35e49f792b626942f240f3aaea512c825409381e6024c4fb941894db29b40d981b9214513fe39c9052825b089442b8835289613fc0964a75a97a153c1c74a6394c62992080c0490201298e91d8a63075d01c67c08071212529ce397851f14e3146c263849894df03bc2568d6c94db433c0df904a85eb012417a4a13942641d2512c0ed14491046a27873126410cd619a84111f0e074c8214a6594ca401251ec9f9147929ae1c89050947b28f47fe494392862892145c9f9051513fe1b284ff2ad928ce82281b920f120fe0d981bd037e432a419d44b106620d441f8857043603bc0708a3294c3566c3db944f14c128a60b38a2894d30584b89821a94c3491c2e34a5994b228b40e1907893f31ce488f905b13f24012506c7cd08361fcc6ce40078726001a4a1c0f114190ec604681bb24865fb442b832b1285004691d87350022058c1d890ff2ab2150c07c84eb1f2a390c84181d30ff243ea008c569009200f440c882309ca560c008932c949f023401b881906da208c19580ac949b12b452746b59e2e43c4829922b0d6a43ca00ec525095a29341158f050456007483940dd81ba03a40c88f228cfb14945308a5e81d714940758a3c84c3263c130867d0efd299e14194cd1279299639c8ffc94c7149439c8a3c94c303bc836810b0cda5144aa2882d037a1fe48b94a5f8e7240621d8c73921d50a3e14783b0949348ec80290db07630d9c1d84111a0fe468c89c8f43217a01240b084a90522039c272811085bb41fc81491a322720b747a1445988b21252518c16d20ca4044797914b0092042c07384a9052e50b2137c36704dd28be5208f6b142a28ba1b6c36d105250721d7d22b0456416a17ac04d009641a2080c04b008e3dd2072c3af06ca0d9c86b407580ea0bd47b18fe51dee28c47ff407581ca03bc7b1405b895a040402d829700ea0a448304075a89620e452480751f41292641a8857037656da080c039045604041b38f791e0e571c0238d90820308ac01c8f031ee613840238101102923fe2928a4111fe512c41c882514923c64ae38f9491ff149452088ff1ee129767e081bd1ef1296e3b78d4a838f071c85b81d32089071e0e681c720e129667bb8a2d037a1fe47db4a578072547a4f3c29713cd0c560b5831494ab41340de90c885173ff486f828b147914e629c8a2294a740d40de8fec94431cd45108a2394462e82144c2892a99057e0b4816702be41521cdc1bb03820e6c83e491b92363c5a50cca190ff226424f4d021231245dc4f490748c5718ac81046b582c60072356c6bb0d6a1ab46ea426f82da04b441c882514a202b40468fd71f020a5c1374a519eaa27a47864a4da0423bec80c8a4d203d293e254918893d30a5c4f44a4d82da0a5c254801c949748bc999442d882210b40e081bd1edd08767fb821d1fe918ae8bb90750c564552524c4ad052e08aa522c45b266514c629c85370a6234ea521ca4301ce03bc79d4a439e2e03ac8794a1b8fce481a06fca1b1f26037c78b4a41948229145214a478a6a14bc5f94a35946a3e6a522c0eb01ca3ba2521cf2301be3e6a520c0e701de03847784a13a85e45dc1c991828817102c5094a3da1e6414c256822a9477416c0ea912491ff011c01c8f0120aa571c0b488fe946b01c48894a339f863e0400f8fd09463571c256804902c60a5c6c84a2f9dfe0234bf64a2d837606fc7de4a2b9f0251447ef4a2982da05847f34a278cda19848c7499188162642512d40127fa3ee2511c6a91b8d28863c386b11989287e0b395d5043507960b381e493db19acb6c49e593da27947af4a1d9f26414c0ea90f69437039c0708eec943310444c84a179e72461c80e90ef20e2460c0759450942b40147f681bb1ed50ec60b4945b0761284e7b08ff303763f8a508d0051fee06dc81a4a0f85764c5418f49778e6a32244bb8c8a941b038c7cd44b180aa12c40444a0b8052055a504c9a324260e32503c6af0db21fea502ceff1fda40ec81a80370092058425481bd2561280e7869065021a412a500c039052a03b40b3936693ff011c7bf49fd81c603a477449fbad5e21524fcc4a50455116e99c849508b6161a4fbd6c501ad27d640185e5086e566a4f9c1c303763fc24f8c1bb1e21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aa46ac40118f9a01ac3f88323002215f40bf85e5010e0fc409a8029022e02d4221880a802301ac19187f50f9a2a0400882eb2851007639a801c85cf4cd422c415f9452057a008c3f500210b76b6b864925650b5e3e6812120c65c9432481a4851f05e4a35426f8e6a25c4294852f168900765d394e8802301ac1f4826f266a004432a95e705cd0046035826f266a1fd42228441088629f416e83f1058600443cb8a4480235b5c99a85e502ba1cd419197b701d21fe42b4933311ca550caa4838f005a035c17c801114de1ce414a832d10fe21f4410801d00922064002922a803b280c82d40118ad20074008426f80d61fe43fa8735088a11042218a7d05ba0c8cbdb83e907b60dec16b86551462579ca9c80af066a09bc36a828f0f2e094493f849b0e7225942168bdc89372aac5588abf05a22aba16bc06b0fea1114220844314fa0b7454087cd2dae192451187970a9e1c24344846d05ae5a9c374437b896a126a16ec3e905ba4cd41bd86492d360b9a1bdc07905cf125499942dd864656d454087352f6e1f3417381a92d3617d424e826f05ae4db2137c56905862fb4510837b0d6a114416e826f14fd1146074845121e50b9e54087cd0c9201e454c82d705ce2f1626886e895332fb45114a7d80d6110c1f8817913b255c457685e526662f1425c95390a9e288a035c3f500d529d60bf931693c30ef453f469782f21794a6386c2885b1aa45ed42e5a89e1cc4b9740a18cda2782035c32307e21114218944f00d60bac1729433014215f4a648689041a506450240a18142519ca27842d0af21a24502442da89e153c50240a1864605e42f284b90756024c107950b02a901ae218944f088a0fc4191806b0af605fc09a92252992153c014820d14f901ae39a8431289e110c22083f106460284ac4806b0ede15d43fd854f0d2d01ae39a83f1088a1104221843107d20284ac48a751502513c19185690f9a1b0c2c385e50a96020c0bc8737041a2f5c16b82e71532094421687ef0dd209f4984856f17a60cd4035897707fa2f1a216c20d0e6e4da406c833508592f5ea2b8a99841a513c239802d14fb03545024a758e6a513c19187630f2e15e43fd86978da21b7caac82f114ea2bb453e40a187d210c4221844507e20c8c34b80a10d862a642f28771023e01bc0bc93692dd22252050c3230ede1564ab993690ff606a405086d12dd22bb41784a998e6a0fc42228441088610c41f486971502513c19185690f9a1b0c2c3877f0bca152c3f7808302f22fdc384868920c6484c2b796e901ae2a645e9ca2b12ca2f5c5ef861117a52fde5fb86d5178a51fca53972497ef17dc03c84728d2f0c8c3b1876726d21fec36886df0dba0bc42fb8aed2dd206a222cc7cd11ca4ccc22c869697eb54745aa4a9dab1e084222ac4d108aa2a725f9c79727e12fbe3cb93f100692fb63cb945697cf44ac8b88367203527761318a21127a259454d89dc97c71e5c54a85870ab219525e8c0d901aa15bc015827c979f31cc29a8c76978f291c5eb4397a05e50bc84542e9a0f6464c1cb915885b30ba416c4bc58daa5ae217dd02f236e422c8de8fcb1e92129417d4a9d8ab6161a33dc5750cf611ca4eeca9d13b92d1e5e88bed07ba2f1a4eed02122fa45dc1b289dc8f0f1e1c5d044f3a312462c7dc918f09e63cea511ca23153e2f145a344f389e6390a5e6c0350f3a11725e4c4a9094a473a52fc16714bd2f165118a9f0d621aa43028dc0968f18143088d4c94bf05b452f4b0182ce05b48144aed82f2179404384b92c3a2aa6ad5879704bd00e65268a65133643fc88f8f9b1552250c873803902d21294349806881cb03947fd8fff06c64002553d7af248a55d254dcaa7153640bc1b3913e955b05e4ac74a27944e4012554d1251f3613cc88f4aa795360d941b19010954b07140e18fd0954740848bb836722592a7e6ed96871bad2a7654e832b15b61ac461e4a9d98da1ac46374a27a1fe0d9c86d4a01a30643cc0db90b883cb07944ee91a7140243fa0f2d02121e6289c0f24a9ba27240a41b49196949b013402580471f5514c651480e914de147432a81b12562086c52684ad0a6228ba54cc735153214bc29a87870d5234fa54ccba10d5235e42958d52952b1e5c1d587fb0da21a1a549c7070d0d29be01c803d006e3bf24ffca2905ea24f43368ba114de1aa44b643af851603a61d780e8843b06f40dd8fd0821b01344ff40f394ee1ad442b885b104220d40798a93043a3bfc0869010800f401488990ff21b6416c8568293000d2a4e149828d2019057e0af8fe502c63ffa228ca512232447c88d8f2321fe416c22884e50526058c996400b8726002a52bca57036e06cc8384a57a16e06f48224a1f948e2fd2419c833143e41fc1b39064945f3dac5178305206929460268049213528c632a954b2a712816b6b828f866a29fa002c2950e720b745028a3114a20a3c1b382c9000a1ae452b401d93f20ebc00e4a91a66a2912545ca8b0382070c8e54a4988be000cabd933c85070a0c13f893c948743f487c90d50d023c624fcca7702c205b439c906c91ff512c7f49064875f03b452140e9948603c40748f2281d703ac91d8a650e723c8c87f905b01d2292435c822a84df290450a826f146101d6520807511fe43fc14b83ae80eb01d480246b5807200ec01b8ef8802315a491586b50e72) (ReplayFast.packedGroup 6 0x2a0416e87cd24aa4cfc0958be2864b0c8cada957104de2a043e687350b92192419280792b2a156c1d685791536245c35080588af32bfc581860b161d156e3e68579131204aa192d34b2972246415c819b0ed21df41d683251326292402982ea88ab11540bc85e509722764999801d15da589222ac07508a21ff43fc832308b6115451883350a632b144e38aba88ab1fe439a86070022192422a96d688b706142f284b9266a0074543962488ab1cd42e4844f0316239402c44518fea1fe416e83230e6a181c2e4844d2842051c22585d703e24cd432483c7a64209fc02c42e784f225945574075888200443fe83f90ff20c8c03a95b51462080c17383ad27aa0f6415f80d685cf1fc43248a810ff20b7439a86070f9a172499c812b266602964d1805880eb2a042218441088a00443fe83f90fea1fc43fc87350c0e1f3405283cb079204ac03a865517c617d499e407587f20f2c39a81b10c92066c03a87970e1a0b9c00e407594de0fe41e583212ae2057c07485690b0e11542ad959500ea09bc2288833145e408203ad44d14ce01d40808530814b111400887fd07f21fd43fc87350f9a02941d683d90dae1b9c51195390f2e1954b6b89d908b502963fc979f15021fd43f887cd097204ac2f283c706ba01bc0bc8a492dae0bac32a84cf0149288e2c483ad0b0e156c2ac865514465e7c1ec973d057e1e72511c3cb178924de49b8388907b52e448c883c926f24dc1c24a1f848605245c64a0d90a20e22502d21313460e1a1b4cbe706d20d9489449e9948e287c2958bfa801b0e5400649e188621fea086c17f287d0126024810c93bf2994531857321e21ce488d47a589721e9249ac7310fee1cbcb7440118022177a482d64f151d1a3e4f483bc8adf28cc0df81b321750a4614b8295052244a2233d33514950e5e084930685bb021ca1d412990ba29d2091c12706ea29d2008c73500221cbc091846728ce0c8c30389350169048e233801105ba1cbc3e681230afa15dc0bf958b2ee60c8c0f985e5096a369c28d86d50dc204a422c96a3066e10e435a8d550ee208349ae8904825300443978467024605fc2f28da70dc21b540f984b50a364cd404383232b1615f416e87cd07e2489453a81350fe600bc106827d0ade3552091c32308ce004416e85690e6a181c0918cd302521d8c3b8876f0fe61ed41d5935d0d865dcc8ff85e514e65de40c281790daa132c22c83892b5e034c90781b10d1e111c4ef839693572c145d183df166d0e5e4d5866d12ca0e5a347c68f103a277e3548b3b176a0f7c58449d58d522e7240ecbbf167e0f7c58641298c0e0c8c3978d4b26d2108421c82ed08b251346d3847f0a3e034c016942282471cd430383231502119c00882dd0e5e15a43e683db103a1d8c3b8876f0fe61ed41d586c3088247fc2f28a732ef201bc0ae81790daa1b9cabd868904a2598c90987e701d20b9449e8109024635540cb81b10ffa0a2c10d8857106a04a40508ba113572d345d18b3715de0a1458f481d88ce00442188d4a8d1f400482b90f9103a438a23fc72f28de5de2233c46702fe11fa278c7351a8d119e233818508ff1a3c23f44678022194424987f900221cbc328864513562a043fe82dd0f9a13c422782e3066e0cd428a84670e12116a4d5d2712c8e4bec0d482b3277e4d341ae87690efa0eb44c987e724ba11ca278ca8100221f344d5851509e24ccc5f6801c93570044328864507d206a416e87fd0ff2223619a82e289a353cc4d542f7a482097a171cab91576181456242dd8e5e11340a3865128420c8c03980871b4e223436a86e728ce0bda057c5592c9e365a02cc735015d00463e6801100b21fe43f882e30e12134416e868f030a060c227468f8bca12e42a744d18f2e19dc2bd86b50d1d0b7602c87f505c61c2433b87cd066e585c22687970fe21fe416e865517c655fc99c87090cee1f34344933305a617d419a849c85bb11349d286490e121e5c33b87f50f9a153c344846d05a62bb426882dc88ff2a0c22dd33300390d7e0bf815685c7016400887f905c6007499a9421282a1792171c3370682007499a933311ca1254019827884170b5417186e8815f09bc4b2847e80b301642bd854f002201642be857702fe562c22d832303e617940398087266a082c0a3843b015e0d7cac4979d144502be0bf958b0bca021c99a80732f3a02bc109827f244a044cb26886f1445202e6628d77198a14ac6a8420b84160d7c5e88729884208321afc09b25c2035c210856f24262752105c20b244a044c1af84210836225235ac17f022e492c093445b80b205fcac5844d06461794039933508720cdc98080d9140a4894089843906bf08449ab889480b3004440587970e1227841af93350f6a1ca42f2845b26d2020c3508059289a0bba1afc9e10e6a004440594930e121e5c19197b7150215a43e6837b274a153c6078575097250842f2818502f2277c22787f70fe62834210841b1aaa1dfc1af80b50d6a03724f0c7350022202ca4987090f2e0c8cbdb844908720cdca278689274a0944576927f12e309bc410c96513a1202e19180111016007499a93330bca116c24a80830f2a00b4019825f016a0bb2105c20b13c227a453f480b803a10e4a2746b593d2127655f86a91585126e55f8abd0d4a2b0a22cc6d5270910b6368971085d71e745f7406b8d62)) (q (ReplayFast.packedGroup 6 0x16432285df064a591c16e81a907ce096c19195e3028e110c07493d10fe211040af83cb07921fe42b487fd0e5e1f3439a8a810256589438686e908ce144429c80050cf90c4e28a83130d410c9605093830ff2016432280a1028e1ff444682fb8a260526121814908c90b5e02c80eb0aee15f40bf80a10e5e044c91282d725f6591c93881a706aa1f9c04d921d2eea1472094c4d10a3a04a409342d781d606a20f2d2a30e5e079406987f3005a00ac04f82791b4e508c28c428f8e5e1f345448d5501a61b540168da72eea11fa0f2c7fb0eda1f3495181e52dd909ee56181f18d622af20f2c6d71aa9062e9f285890241037606e8109a226416c0e490ac81bb13fc39c80cba1de072485340a180b21cbc32880dd155a10842ef80cb05ba02840bf81130bca489444b80eb1b4e22cc373934d0359028606e801100b22ab432884210196177caf1872f0ff61dbc3b18735289e0b743fe86c328421794108815d030a0344546844f04fe153449e8651289e1cbc3fd83ab23fe1dbc3b186c304f603ac2b481b10fc603a40c583b9035a0fe40848361075e569c4ff80a112ca2c7a0c5c73701d20bd449e83af0436215440f841312ca19b44b18533169903ae2ac9772816f4f8c397851f099602da06ec0590ca21cbc06e84210e52177c3fd94bf0ec61a5a06ec0590ca21cbc2ef843b289e508425c80a59b4e1b5497a801c80eb593c938400d82c6003202cc5df00b2004419180b880b302940a380750f9a1cd430380590aee05fc098965901ba1ff42f28073031607943b8876d0fde1fcc075889504de14c453690ad2226074489240eb87a21b5c07541e5831601640bf85e5266a01cc19180a52cb201d409887350c0e051c3ca80110f9a4da417d978513ee036424d88950d1d062e02c817f0bca4cd403a87950f9a1fc417d801c81d752e41e9886f2d4903761c1805880df06cc863405980ea016499a87951489016603780a500ea1e542c383ad0ab2195402c8389003a10dc54a40598882029403780750f2a161c2ac93830e6a0b7430385c90862062c02c406f85ba0c8c39a8607014a051c03a80110aea12e491985e5270601bc0c287fd01ba24dc2a38385071209bc2988bf30d0a1dc41ac80eb26d2225406c8a7881d71e543fa865505ae2264a9c40dd80ea0b7425c85e5030a062c3fe80a527061cd41bd8607028e0d842b48443086203a449e80eb04de14c406e896503ca294a0c5d21313460e2a075c4310ffa12e42f28185246602949c1873505ba181c3e687f10256268c4b840a580ea03ac0bf857b0f2a0c8c16e8897266602941be828e814b03ac22884210ffa05fc2f2807306460b7444b933300ea04c42bd85770e6a181c00881f1089e27dc9ce80a52b162f94108820d031606b419283c6814b1cd400880eb08a210840f8844f02fe0c8c16e8897266601d409886070f2a1f342e487f10c9211541c3835f01491156be786b485f715ec33b86b52c4907c6075845108421ff40bf85e500e60c8c16e8897266615ec2bb87350c0e01d42e481f12b160bec22a838706ae268c449805888ab05fcac5832305ba225c9999213078f288441042fba6661724b12832505f507c622680eb084205fc19182dd112e4ccc39a86070b921fd42eb864903e20f1a228c0eb070705fc19182dd112e4ccc03a857b0f2a0e0c147c68d00390496358880a81d706c4092828f084203aa192c79508a21a32075c735289e01d4075860706c215a4137832500ba0e240c285e509722a5400e4451a5ea094c36a85ff08ba21c2147c735024a1084a2780750886110407583230c0e1e542e48a81051e1dc43b787ef07161b0c90985e502f25ba418e86e7123e0162147c4210f2a1f343fd828f1269049603a80eb05ba1cd430381b106c215a43e687f90fe21fd432481250ffa2a04137832500ba0e2409581850892179499a8a090ad20d840d8826f064a274400e92f50dae4d3418e845307fa2cb459b84158c062cd2192d035222627ac7a741258fe21fe403a87350c0e11043ca8a910c921f3400e8a8105ba1e5414787950b92049434682fba4260162092ca810b92029409540eba842112c22284b9075a0e2203ac0750aee15f40bf8135022a48742bd801105ba04dc228407585f610dc17d812501d601d419187350c0e00443fe8421083e10e420d938301b20c942989083142a28ec50b8365161e2bf41f08ac8864b27a435e8a5885f70b74ad68075289e0dec39a812501d60c8c30380110ffa113c4fb929f08aa10541378531064a4b8417d9083142a20741b286a916111156a27817915da179425c8451ac4a007220ac7350422062c4b8412581d601d416e83230e6a181c00881832842051c225843b089a225c25c81b1082a04940f48aed08225624137845309e62a6c1958ac8882b508499a84b9028e0b742b48a9507565b1413f89dc85cf0cac56540eb8646111403a82dd0e6a181c2b480110ffa10c4220844307f203ac9c1944f05ce4b841378a2b093903ae1dc83230ad211441e58aad036203a43f196e902be1cdc17c82e5082a207c42a821b01d50b9e951979f04de036419a82e688a3109c951820f041a035c0bc8a0a864b113c19a92b7031600ac4b2838115362bea03ac0750ffa1fd43f887f90e6a181c008845104de115422d844f13ee0c942ad8a9b15fe2c143088b0e8ab7) (ReplayFast.packedGroup 6 0x13420a2c4b92b99044609380112df206c4327864d040e182439a823907f2169c2d185a50b3a1f2c1fa83f304de04443bf80031bfe0cf471a411184de1cd411c858b01d2052cb67898f06e6277c0a28a69072604420a5d2e924c612e49c6933e828b052c88941278022014621880398412169c107401f81c6031c6a1832c802306c439a803903fa07ec0fa809b00a2155c2ed801f0f9a1edcb6a96c5289e1fecaf6809314c2557411c80d70da21b7c36c849700fe00cc03c827f25ea0f24293825f024e0bc4008401f80a2176c2ee8569007207d40fd81e303fa06c439a83f910061f7c1f583f507e64f8c912801f23e6232c05782390dce1b740a2401184de259400882e715cd05163448737297a09bc18e896509e624fc1958ae6803f17749128a810e6a200c3e58569013607d40fd81e303fa06b401781210f7216a40af93e30362007c06882c105060a04aad82f501d21cdc145845b0a720b94958401f82be1cd411c80e90e6e0ef42ba8145003d08e607c97b680a300e404d81fb03fa01443db96d52d8a335406b40518e6a0fe401c81f503c604340af81fb03fa013c0d88cd510061f7c1f583f507e64f8c02881990abe47cc465884b10de5ee4b7486e70dba1e94074831d14de08e4a5e82771ba21a242d486ad13be1acc1378a512561014604d81f503f607f439a8079035a00bc1ba8051279659ec00e437599aa556201cc445007101462ba847f105a13441c98b1f0b0a2c6201cc735007205fc912810d0f2a0dd42ab843102fe02c41e3864f140d00e60288199007210c42ed87350c86232c37086d52c9e5bfc2af95ed016259b41fc8dd1113202bc148d5850d11052e81a8f4f233a052c8a2403980a206740cc8cd5286610c4321964f2d2a29bc8f987350a86232c37081b12bda4b9c058966d04220fe46e88035029e08e42f3893d093e09bc01c405180a21f7450f405180a22a042ab84310162287c2da87cb07e62632028c43100a1098625a849680a315dc97380b100a2193428d40b18b4a16b4108405180a21f743044051a5ce15dc09681b10e6a0984028814f0232168405885e7035a12e404a826f139e0284299821b10b20a446a3877f00ba2622148d1c5206a26b48ce426199aa4b9c2bb81b10e6a0844327859d10060fac1fa83f300f2578cb4a8a6f0f9601240af812d13be4ba4137821b04c221641488bc9103100e6526812d007214cc95845778e6a15dc2ab8a81086256e4326959b04220fe440181190b5a16d43e583f3131516d63e893b281631f4405845778aee10c432684bb0422053c2f340b1879222a43bf40679e3a019c05845899e3a0b2486c45798af2189430d8c8c8af3328c30c8c928aeb15d42bc8b6b0c362d722bcc6190c4a2e622bbc7352f7115d65d28b5f0c622e32087caa7021e3fb22b7c6570cb61324a9c455bae3621aa29cc981128a0efc4a6453394be2c0218bc3172459116e35b845b1a720ff4688445b8d6e32d200fc82d08b6007c23f45199056261a288d3412c5248d4a3e432580fe0972035c06b064913fe1f9843129920832279ca13204113468e58739230d127624e8f5709ba3d6a24ec4e109ca474a24dc6d10dae0c7216bd0f70e724492078c2d7133903be07880ef01da463a078d0f701e24492242d125154e433a055c0ab174a276c5c540ab8c5a276c055447fa0f21ce48514467972a2e6455c841908cb2c741df8b3488b7408c39c903e88ab5e749f14451870a01941c4444781c2039c7774413858e0b2c78a440ba89a0a041ab838684c70a7c13143f98fba200a1e5cf232236390c7cd43c790060fcc91294c904110ef691d8a3c875f12945274059a1e6016481043ad820655621d5c7110f520e2e933873a87071bb43798ada86f72464b7b813484c724dc1314369805602d21afd1ed26a20f521acc0f926510c966af8d5a85f715642ff42e58d721aac5d9414785ca287206fc14701bd0b96516968d20f10b8e2b7963285af138426e8f1e804b009450c414982922f9a147c851071909f678681bb1de1090ea2588ff20fd08de1ad803483cb4ca428e418b846e09e20a4c36920320d8c805414781da27f2096ca25128504a6801851c816f1cc406c40a595762ae43018ab281434014791833d2235027e04680c280b32a9c85c4011954618aa002c735064655642ef80590e5e00140bf857b0bca4cd4052800502fe179403980590bbe03ac19182dd112e0b5c2be87fd0e5e1f343f882fb0251001605080590e6a001400880b705ba0c8c39794c509924ca428c8da726d2107c3da97750b6a027cb4d40b785ba0c8c2ef81a92c8e106c540944f051e09f404fd29f0572110cb39401180b2177c002801100b71564bc4401180221ff405085df028e016400280b70e6a016c1918569031610dc21c841f270603a4171812d01a6027c0a4412d82be28ac2059083077a2644149866d0259062e3fe8005289e111c121815d8d522e4202dc2dd06461ff42ef872f0882110c218944f0ff62a243b881e507f20e2c39787fb0eda1dbc3b1944f051e161c17291ff0dce1462002c0a10bbe051c3fe805900221f3432287f90fe20c94002964703520c8caf193d105ba15a439a82e306b205740c2844f0a8e0d2c12d85792696039454d876901de062c02d89e486b30b7419185e5112e12e41d683d126961212002c0110142))) (q (q (ReplayFast.packedGroup 6 0x239c283908885630e843c08795103a0ac433d467d8402358233dcc910f424e6c3f242b18b9e2e22004c33d05625044485800911ce56c22bbc7cf0bee143c36e85768cab0d1438285590f9e58b4392857d2d365c7c08985810b061e5c31ad4ed0e9518c63cb846d268917662ec865a832f479438186d70f26524c329819712761f8442283d7040e15fc2c1835d030204d438b818c832f066c0cb91e50e061e4c32981ff03fa57eca5c80350f3a4b242c1818d0e2e4892316c65b0e4a1282315c19f10090c768f287030a861b54368831d29ba539a30ed1170cd647322ffc2c921ad17b632d81130bb30604af381a529da026c0c645d79b72362c2e785cb1b4514ce2fe85f90992196a1d6c78d0759148698e92390a4e0a74bb187ba8a1f14cc29045038a1e140a2dac0851ae5168e12988b08b3b0a7c9d745098a1219ac33691ba8b0b0ac401a457d8ab215bc2fc4577aaf211622b0c66b1fa606ec84a452982265c7a290c5290a42449a29cc7cf255914ce32e86610cbe448a294c66b0cda476a28dc78b28e1143e32e86612215142688586692211140e886866b237d08e611c8d2a848b2e8c5a68b05166e2e9457786fb048913fe1008b5889fb2ee45858adf177a13ce1cb8b3c867b1cf419e410781422d5402c8b0d020e2cfa278d79117d5139e6128bf117c23624603440b88162f0226ec3bf1b123682211c42310d903360668bb889a30ecc04440cd967a033459244c795fe180c58144b596aa129e3018b9488cb11945ca449f9b96349c1df8cf8893b5e4c5e142398472374a242c52916a511fe5d28455963e0efc59b443f93c6405c1808f6888172df45a18d8916550fe63008b928793000c27284dd1bfd0e6e1cd8d8f0c0635221cdc6010c1a35321cbc629080e520c8fa93d2867b1d0c37442f58e3a5642178c4bb0e950b9637e846285af428c0de91ca84fb1c94291424d82fe12e42bd85e6848712ecb07423b8f421e24b1e83a3273508e61df8cfa83c71b84425926c809f013c02a851a839f2ffc59241c79a42327c5ff8cf482971624877412ba3ea2342091c02b2e61041e31280f38e3a1bfc1559483278a4b0c3aa88de800f110c00340e9839e3e62052c1c703c502865b58b67165e0efc58b409d9ee20c04828406f825639fc72981d11ce500e655a8b6b0c522d7a017c6990039004608c93e6800f13c404e855f00221cd42228441086257b440183f90fbe0fd41f983eb2bce02842b485db0bba029400394b52cbe161c01c84732bda008ca5a91f324c609bc037809b25c2069403f802f2cc901be2af87cf020e0224126806f0232169c437406f945616946cc923c800f15a48f9855f0f9e004439a95390bf21b7426785a70b4a48f42a196c3066a048c06a826f00fe2844500933f0486001c41c8825140606f403740a58022027439a84312bda200c1f580a480731cd401c40a1abce57b48f9855f19aa4fcc05280e925c2578cb4a87352f7202cc13780a115165e044f2839b04fa0cf47eb40e999aa17e4afb97812a960cd2052d5ed078d027607980110e6a200c1f581a908620fcc1fa87df0f960fe405284450472052c1e480dd0022008c04e82d681bb102c5d28635171902769e585690b4e16942d1923d066a037409193e3094e295c07482f10476027414a82e5003a1ce417a82eb072e28421e4c01104721114052873510060fac21881a90cb215d416bc2d709a22e942038b36829706a405983c908164f2c0a582d6881718743148b9882971f2c0a5923c879302cc32c857505af134416b81b70cda433a1e3cac3158e2ac41df8aae847310c439a82392b36150a11cc431078e029400884450e6a200c1fc83eb03521cd440187cb097608e41e485a50b5216b419a850f0a0651ba1e4c5dd18e20cd428685092ab908e62ee873504720cd42d68c70878f0294008844509761cd42f397b9010605e49e584312b36200c1fc87cb0fbe0fd41f983eb03520cd4aad89b10d120072052c01101490ef63bd86a6875b1c442f64375911e47ea1b9c1f72e990cb67bd908e863b1e4c22a4317a6fe102a18ac16706290bc604e831685cf059c4f742db8ede0b6a148c64909cd0a2e263856085071ee427e427f8f7222020f1cfb71eee07247c4412b825606e40e28e5a82573b3c0db8e6682235bbc21f8f77037a3e4a087cd6f0bb226fa028d1872d3243ba008c441002100e68f985428023014400887350222111408788030fee1cc43979515007104460288445002210c41fa93e3007101460088051025615f439a8111021e200c36d86d90fde048a088c4450f9615f439a81111a8e048a095c0112df2182402883f327e504462d284fe821f200c3db864f13c1014622280510c9a00440888a810bb6155c39a84312eaa08341fc88030b5a05442c387cb0fbe0fac1f9812b052219ea02ccae1159a0efc5654051888a004408880512df206c4137805901e71ff450f4059886203a42b48735100615d41fa83f300b2121481f405981d201642d185a701e652f41de8965021e29ea079c15f000e03cc10d41ad8f6e5b32028c5db0e6a0eb42a680f900a104462228110824f040c2a5411180225be4093804f022210c4106814f0b5a16840a881ad019e566c9e5878f0c121cd41fc87cb07ea0fcc3bf814b829600720d6c735047218241f587fd0bce15d425c849d1342) (ReplayFast.packedGroup 6 0xeac4e486f100cd0096004868f0c5a01a43158199082e18ac46d83fb0d1e1494a498025123e17dc3b391ef0dd606443148621156d0646578871f0fd624c449788c311a60c92012c3cd082e18ac46d83fb0d1e1494a4987cf0c2a17cc34088170dd61f6c012879f0fd224c449788c311a60644192caf10e3e07dc39d8311865607ee56d86b115c107de5dc8b2515822ddc9d48b8483231c5ca499291268a1ad4912819100660c941c34199af3a1c2c3b3922908721a042bb406980121a3c31694930d6659d403481ff083a07ecb278503123e17dc2a18b6f03161d9c3b791ef08161b4429184b309325e1c0cc86210a7901a6b3a868f29265a6c21586b5019a102c02c806909a2140c2fb801d087210f43b7872d2f0d01a6a4980cd2d361ad4215967503ee0fec29286152c221a0432d84eb0a0a01a400e83110d3901a617c9493030e033420583832f1a24c4499801d1186203c42986910a221a7491a80688d6b524c3c994ed26891acebce870b0ece10e42bb81ff0d024d8c21544fd89fa2b022a0cae92f2e1502356cacd08022b2a33dc9ed0cf643ca355c7ab0f5a2c6a353c6470a851a865928ac1081a2ef234bc717287d09c65e1827115c91a3e26485428d1b017ca028403080e2be2342c05f164a2ef4aec8af28d03142c32d467d933627b4335916d06023f7233dc66921e919563088b528c632c2c5dd83df167918b600488028baf1ea43f2455b8cd64282035c3270a1e185403585350ab50bd617a86690cd6444a2d1d1e50f264d140c0818c863f26c418f44a5894a475a26ec589059613722c4cf590cda3c92273c53f09ce27b433490f289cf1b1c337841289bb27b487a44818cd61202033c06709ce175c197c5612229019e30a832f126221dc26e83ab0dda49a453f86550ac257fc05e806689bb2ec45dc8b2509ba5fdc698455b87060eaa29fc53f1e7a0b34897453f85960b1c79840ed8a7e03b40708fba8a7f43d40718f9c890306f40e08f82833310f44568198875f175c4568481075e044420785610b1113c632e866122291346314862118022f5460843b182e2279a0b1c16320b90ebe1d785d10b96326a1d7cc970b9e32521b6c7a90fd10cbe1bc87ea83bb533c8f2880283b71c5cbb28997076d062e4ad943081bf441433591b280d322ac06f80490316076c257866b2476415c7cb910702ca01a20edc0490ce23f348dc919922fe42347a584a5052e05b41d893048317037c0c584af03b62d1c27885cf0d6230320edc0df009219ac91d81db03ba0594034836d1e41062e338818b168e13c43588be9077e2f620c5c21709a20cbc0a181bb1f76062c3718c36865f41dc7878f83075e0b2c046832e89a32c94388873b075e06ec0c586e3185d0ebe14a80491e1e42741d78f8283173e941b18fc480130024402862b03161344400855b0a7d150656384091655134600488050316143c42084ff0c562004268853e89ff4d2c20b833f273a1da4a72844e89a32bc427f84d10c222acc5aa8b49081e173c17a44d1830e07dc3088ab316aa2d2458a85cf09a114fe5df8bc317122b142e7853f2bde0bd229fcb89030e07dc59484d1828647f433690a08317168c004880509a25844290862b0cb614142a0853f0e4a2004316818b09fd148615c84172bd5062e3a18af10e3e20142fa86150ab206843e788730dd21d1c1d085210316160c62a86a10f021ea43f2892f117218445aa93ad169118b640085410a7e156440281a10c562efc5e18b89158a173c31687470a422ca42c1823b0f2a2c3a316c7250e8621822d1c8012ba1002600488010ab612722bec4b7096611722add5d72b9d11ce1c3947d0efa24ac2fe42f5a39219b488a427784ee0c7a0cccf5d23aa1a048a7418b853a062a083c3e100b1002600481071002066424e42c187c20f8c57e41e58e021e5cb8f81130b0506662848611165a0f84567413788e6060404081e4820f1d2440087cf033215f4a9c95890daa1b74083841d0ab6583c45f84b725ea4d143b193410c5a18445fa41078ab206642be93fb2a72133c2da86d5001220040838797268a160c25b854500fe04dc45882530d1104de09b8688820f15649fd9539099e570cac48615099a53b49a285810f2a532410483fb093a19ec05084ff24160bd40834199801220043e7818709a217d416087270b46196c0ce8199067a0adc01a863109fe12743088059165a2d3c4d088e2893b2d0424e8bbe8c5b2eb46b58bbe8b4715643e7962d0a7e5a6c9ba81130e865c7a268c5592c9e17dc26784c90b6a580425b94ed01821e5cae585a324490b062ac87cf0bea19f43ca93450b0612dc09984d10cb607fc0ce844f0e860cf447382c10d1200cca7644d18bea1f3cb1687250a821344316467d8bea15643e7867d0cb616d40ce9601244a12dc0608947067919f62fa85590f9e58b4392853f2d3618b490a93748c5b113c3a1833d0c5a418c6de467b8c2219ec65e83e3189119ee1ef83e1186119566568c7919060efc6554009868a0024158c7050f9e1b7422c95792111002632a85590e0a0d142bb865b0f9e54e40ff819d0332113c33d80090a1254e40c387cf0d8a0ac43088b59165a2bacaec8b1485630d142ac87050aee196ca9c81ff089e2004158867c8cf7303c318803485631f3c36288012a72156438283450aee185400482b10b06)) (q (ReplayFast.packedGroup 6 0xd8400040438012194c286850b0a0211c42758657036207eca498295089e01e4a5f827b0086057c0cb82e70b024a4422b94ec85cf0e6c16cc5d1051b173c5b6404382ee524c3e582a1051a010cb0e825c851b0b64b13415f8cd62004a49815f05da10ac0edccc715c1057e14a87e11002524cb1380edaf3a1d8c0af40798012195c0d8865309d614340fd82950a02142c227820901da01e40cb8e4105da076c1468f1721a60b34876428d882617fc78d41db95c2173c56a4197a1ea442c146911480f319ac00481fb0ca614042858657052a113c286820901da076c03c917e81db524c3e582a101da010ca54825d2bf65ce2021d49307ee010a076c09501fe0b6490b40df8cae524c66981972e72097203cc0090ca6143433580ed0cae07ec14a820909d606c440080790d2e0b9c10d88551052076c06f843d1f99076e00486530a1a195c0fd82950412200433580790736524c0ed82ed0a7e331a0edc209089e20040ed41f78d6207da03cc6530a1a13ac32b81b11002524c66981dd032e390403c94ed07990a560d888012926106423380cd0c062d3c35884b4818f0a547ce9123060a031c39c83311061007e14686691f36007c86d428d9f3a437400fc305051a0b1c00f40658cda0b9c335821b00ca3f72094c507025105c60b8905488b705b40b09080887b0c1406343cd879a24fc215c53f228225548bf43cd9ea23f4c72191c283b703fcaf183f703b50ebe02e8388818719b43358fdd219a46a4070809102da030a105c20b27c50eae85881c920bd0cbe33d867d0cda19a47ce830121d109ee0fc865683f7002450f413da32219ac87b402f9de63c3c01780e1284e5fa2062c66d0cd64532033cf270cd63d72032c30513f500be7a28f5107263c3a012cf2522223e72004c0250c5a0c94a4980c5100a00243e7802f0a12019422484370cf60bd4033962f00ba1b4436a80cd0bfa1dbc13d813c80cf52a40fb832f0a6a07ec163914d0cd6436a032c50f0c2a14241929493100a1f3c03387952c5e114423986d10daa01942fe876f06fe5e1c042931302bd019e15381f700ce1c44498892d1186227c1978551064e113c1fd88b70d620e0e4ae8b38865f49645aa43258d9654e2017d4930f9e1a3c2a187172a7217f42fd96fb0a0a142c28685b10ece1df43b7837f005e10dc19a83c6805f0e2401784fc86232d0458783dd15c50b5659e8bbb03230f8456f40c5804a002431694932f3a1c2ca1b83f70ec61d9c2fe86e7099e51841c785b9003a0642034c26f0909009603481a1034618b416a9493004a112421b95fb29724854a5480350aca4a4406285092cbe139c569860d159d031631581a1034610dca5c80352c9e196cafd92150aca4a443d894930a0a5b7422e406985aa18b4a498025001203142878509089210dc17a83112c5e597c03481fd11b2533c02c845b09ba173c276406980d20f1c2058313881a101c58943118a12524ca5481f703f6597c27340c585aa18b4a49802500121f3c34780c5123e17dc3b3877d0ede47bc36881db027a033413dd78700390316b3a9493018a584413d962f0a86033422484370c8e533c1e380490ac2044406f81fb05963c7213dd611018a17ccb3a92152522524ca548449086e1a9ca49865b0d0213f4282827b299e47bc3b1802e84f70ebc188832f04f50c46a028481100d0b563169493004a0024bce870b07ee1d9c3b48449086e15dc02085f500be0b5417a831103fa236418993632c860c6a189c40529010c4632d89130d190b56012862d08921c2cbce87670aee0fdca49800905aa191ca0f804318be02141db42d5804a18b4224870b2f3a1d9c2bb876900821d8ca4980090cb61a04282815f805e0332035c4f10c3901264e48540804b00243169493004a143c2fa804902be113c16a88db0c56068c0d094b90cb600d417a850f06224c6c39987710d4201ac18989d286230ee42a082f485ab002431680250092057c227832705ea143c30a9493019a098c3888067126226844618550854f2d0c57283dd1621098e46e8bae83ef154c59e415f8a1e10e40ff815f082e01a433d850908160164165965f09ba0666334866b1e45057e28781ff0cb610e433d83fb0be617d430a949302be236c1e6819915e21c7c3f5892f11a60c440fb4199a9261f3c8f2879325224d1449385a30da206043dd9329026e01f401992252f421a720c8ccc316ed01a62f9949323ca1e4c94885ed26890126012850f0bea18543169493030e0024bce94370ed2012422793bf064e0cdc0c886470d0a02842b6852f00d1064634682f480930fdca7f979d0ec61c2c2878615292610e40ff867b0cb6244c0af88db24521c3c39585d7125e234c2878615009207da0afc50f03fe10aa024c739003a55dc1c78a9b161a1ac4583402580121a3c012844f0092057c0c585430c8e034490384b32861057e024862d00125e743b395110a8501a6342805f0816019c49888c30e761b04376854916410126012862d089e0024347804900d2068c0d094b9006a15942be943080d3524c19385252d361ad434b8263070a13f41c183c7081618a4388887b00cf5c9cbb38b86809300943169493089e041419380090d1e14943e782c32f3a1c2ca1b83370ec61d9c3b4869720de17dc9df86150d02487c37482d30d324a4c15382d502be0124066840b00be) (q (ReplayFast.packedGroup 6 0x52f418f4137813e0eaa094cfe1036a434206fc0df036e5afa06fd0cb03823e3a04fc09f107e413c0e2904881b7072c0e89058818f031c0db81b32125031e86381bd2095027e0db81b3212d019e9cb8a54803f007c86481b51fa5007e0db81c11f19005e4f98f6c800300043bd87650ef21dcc3b689270da647bcaf040018002030c50f801700ce007c000862b018e132448f95e0803f019c000801f1746201434d401f80ce005c0008a1f2bc2027c31581a30342593c2ac891f0f8a213401a86d5097e1b74264835b29724d2c1fd80db2dc604a400f80df12565aac3cf87c7169a2aec5af8af115b224c437f80bf1c42486206fca1f2bc2247c26492250b6a037c09b8037806e2e8a09bd7711005007e00f965e8253160462a93390d322e745c08b5f163e1a2c578410b85665dc207ecf2713e23bd2078cfd5212e06ec88b40e181c22e92076c863071103865c0863716bd037e8868f4d04d246f200fc01f1005031e4a58dab183a18e46bf401f803e247a00bc001002e030eba28ba0812b0cdc0694017943e000400b880500c9007e1a282b0802f019c00b862b143d005e00b80670c2a007c1b986570cb617d42f9880300021c94af084ff17462e945c08ad915762c7c5a68af100921f0c3d581430e3e4f1c1548931012a391426d8f0a812b2e8c56c86fd0092061c1e788170e021f445d18ba517022b6455d8b1f169a2bc45cd87c30f56050c38f93c7055219cc3c5893112661b3c47984db10a6135c26986831e12077c78682c701761d0448d402f974657c456c40258e8a113a00fc0170002007c50f80250c560acc32d85392bc24d5c38c939d08721e549a282ed085a51340c0869d1d090096af085f3003e1e5400b80010b064d140998025101211bc25b8469005e06744388851049e11241c3402f8be61e542c19345004a0d1419b85f50cb604dc3958e84804b044c3e782ed085a09641be844f03fe1764250401fabc2287c01780170002007c19b8244803f17d43e7861500020bb4216801f0d8a0abc4dd82f3071e126c5d18ba513562c145cf83fb0759007e176823f0002007c0ff844f07422cdc5d18ba5160a2bbc2028cd0803f17cc3e788032d3610b438281e50d7e18d40898580802f287cb2f801f28ce185400080670c5606849ab82b30e32196c1fd85391c8257843ca87cf012a4d14063845f002e06040618033031a04a441d823f004a2e6c37a878b0ea5030e22f8017030200cc0c68129107608fc01287d50fae2e6c34188ef23ce0db404fc2011aad019e000806588fe2e8200fc01f2cbd00de58283e315b1007e00f802f8c56196c1598539100500966e78dcd0d46372200fd5e128ce000400f81ff10064b3c122401f8be622bcb4d81130b02160c3cb8017a6f250ca004c5cb170d000600b80010a1e140c0fd88012926002401780ab004a334c3c9801f0afe1c5c01b8581108a15742249431031604d42598511018900be287880129260c74012c39b18ca0fe430086b1171d005e00081fb0012005c2878801292600bc05580250d2e0e6c17391d5208215cc63240258a0602ac017850f1002524c66991e50b0226bc01b86d50dae044c012403780ce04f416581da805f143c4009493096e007c23c40258a8610e4a18818b07a212cc90380d12edd007e25b949323ca150c2a681812af61b44a36401780023904287400b851a2de2000c1fb1002524c3e580090cae194c000802f0a1210e422482f5004a07f410185170a26082c3f084b50016005c33485cf003e42b2005c66d0cd6433485091a900161622012c02f000210e417a84490012194c2758657036207ec4009493004a08243f0803723ca06340c094bf0b0100de28480c305ce005a012c0090cae07e4000802f089210e432984eb036207eca4980df004a06045208065013e0f2a012c50909d60634b1791e529fe00dc17391231e4a138401240df80020254063c0fd0169031600e80cc80cb19b43358a7700ca3f7204fc0f10cd2009201bc66d0cd63f7485091a9207a038408583652b4d00be00081050012194c286850b0a0211c42758657036207ec40094930f960a5401b802f0412027c06f80c705ce031206fc801089203b2063c4490cd61f84a498801018e037c17c80ed073654ac228815f21863f342238091062a5fb20afc1f7070503b64d98581135e0e1ca6440df9002062a063c801292603b2017c0090cae07e40fd87cb2926200400486570ca60004280850b020a260c01b850d08e213ac0d8809f005e03141738cd3136612d422487bf148503167ce8f251c8626cc88e402f8cd61124017409f820a0c2203cc16502e100de14f82d32f7e48d41a582332c6d00be22d802f01ce116c01780370436019442c8fdb00863f12032c09f005d010e14b910e800300240fd80430001007e1dd8b32800319ec284865703622004a49800104f6080c10287e1025a0bd4a5f801f002e19a41738f9b03ba0c14229401f8cda19ac7ee90cd207a0c1404881672fd9000633d85090ca6195c4009493000207f4103851501a21f8417a801f002e19a4856905b223e0eec2c98b32802f42bc1dd8017167d007e336866b219a42841dd859712d22d0a000c65700020a54104400193060bd4227812d0cf6142432984eb0cae06c400082a111ce037c03282e7018d000600f866d0cd601940628fdd242a) (ReplayFast.packedGroup 6 0x93c1c34553a97e0e222a6c7a7279d0f261e48b2c82ef05dc92783d28a93155cb63438fad360e3a240c40f119d000e00184808937000c24d44b7800612da0fdc00303f50c56001831488a7000c22940e1800603822a0c003130914fe001975a867b000c19e4539800614e2294c0032e3d149e0018a0e88eb000c23a4175800605d2291c0030d5d0b6e00182da829b000c0a645178006220a28ac00320c5144e00196048a23000ca31431980060c62285c0032c2d141600185268243000c090437f80060dfa1b8c00306e1140e00185b289ff000c9e644f1800651a208bc003022d139600185ae8953000c91e44a1800648a2243c0030dd11156001877e84ef09dc5bc44338f2a094c2194287850e540a21ac6ef0df62d4a200d77d17290f2658a83bf16a90f162008968877b1e843d68b26872311b412e438f805a00cc266877486f70f9c2a342f1838241f2160c2c1159a0f7c56442d7a9720e3a00bc0172d2509de58c83bf166109b659f8401164d090e1b2903683b7051c2508739154a0b5a06dc09f01b6076c41f904881d307140ed40df81d2037c0e881c503b23e1a06fc0e901be42c40e68f9e81d3090c13680e9215509b60dc81c31f15090e06f911683df27345a141cb8e221c745b24021805a00820cad7510869036e0dc80da83070d4c1e24015810a0052085c6230bc501b638283bc80c71e841c840558e5a09da029c3e9021501363d98594807b0d5444d4031830a27d2013c41906f500860138030802b021c43440038006018c0e580150006060c94b86e10ef213c200acd47090e000a009c4551741000e009806d00aa014c01080030cf2140c05a84e51be237f4349896e802707bc5408003079213fc0098ded09ca09b2009c1cb03de2a041e484ff000612a401e80132a4219846a3826d09ca380c00a94f304860bc40ca804d1bca37a40b081bb25610f2628283c904d914160f78a810db21b4ca6a92b5143e5464b3f874b1a8d13fea6a9627256a546450f41cb8ee6072c0f7c1ef1002351a0f7c6790cee07bcaeb84ff0c222dea281c6770cf228fc51c86a5146d13fe33b86791a8906ae08284bb035513f659d8add07c22ed2026c04d008e3862278d5d3143d0f361e691ee89db2f3c63e41ef974217340f744e78bbe0002270c1a92856490226ed2210669136e4a9893e85e31b6436982f080e701cc036854489af1c9c99044d38096011c4a88fad0cde3eba268c50d0a85126e4d3849a8947128c9c08b2483f71e540fd44b78dbe1b9436b852889472c945e58bea85e3169c17844a18e7228d212fc42d05da116492e825e8937195c943865a8197295c065905285e30bc44eb44998a1a4b42242c0a30bea069a240c5010679116e87d839521c90ede0428087076d0cc64f4840312ed058e3c983312ca501e603c845b02c6440223fc6790f9e13249f44479800e00121c7c83d033600d2184c38f061110f63d093f90f810e463d3843c85d30e441749085072a4582239c7690aae30d491f430b8e3e0c2a238c07d0131119e7a891850592451a22fc6690cda44020c0c5c3030215fa1c8c2e907260e4483344578aae161a229c5a514e905f614e817c888f4b3c9a892cc83c7078cbad8374887b1e8c685438f85fe0e3a006d193001a45ea1b3d16122f60c047e442c7a8060d9c163441da96620f41ea848d208d104e3b187670b810fe63cb8180879b1c2cb2f4331950248f218ac5a90b3d05ae25684af095247420b4c31502d605a203cc16f00f10c1e54d81f70cc60cc41834169a20205a40b6900687975134924925e875b2e8466b8cb9077e32fa1d5ca6b20a90e0e8cb908b22fa0e0c7e5439b921a403c1b19024801b3f24842800d22c10e3e1828fa8863b546418e4383801a458a1b9c557186a5b1a1b6c04b008e3e9a1b3c6650cc644221a5c4b30a950cc6818836722810c7e9c78896863b0acc385842d08b21ba2184d1531f690c1eb2d919885f712cc9ec42e78b9e23da169c19f06490b1e8de866f22190ade99c933285631e2447b42af833e5bea14fc41904790a6e0cf884310bd0a56396832085270d0c63f428d85560ab46154277856e09da144ca9f1bb109ee3d094da84d3061c132c0bb027e084a01bc0370ffe09945cf8b9d0d522e82132c037084200dc3fe8ba3006e513c324869a848b0d3c14d420b8522287a070d34d108e149a02dc8e504ca0e7201bc05b100200da02dc03700ca5d1cb9d8ba0806f016c0328d1b006d016e5c69407174500de5d1869b17462c141058065006e482456c86fd0f1a2e945c087ab01c2191c02d80b281c303842518b5e831f133c266818f006908f60cf94b310f1086e20c935683971db40e5420b9742287c0cf847e840f1c8c3dd420582fe2a0a01bd20908325bdc01b41ff883a5c520fec4192ded04ae202812b119907ee3b8946a83f309d4a3241f7921e466a0f2ca9d041d077615e835b04790266a1980b501320bea006c0e3001904de182830722ad027e09b809f222d076e06d90ab03ae410a0e5c7650ef61de44934109810a01f42a540c7818e04220e4d68b2d8106ce1b283910511019e03390af222a072482e41978a8e2a3c506418d8cee1e5c090418b93760abca7041718526522a00fc01f222a007c85781cd1f39059686891911eba41048df91ad011f163c9eb808e82bf1b5436e874a827b))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc3b8820b009e034459d8d1f190a099c17282d522c903460c880d1027232620c8ccaf18d20ff41f091b10cbe46d209cc353051a2ee43c187c301a230ac2b986fd0aee0f0c491818727465e242aa8c9e81a30ff4133819122c1013e5dc87830f861cbc66f8c7d19de3414621828d0e36173c33a86fd07c215dc492892311f21b3c45c84bf0f82147cbbc83a108f647fc1c38695047e339c9f182cf05fe3d1a018d3a500621084b6587ff051100c610586510ffe5d5421096cb01922ee402683252daa4e940e7831703ca1084b6586512eaa013419283172c9a1ffcb6a8771009e177c16e83231512033c0188389026204cc2bd87e7112e2f32018c72f089200c46d3946708b1013602680d107e204e2068c7ff0192082c59e80c901a20b4421087ff17725b2cbaa8269038e32646d88ccb07460f7c2c842d18ffe2eea0e3c7ff01922ee42e7826905a210843ff80c901a25b543b7820b11421814bb98ccf07be071a168c8b905622c2a134c7ff01922c9209cc04d01a210843ff80c917725b543b896cb2eaa082c9d2831704d204e40e781e587de1084b6587ff17725d540f28db10d4a36ba0f2c4212d961ffc5dc85cf293a0ff48b482671761073e59d86a51a61013606884210ca21ffc0648bb92daa1dc4b659755041607940268317027209a40e78b3b1a3e337c64282670b9e0b948b741cf97720b4462183e1039d0b461688c5d193236c41f083fd26f50b465dc85cf05d60ff48d982d107c231a2175cbb9185615cc0e742d1a2d246cc13383e1185509a625d81f300620e2209cc4210ffe5b2cbaa820b196658ac6868db51bba099c2d9860722d1013606884210ca21ffc0648bb92daa1e7cb659755041613ac0d883db2c4e0bac6598d352c562a846868db51bba31ac156859117fe099c168871b074e0e9445182690d2a01341948877221e3d4c09c830c85d72cf456f81cf8f0615dc48e9203039e163a172cbfd0c2e34820f2c0d10ffe0324105858f15be2c945858b3d05ca2eea068c4210ca21ffc06496cb2eaa034420980d10b1a2ee44a096e501060b7490981e5088a589c56f8b850b9e10aa064c4210ca25b2c39797550ffe0bac1928453128203244cb44538ca21084baa96cb064a03443ff8413889a1c5c0f2432581a24a84b8e8a71089a02140f242eb88425b543b796cb04160bac59d86a91a6e1814bb98d2285d7163c17584212d965d541928453082636da229c32b07c2115c6d982d119e10c96175858f06565d54002865108425b2c192845307c2115c23b82d12596370a23bc4212d962c9c22bc3e106561c543c186a90aee249448e88c3240615445ff8ce488a72efc209c4212d965a3a192c32b0c2e181420983fd239a461c2e7844d241e377c1338324882734243548d0e85d7163c21096d52d960bac20983ef1a11104e3548b2687df1dbc302977316390bae17584210d525b2c5da839f8c222d42132c35307fa0ab44088891061a09941cf426986a60ff415688f511f6227c408889111da0c34134839e864b43948b5866522d10baebaa80050ca21084b65820b17662b8459f8bbf04ce11dc1fe8b0d07e20c5c8b5865d22d100263cd8008850f1c4c260852b09f1087631e871d017e167a0dac0bf0e424e64143830c830330bc1f08cba80e716fc209855718ae4cc2038ca35043a01c2033c7331181008e2598c5e800f20043c9800726e6060401187fd0cb201cc2228431274e0f041e3833500ce143433480c6800f06043fe8073000e2ee4a1b88bb177a2e7c56084f315bd060601187fd0cb201cc9e5879323de1c0c062d4930189058e8778fb7036a42da039c7fd0f2601cc1f595f880e724ec3c987cb0ee20faca498073274e114c2ab818080e71e4c8f787031276008c32c85572522172446d93cb078201cc00e8b25161608ec5dc407394fe2b02011c5570f261f2c8fd95890bfa1904267802300e6058c22b86c32af60c941ae835b05d50c962ab95890c8201cc9488325000e030e40080cc80e747ecac48641064a11149d383eb064a030c1e380a1100210c42a183ee804701cc01143ef819a14bc06343c18ffa2e942f6801281870fbc3fe8abb171a030c5d283db078217ca2f6d7491741178e2068b1e89e313c42d6938287df02cca1b87fd15b22aec05985ed123e13245af879917422e9431e948f125a227c1f785e28be70fac59b43ef816617b43cc83ef00c917b62f68801173d17b630a8abb17422b643fe8ba52e4e24b444f86b11736524c1f985e387d62c14b908b368bb3235c3ec45d78c82001214bc037157505be0b78c6083170bb421684590315092614b82488ba304640f0936a80b30164572410f821e557a2e6c66f2359172e3338665235116e60e083052fdd16ce6e785cf177116c60a1854c89e313c497145af8d521a8c69942cf8dfa15dc43a82ce8b533c9c78981b71ea5168e32780368b3f13e444e977e8b2f106c9654407a9265e7456d43398c52101c1ef8339001e247449691f68b2b2ecc5918d8916e9164e58883a31655163ea4e8af915d22b9c1df8af4849f0d5c12745878f1a47e41f193dc8b0b2e943018b988aef1bf43ec457387c22bda188c2b50b090b0616083108adb027c99780de8ac34b742a640e981b62be44cf8b4281b70f14589840515cd027e04f80e901b5128638284a08abb1f9cbca8034849f) (ReplayFast.packedGroup 6 0x106c2c78191005e13145a0862727161f240ba402f83e21bc43088b37163e1ac40c49707050a2e6c5c68b05005e0e3c0269476832313045df8ba1167e1f0c313938b02eb0ab424840f3815a03cc4ea86a90c222ed20b0c7350a8614341378005027a05840c88175170106460c8861f0c720a5a0c8c6a923b6173c5ce4161a89e107c21d841b0842163c20181f1017e18e47ef912511e24c64536413d815a03ce5df86111741032605680c916f6184405940c9815a184caeb84c4815b1ff4046c08d0fa614341378735015a2f042a184c509960324077c60d16f103265e087d3098a0324a498baa8193334c3c986730cfe479436886d5094e54e41e680c912620ef448140c995c21f1426087130de222744619499243213e40c88b3f0b1e02ec1938959003a4e740fc813c815b0234a49826f0a1a023439a85430fa6131426087130de2180c054879319a6479436886b1080e2ebc5c787a109aa18942ac97011262087c44e895909ea48d423d869d003902a63068c62811b0fcc1fa83eb0ffa0f6c286808d167e2b845868bc1099609b4079408d87821cd42a183f307ea0fac3fe83db0a1a1304389826f0de2131c306808d01521ac40c886bb0d720c9c05687c509aa18944988ee1118a2274367844508821ebc27c84f523ba449407780470a32145a056c3f307ea1ff439a8ae516fa2ebcbd98813123e498c2c784310dce52f4a3240a99212241c44f91e709aa2d0c5728b1116fa0aac1a896a92b1102361e087fd07d60fd41f9860d09821c4c3788615011a2d0c5728b7d0f920aac2ac9701088a110422180a901921cea054cb1115ca2d0c3898161059202b4054888907523adca4c41618b263d0a054cae516860f6c260871301520b240568889110a2274a4c920309f2530c2dc8e78815b2d0c58883510f120f6c2c9836a811b185430684c10e261bc43e287a109aa087c498892f125a24cc19388c5113a1ac446988b9101e1ebc27c84f50176011c07186bb0d72058488788151046229c21784e9011a02b419582c50592163c4808e8f297a10c418d41618f4218542ea867109de058410b875103e21664321853c8a3327e4a648b008a2f205498f88a7058a10bc27444c787b614342ba85850c06131c56b8b3512c203ca286cb670a2e143405041e5880a0cac0f2450d8a1a2da4ba386b116c1145e28687fd16d114363088b5e89972e843128b66898b0f045d144178c222d62201cb810a7a2e2c0ba8b48878f105c9ce87d107d20f1a0c4c403098a18cc0c4875f0eb61d3c3aa875d11c10b5e48c82d6807b4a6c01e44b589961f8c25a44cb971218445a444b5896a5d1c5c386b1170512d629e8b8a82eb1ff43088b8880e7155c03994c902e90b3e31788fc84270b3c7ee866d1f390836109820d01ea035a0fcc417057207e2243d74710020f043c28603096a49645a9445382860e8c83f400b83460e92004c0b30012002a15ac2b50996121a1a4d1cb0cda445a146c28d220243fc331910284574a6c2b2845306920e9202dc22b00b513de08c803489e73624b5841f183e214c21e3c33700f6519c0c5412b87ba04aa0f8c4f310022b0456183c72e8e07c2279c7fd0a61073e2ef850e8273073c09c4117839e045a027c1cf009d01360e7804c89d7073c2ae438f839e0e3a16bc1cf05ad03b60e780ec8357073c0d544e7839e139a0f1c1cf03c50a6e0e7829a899f073c45a40e1839e03820cbc1cf032d108e0e784228003073c00044b3839e2832147c1cf051d12360e78bcc88fb073c4904477839e286a22dc1cf116101b60e7806c88b3073c2f5403d839e00f222bc1cf1255114e0e785668857073c4494413839e5aaa1bac1cf06e90fe60e7851687df073c43943c3839e21b21d5c1cf10c50e9e0e7885c874b073c42743a1839e21321ccc1cf10910e2e0e785e886b3073c4234349839e2102194c1cf105d0c960e788268623073c40d430d839e2022175c1cf06910ba60e7880485cb073c3f342d1839e1ec201ac1cf006902260e78088859f19ac3348f9a833306642c442a9855211f422d42a987564162146c5cb0b9a46aa144c289239a19bc8e542898cca59da13ec9c1165109a63dd8504846f06fc7cc421f8e220e2a0f2c87b29a1001e003856e839f073c4bf81e50ffa14620f2c1e512e6073c400897e83cb073c4bf897b07d61ac4a49896a839f0e644b341c78dfa087c2c741918e261daa0bacc5526e616041fc85bc827347ec0d181a1099218fc3e787250e02121c0ba84f7057a12342ae835904f9045e08f82370349034618b82e881933aacb2e40318ffa00c2027c79510a21152026c795056a0c4408b8a0c80635d5401b865108425b2cbaa87ff041603240268325006209a459e8bb90c622c2c2c783a30b222ec2018c04d0ffe0324105803107b611141f880d1164a108432887ff17721e0c3e197552d960c94b6a879f009e2cec6268c850cea1c6c37e82a90aee099c49288f90d9e1a5425f847b2ef1013e146858f050a357413383fd0e36013a068c651084211141ed97552d96013419280c92daa1e7c3ff820b196634d4b158d0d1bba0ab438d8267009f2ffc96a88a3027e21dc6df82108063194421097552d96013419280c90ffe082c18b8031009e32ccb158d0d1bba099c16a9160809f00c421096cb0ca25d540268325062e1ffc06496d50f3e)) (q (ReplayFast.packedGroup 6 0x3ce95d80e18ffe00c4a2780e10c322d945b186a916cd03865ca815d172502c60ab89190805020e30f861716b9006629282e10cce198c80340038ffe000c1aa939d0e7a0064081843b08964d5c92093a10a8e0e1c37382bf2c720c041ac80e1289a15f43dd869d091e151200cc7ff000600640004021804200d2001c7ff06aa020c1eb9241000600643e8939d0832493c39e8743086e0cf41c3944d152e4c2c2df850107de5292041c7490162020c40083cf0dce287c8fd95f68163000c041879505720acc15f8019252e02c440080f326e65782079d47b06fa0124009814b072102c694b8746814704dc7d882ff1f79020e1aa85c51002287a010c0f3275d000e1da801906aa1f442a3838702e604cc09785b527960084119833d00064c2c2df40218e861cf404187d105ca0fe425093af2b4216fcb0a863f285624ec304401989760d5400c8389030a0e34150808901fe06ac3ca87d12f5a56042f284a9062a06cc40080210dce0afc15e80a3074a287a051c0f308b900861aa8389086e490200cc02109760d543ca87d102fe02c4051808900325eb408180ff03e6093409884a9027a0c541cd94a30366069c1eb80751002287c0058433002607c4196814707225ed4165862901f9069e37382bf057a1232051c35502fe1e543e880a30dce0afc15e83252f5a04c42bd848c81470d541eb811300421f441d98387067a092c05182d1034d0e6e1c785e685470a7414c838681630a8c22c402186aa1e543e8841924824e8416b86e7016205fca238021064b0c54ac340b1883212ec1aa879507120e340c282a10112006408185e501620c92151c2a311910e660bf800082eb05d40664313809a2d620f7c31303dd0e469e48ae2871f155c2914007800e5622027c505071e013a124c3890a8e24dc08f870104910dbe1d7829686330aec29383190641097ea5c825e837f0acc0df843b07a906fead481b3856606fcb8581b310050dae00e94fd177106fe216841b06d5005eb4989f31ebe06fc00b436badd64d7208ac11507a5048ea5c8122869f17841e843498692197c3309112863b17742ed82ea860308ccbcc80350966044cb7b42a9855219b44b2428985124454b42911685d3033429a82c987922d62162c3990a09052e0a5866b08cd0ade21d94b8854b012417a429b8df2146a14bcb0d052e2c3c14d880116161ac4ba38b0685370a6c41b8b10852f0a5c009429b80261ff458782978c222bfa143c66d00250a165ab804d177509b68b5918706023f52115c77d045509263a6852883f31e5c0fc41fb8f1214ea005c2d1001506ce3e8831c81031ddc0fd401581020052025c04b0365087e326841c8303087c3e9818107c60f7c61f421f988a338c1ee8cba8303060465b421596262ca41f08aca84032c4c57d83df165107e6237970c8387009c0cf8486832317440c84117a6ba47b4a5b811683230f4c1ae936a83130e6c49c4107893a041cbe84175809a0f220b0c15302b2158c08d8522828306142f2413d8b5a13fa079c033072103ae07580f3037e070c78594671ef903ce07894671ea503ae88b90591e3a0754a338f98819301f42b640bd8aae17042e385db092d004e09e801300ca03ac059406580b60192009c013173e01345a6405b80b62b641598013173e2e843548b9d07821ac45cd8709169a013423f8a1e80b72c7c5d087a7098a004c5cf805b0b1e4e7458283a323f20d3c491891d25ba479c3548b9d169a01349e58b81052e050cbbb839d2d3a2e9202dcb1f174213140098b9f01661aa45ce805b019202f45a640c98f6a02b620d80e080b713140098b9f17421aa45ce832b0e2a1e9c05985690dde2c141d191f9069e2494491891d0b0e1aec35c88c325ba479c5a6873b251214dc02d8ba480275cac06485e32f562e840098b3701921f8c0568b0501e65db49e9928316be037431d8b9d04422e02079c4c50f060324497892d110e4b7445c880d23f22b6426f8b1f047e0d3c1d1854d05620dbc0a081432c6102b60098b37098a4e742c780f30d3602cc26287e3015903ce06487e3163e02cc5d081b1173a03cc3528b8d17361c642ac93b915b21eec9fa813916bd004e1dc80128193032409ecb8d01e7501c26240c9ae56131455d8297169a1bec5d087830f42004c321855f0536522411e842307b60fecb3e40bd8fa608043058b8d0c262dc4056cb1f0f5a258c5d080130f060f9c9ce82fd05d2163c1e28b81052e061c38f92890c7647f40a1892f1266085446988b910a6000427781df0b9202f421e859b044a092442d404d815a1cd4401802f827a1cd42a1802f019202b4286826f01e652740b0968f0e6218543da82a5098a23a430a804d000a2e242e786b10c0619c45d68b970ff208543cb85590c920bd42c181f1037a52fc85041618c2214343988615019202b40b085590c8200143548b9d0f6a0a9449287ed07b64ccc99c857f135e1e54b6889aa82c302b450f40f3805e03cc3088615019214342d181f1017e0a1c46389070c161ac44098b8d17361aa456c86410a9e0adc5ce40f3805e02b407981f10b4619243018b9681e700bc30a850d017e0a1c4638907019202b428686b110262eb43548ae30a9e2ed4237846d26661254026c641143d00be3e680ad0a1a1304389826f0de21cd42a181610f6e03cc64e944f03e210e420f8431086e) (q (ReplayFast.packedGroup 6 0x102a023c801012d00ee3fe8801177a0fcca4987fd04c500de3fe8bc1006e2e84570943716f218345aa4037806e20045dc80330ffa2d548f9808c806f2e1c01b880117722e84bb3893310a624b444f892f11a624c44618621164e1c4401987fd03e210340a1810b16f2001c5aa8187011a15444be81df064e0cac59f80bb00ce163a01bc03310022ee45d087fd16aa0234b1680ee80672d542538ba0801b01a400940098876002400686430c9a00cc50f402f969601345c9400d801a4f2c004843b088a00dc23e802f143d00de00982c90c22127440080c4802b00bc00a400d801210ec006803390020074017c3c3090d00760ba831301990036004800d089a200caf08a1f0aae01cc2fb957d02bd00561e18a1e8013003414b843b088a002422682290c9e00c421487ff0ffa06b42c786d10dbe005410680b5030e0bcc1058285086a1e3416087d9123a480cb848b3d005e2cb200ac7b708761ff4327944f0062002401680bd2bc10036225843b088a00242268227045206c43ca80150f9a193c01884290ffe513c3fe81ad0f6e5e1436886df003a155c05e8a610d0e00b406b83170a8602d417980330f0e0034068812505a9003610a84ed06120032019c965042a0e0a00ec79506fe0e243be85c7063e170200ac03312222004066801500661114a49801c802b00cc01b87cb0f2a112c222822704521ee41bf838507121df400a944d008e022401d86d12c5d011e3dc848b0d3d00563dc80090e5a00ec267848b002a170a01dc25504ae5e1a013c02718cd00de22280331002112c21d8009044e08a422881c3019a00dc05c803b0c9a05d4189403b80b2200400982e908a2155c3e5844d292600ecaae84ff0a820bec02e899480771ee41b5403787ee00ce0198643143d00ce50f81930abe112c2228009033a00cc2678037071212cc3b884cd25fe170201bc033099e1e540048227045258e42ed85bf09624d12019c44b088a00dc0198386806f0d5c2154033849610aa013cba118820efc6254009888a00dc01981e903d61134013831b001207840f680130076120c070403b81d20a7c10f8574806f07a40f5844d004e00240f680a30636163a019c1e903d61134013831b001207b401980a30b1d00ce1138157006e07a40f5844d004e0c6c00481e103da111448c80f301d1009e22281eb03c207b42268229008e51340138033289e4dfc140831706d25e7c14b94c90ffa0bb416081f68067009c023800903d607840f6844d044e08a4019828101d20f5448c86df057e09fc0ab4033a89a0da4bcf82ed1389009e0f581e103da009c0798012804f011ca2681e103da11341138229004e0bb41b480330501009e023800903d607a40f081ed089a089c1148026806700cc0ab80ab023a17e2019d3cb032615d2013d44d004e0a743ab945504f200ec019802b2a560a3a013d44d004e54ac1c282970b1e052418280550502017c2ba823d01b6102a02fd3cb02ae02ac08e93fa80ab51341b4979f09b5009ea2680271a52015414b94c90156163c0a493cb043e0c14140893f06d2254a02ac06327960c5a013d44d00aa009c1174055852e53242ba858f029208f404c830509b5009e0fe82a3129e0eac4e580270af20ff469286191a39011e00481eb03d207840f6844d044e08a402380890eae09cc14c805502a210a402f808f04ea0a6403d968b010215d4041805d0545020e14b94c90105023e0a8873308ee0c842d585bb05760ca2041d68b133207dc4af83bb0582111c59e92630039017e0c7926c80ab07ac0f4807b03c25a2c00481ed089a089c01b94bf02ae018c014811d052e568c02a80310ffe1ff42f2812705820c1a02ac403006e02044af80ab0c42187c041404783d607a403d844d299e0784b45800903da089c04384110896011c14b94c90026017c02a80ab0806055c310861f023a020e9fd8b6a80ab021c208805512824c84bab857480ab0a54372805480bf52f44cc81f707760b0402f91ee81031ab45724047810e1044031804710061f2c5028055a99e1cb402a87b909160c6400a83110b79011e043976109ad00ee9bf961f0bb6155c16f4027939633dc30c8cea801311140f581e903c207b4226844b0012009c01d94bf01da011a01dd26d0abe011c37386dd08ae0c84a26947c804f009c01d4047852e532407e818900f6513201dc44503d6089c058844b088a07ac0f68227007646848da8047052e018e0408552808f0d841b294c9207100ee00980ab0062020a013c009089611140f581e903c207b4226822900c63f548c391a1236a011c071802700f651348a482ed0a0e00ec1b18369052e0a04a3e83b10d3216ac8e640278452089c22681ed03c207a40f584450012009c7ea90cb0122112c8d09187011e02e47a940fd852e5324a5e8188811f46d41658171011e016417c9039289e0c5ca64402783fa482401383cb06be22f2031c01301c215d410f801301fa15d45cc8bc127962edc35480cd100212743058b588013112c009844503d607a40f081ed089a0c6c2c7826d01e600242ba80ab2502087c07e8b4317322f045db8b2b0f92018c33a871b04ce0d4c85a915b04ca17bc3de876081fb186c232400983da07840f58445002607a4226831b0b1e09b4079844b2b1208f4009952b01da0a5c00491fb0142189420540098012177c8cf82432365) (ReplayFast.packedGroup 6 0x39c0bd858f0d520cac08193cb0026038400281950286173c83b8439212905ee01881f101c6107c123801301c200140ca939481ef1cd4092811b0e5e1f340458061052e0f6c07b825926ca1c24607846d056a116c14740f78d620312045c08b01be03746c480e28117022c279808b07c2018414b8b7315a5022e07b8b2c80c3022c1ef806081ef184c598408b8d521cd406d80df02f60fec04580f70842107c0f880e30b1e362412282ad01ba22840c1818701e61564bc5812482f71aa406d811b02f603b400981818c0603420bdc7b50e6a5bc409241758d52036a0b8cad71b4a039a0b3c0ef01062e820b2c7591781058e3228a5b2f15057e005978482bb002c9db4157a64e5b2499240afa28e070486e405182c60144853816300a207347c9400b8026002c59387b516461aa468b400b8282106c3da87b70ede1d8c3f887ff02ae4a4c03a80f90342002c1d085f729724d3436a868f088a143c0448441296a1b0c05796b50551055e20d87f1255203e20a5c00d00e1050614880f8827f4bfc0a0413d88364efa095c12b26320f6203fc07f06765aca09bc013082e0322098c655019904be0ea823682570ae49ac40398072004a094c1a909c2044c1bd403d86aa00f2003c0070721041e0038106824f001c0c04125800e0a1208ec00704f9046e003849c8207001c27e40ff800e09c2045c007011503f6003823881f3001c50f40f7800e5f92079c0072d3d03be0038bbe81db001c5cb40e7800e2b8a071c007165103860038b8881bf001c5a040dd800e2dea06dc007176903560038b6881a3001c5ab40cd800e2eea064c007178503160038bac816f001c271409586ba00d2037c4ad095e1292035c0c501be027c0d8809500d61e540ca81610f6e566c03e80b70ff501ae03780df0362519c06485a9018a02549d0879506c2027c9d381ef222e432c81c80e70446059c41a8857044a13c403540c9818a02540d8809f019203340ca91fb01b9031606280d1038a074485440d1a20a06e486040cd819a032606f81b1013e03241ea968b2726566c9ac40c981be06c406a80d10e62032406c40d18ff61edc06840d5ab360346201862300250256003806f01be06c4a33809f01aa034423096c101b2025416040d180de037ca3380d101ab001c95282c1066e062a068c0df0362027c09f80070b1e012414b84612d825f9c100881d0a9a4b7c13d4039836200e2062c0c52369033606f81b1019a03dc91081c9067e0072066c0df0362027c037844f264a00a408d80d507a6118407c81ef0f2a13c41448012818b43140db910c812b566c0ca815b29360a4c0148095089d030e009866d03e206f42ad40c1800e019424e80bd8c220b2205cc17b073102d60038dc4812742948e6843b2cb24a4c2f8949b087210c43f9912702525e2404981648163001c30440a98e7e1d1428a40a3925e06ec2b04099800e15ac5bf4097800e5782048c5430a1d023e32684ea811b01ec5dc40398c4e00e2044d5ed039d020e3088b5481031924135403b807641547ca81d321f501ee0268b5480e723b445294ac80d311340df40678f2a5ab2031c35307fe018a007c00f11161532031c5550d920b3c2aa972880bf0c241b340558e62497a028c1c1036e3e22023c051008e07640e28f92808f3ef40e090f6807729740dd82f0806f200c003c03b000e0f2401b803b2e8e2d3c40086b116a500ee400803b0f260154023801280ab00ec3c98791006e001c3f180a900c900ee01d974700aa001c3f188010039015640080630026015402f8675000e00dcb16864700ce08840394067802614f42ef82d90c423b92031c01300aa00ec3838007006e01a403386ff00f658b4400808100c6020c2c7966b0ae1020e003853d0c4200dc3d0812b2c5e0a5a040c7e30442078c1bc858f019a0ba435481e5167501ee0338037000e004c3f1808d10021bfc3e28b3d03962d9415584c123d61352033c067002501ce2ca8b3a80d3004c400805f80be019e003860d04ee001c3f1943700b1017e01d870700ce0a5c02f926280cf5cfc01d40638c1a2cc202fc23f0026001c0f88629006e0e5c59e860d2e4e2cc449791e5110e0f6c0fd8b1280ab004c0038037082a0efc0318b1c8077015401d80131002001c3f1808d006e072c5b28ba9167a1354306867312622ddca4c943715bd015600387e3007602344008ba9006e001c3f1808d16ca13041dc848717fa072c1f58013001a1354306893116ee22741698799292a13e40f8865b08f602fc352858f290a2ec201dc0070fc6015402f83f30076121c1aa8559286e1e648f291f32bf609a43688437087611441c38001246a081434e403b800e00dc03386b10075017e0098055052e017c0348007006e0fac400848705a61e640f8863f170a173c11d8b2480d3017c033c0070fc6030a02fc0370d6200dc003801300aa00ec01b8297000e0fac24382d30f3207c431f84b50b9e08ec5904055806e200405980a9008f18345bb403b96720efc59040078ffa015401b803b052e236c3fe804711aa023439a879300be1c1ca1b80130a6a019c2c291e50ab258b48f985110a7e11040f895e7000e2e2c5499667096e03044eb860708a62caa033c7fd286e2b94023858f06561c5401d829711b62d0c46a85511212227c074948280c7180c009405f8ffa098c023405591b6)))) (q (q (ReplayFast.packedGroup 6 0x1524011850f002500ae2ab80e90bba113c17783711509006e00d8cd52b365edc05980890161006e05c959b003202cc00d96c70046143a00dc77d0ac6157c9ae966e80331edc3fd959b289e10b400d80190056012c05980910f6e1fec398842d005a1df49ae855f2b3602e41a196e70b4208440d4402da89e566c3db87fb085a006c00c802b009600dca27959b005a09843db87fb0dbe0184032834e806f02cc3db959b006d012e1a087b70f9a155c07496c7248e2aa43ca84ff06ee0dca00cc7b70ff610b41a0801b0dbe02e40728085009e00642ab85c102320694a5c82f68033013ca2780850f9a02e43db959b0ff61cc4216844901ca0d0cb73801b04620d0405980b7024203dc22a85c12d8e506c9d3834b248e0d849b08169003229041638289051a134c0b58a6f0096128c0698331076245b2027c0850f9a02e43db87fb085a1124072834100361b7407480b7024203dc22a823501e61edc05b87cd08aa506c05c817f009d03de3be855f26ba06ba074c5dd0bb60c32042d44f01721edcacd87fb085a039400d86dd0da24e94128831101d203cc04281790b8e298424b86870ed24d7448240f386220d041a1830d112e4bfc27b85c681d30c441a184490f6e1fec368959b0172513c2e096c702320d2c923803509120c3497a817301660b1c146829706ca00661708019207a199480240e580ca10b2069c5af167502e603080a980164c8a047d35700d70a4ca1981b280cb01940a0802480cb10e40128061801e57b407c40378042113428785bd020a0d2a012c037004310e4226833f00421ffc01284430166139c3a480610e4a19342878349028a0a2c16b80e880c31d2421c87ff0042113422184e7016600941a2833f00c2143c1a493012e6611243a2952b05d60dbc07484b9017252e42ce40618ffe0084226844309ce009432180b0804f03840a180e2804b1d24012802101660cfc21c844d05ea1ffc0244025888600842ef8025016216942d384390ffe07c419f8021068a0d1c3e7863f029a018422481230e7e0924024838101a5009621c80210166110c0f88345068e1134035810d0246112439f8249052e0e0405c402188861124010843901521ffc18e833f089a1d1c1528064804303dc21c80a90ffe0c740108345067e113407f802505d6053cbd4830f07aa11243a380e500c9009601083b701ee10e407f80a9089a0094bd4830f07aa0cfc1a280210ffe0c743a380fc804b03fc0548021067e10e4226815104060edc3a380250e7e009c3e894b9011e142a013c439089a00841db874701521ffc18e8345067e03cc01340ff81ee10e405487ff063a00841a2833f089a0824107814f0b6e0bac1db8747097a11a416b80fd804e039628480e505e903de21c80a90ffe0c740108345067e11342c7806508921d1c07b81f10a1203fc20782f481ef019407b8643033e03ca07bc0650a120bd407f83c5023903ce163828901cb0a9c1e28126815311343ff80a9000102e63a380e50cda2a6a054c00f087202a4010834529720e0414b8347089a56b43a380e5050e2a6a054c00f087202a40898114815300843ff80b9026900861a28347087211243a280f3001e1f44a5c96f70a8e0d54054811300420e1a079c0f30e8a11241a2834708721f44a5c96f70716151c0548113004251f2079c013063a1ffc3a4879500ae4dcc19f858f063a10e4226813305d607e4bb082f5080a5ed200bc32d21060d9400b40e782fe225a06fc3b9020d035e1aa838681a706241c28296819f15f4a69404f832e57a402740298052034a039c1f500e5033623080d6811f1c94067808e80c756445934027875a009c5d0833f03f2253c0319255093e0e8cb9b409b883211340df81e723d9024e2828207082501ce04d9294801f003c20140639742163c07e802719ba26e467e4061889a1372007c00f0236004c00780bc806705d4077401f800e004a007c013001e038c4e1800f811601840f8805706a60ffc00f86ef001e163c0b38783003a1762007c01f00c207c40a187b300ae0ffc2c5808b000a1f2420f801300e600cc3c1800f0b9e018c4948297212a2b5c1f8819480e701840f8841f0026188c0a1805707fe162c03986452f4e058a039c08b009a2d54045804d00c207c400f841f0026050c02b83ff0b1600143c1800f0b9e0074494829723660fc4567401f80c207c40a1805707fe162c045800500e6107c07780130c46173c84a91cd02b64a4c9f781590052432400f807d010203ca039c06103e2050c02b83ff0b16022c002858f00e6004c311808d0c8a024c2e780ee811b1cd4092408b81161ffc066407381da03cc317807309860342045c0130ffe1952030c7ff0026018432a80610062022c06f86a90119037e1cf8012811710840098061289e1924a438031009a2d2c009860500c300c43ff812480af004c02b80de803b03dc0268b150e6a00740738b2d07c22b3c0458061052e0f6c07c85590026150c13781030c9210ac2fb86d51a79040e030829707b607c40338403000a06540a185cf214103de06080f710ca039a07bc03103e2018414b83db01ee566c0098403000a06540a185cf212a0ffc4de40f7806207c40738061052e0f6c00986a901ee100c9e5839e81ef162c0a185cf0c4600140ca8da881cf037c0718735024a046c01881f107fe018414b83db01ee) (ReplayFast.packedGroup 6 0x99c2968bb3016e006425f80708087085c10c8b17129225145958721278224c443b889d00860c2c022c6cd0cda0872021d7c9009e21fc296804309f5010600182970026002401181f101020acc1e380490b1e0084023944d00aa519c01e803f07720b0c1b68fb31f2a3f1c7d38fbf0dee086410b865b06060ccc43e886707ca002c0208945164e2cac91b85d30879010600182970586099c0418219066621fc10b80410c222d643d38219047605bc022896c8083255c5b592370ba608ea01fc0bf162e2dac5b383a32782028c01f403d80065d9421b808105660154016d43323d9008e004808100060acc20c808924120a4c05a943300a9000eb488053034200f43b781a3043607c415983ed248210e4004939d06aa1e543e882c3008210ec2a38077049e4e9ca268035010a0034016800300aa008ca33893d020204b403a84e50952163c009806f00f2084c33d9237017e255a042c0090169014e10d83ed00120d54b4880410a8e26d405a805281030fc41f4803280ff029c0754037812207140ec8f70806700dc0458037052e00cc0f8805700fa004c19c841680fb022c08d403781f200dc00791f3011900de00780f90026015c14b803303e20ce401b807d0c7e0c4a03ec297006607c402b80f9006e0f7c377878d001e0d440c9818703de4cda01bc29700ae00cc0f884d90b1e361c0074033801e0a5c02b80c10842022c01b8c9d002657b401986ef08c62702014c00300424e740148269062e08ac12981dc800b1cd4002402d812600b2039c0850059000e001802c805f1cd40174071894200b2036c13900590086010802c80cb126c016405f8a4200b2029c0530059016e29c802c80ab5dc4016405180da00b2023c4df00590116141802c80775d8c0164029a53a00b2011c3f90059006e392802c80331c8c016400d8e0a00b2005c7830f1a2c32004c7ff000b001420d800d2d164e740ae80f90346002cafa8008801711840404009a73a106c00694b900120f1c15c87312d16002c07c96f100fe096cb6881a300325bccba8815d005a175c1ae848503e2004c3be80552976033c00f81990a12084c03882cd0cd202ba006c15d273a1cc4004841b005a110c222847908820fa402d8055008a0a5ca5e800d1352584400d807327ca0bd40618113144e19a422f811d0726417200dc15d2c220a5c00596f12de6068404082f500fa055409a80c3144e19a4297845f20ba0e4c58b400d82ba00240f8800b08860154222841b01f25bc4241801b09a2003406340098522002200cc35b012900260188013005e181409240058b1e106c00c8005289e0daa002c41b000a110ca5c800901f20b440d081a3006a15942cb80cf00ca0be4837844d005a175c0f8801305ea084c20480bf162d0026002844300ca113420d82f923da0f4c1ea89a506ba1b7c0a9800903e1006600284430836002c3e8801906ba5d041e9818d0161006600284430892019400c82f90046256c07c813d0ed21c2420d80872972045c344846b2b55008e0028443083611240328019004652e407c859703460b44b098035005249743fa80748053106c002859700ca0be4837844d134a054c0a581f0804752e48f683d307aa0e043b486d70d11006620d800b02be5bdc162812880131f441ea83350dae144a002c02d00120064002832b003d0066222841b011247b4ad4937d0159002620d802d000a002c01180291a961fec36f8009003200ec1e883d908f20464016832b1596054c0098109051210240f8403b8016513c6a587d10ed25d442788161274e11cc084850f0165006609e83e900325d42014c029005a0014011832b0fa200ec22784750ed205da01dc3e9003d0026016800502be0cac004801e8047008c0f88029805a001414880d3001202e2011c02d000a059c01183350656002c0148d4b02be011c028844100762b2c20483a301e230ec3138c3280a3002c0af8d4b005a113c1db97650a96076a023c3e9011d00a6014801f26c20fa42278293076e152c0a540298c8a03e2011c1b1005a001419582f90016008c24c802923da031c0098535159d00a698c864527ca047c09e8170804706c404f8d4b2631001617c802d019a06c401480470ff2008c08880cb2632192c00280e480471fe40d882f9088a112c01180f52d81008e0d8937d05f252e413c80a500be014404d80230a8e0a5a011d6db004658e204dc36106ca5b6c04d4051a2e641b40e98fb2808f03340d88047088a4df420d844b02be52e40df80a904b65b6c0a48296808f00a406681b105f2002c171814725164c62014c0cd03620be406c8051083606c4014804680a31fe406681b101b20be4249802900a24a4c927959b0026042433d40e58026126433d40d9888a106c0c840298052566c09580d90ed201f40b0402982b2056c03e8028819b05040f840098026109c01882f9005a04f41f4920901120d6c004819b089e0a4c00280cd02fa0edc2a5832e81a70a4401180b081730cac0b840b78c7a1202056d35704bd026e21f82408123075c097403d87da00f2044c3e9013501562128054810b0f9c001404f82da527a025c3e1038d00de214858e805b04c40094023801602b2004c4210012008a015c7950012190c3e781ff06ea15c41ab85028047193c00c401baea24a4c9ea40198f6e1fec36f86d12b361f3400c801b0056)) (q (ReplayFast.packedGroup 5 0xe002807d000303e4009800b07b6000c00b800f00121f8c00280210002001c00682b300ca06fa003c00300024df400b800500160f6c00780090fc6112c011802901ae0adc12e4001800a002c008800907b6005c00787e30032001c1f1829700520dec06b923500020c8c16e82db01ce00ec134401980160f6c00b800f086e52e4a5b9741006a13342b28009002e1f8c09f80008023005c008400b802e002400c80130d56000c0f886290dfa003c3f1800500160a5c9ce83e70b1e00a438f970f05362eaa005c009000607c4009862900321bf43c696491385000e00b800f0006004c0058ad5003a0f8c14b8d1b0131007600b800f0006002c56a86fd170e1e0c002802100121aac00987e309562d6c157926101565c3c2c7400b802e003c002802100060024009801d045a49ac38f858f273a498414b800b16ce2b448fc8923162e22e4173401d925a203400b800f003247e414b8d1b01f1006600b800f0006007a00bd63b002e006420c80148033005c00487e30066015c200801901be0164009804b0dfa00ac050871d0c4a26dc03140198c8600cc0028021001a02049a7842a802f004c4e181f1002e015c0018019052e4e742c7860f2b9e0bf4004861101f2007c5a891f327ea2d1200cc00903e218a4475892d101a47e49e4401780121f8c1dc80bc801300140458136800b02d4002800f00321e5401b838f004a005c32583a7123e002200bc019016a00140078795006e0e3c02e834d00ae004c00b86ef00f61e0c00e8605266e00bc0c386410755009605a8005001e3274018804d004a01ea01bc0b5000a00dc2108060806f02d4002800f0032019c0584017810a003c07786a9002e036a016c18101d900963548b5080470a5c1f1801e803302140194017a7960232008c003001d00260d480f92b12025a001c2b30006006430a8081005a009420c843903e206cca338437006e008c0048011002d002601280190012106415980b503e2016c01c4017802e0a5a01bc009016a020400c86152d120acc1eb802508320024028810e804b0094016c081003218540344025805a00240408025089d00b601683c703e247b404080190c2a000c15997650892055c2259329036600dc03f402d810247b400480190c2a000c044802500d5008e09d922508e226d200cc00900320acc05a805b01f1006600480b501020acc02a8019087603ec01640198566000c14b800900460f1c2c78047289a020402a9467007a008402481f1002600fc02080191f263e5c7c883651ec6532404e83951386038a00cc58f00060a5c161821700860e8c4ba8165178225e45b38931077a21dc0228915036a) (q (ReplayFast.packedGroup 3 0x1c00080c901de1e8400481f1001a035431e871d0f8e24c444e858f27160342006c00101de03e40018009000a0034070806d0442031435280da801b000400380c9001207c4009862901de4f4c49788d3001a037408580e2801b03e42c58007001215642998187000203bc07c80050026173c2c58007019200240f8862927a624cc429892f11a64b74264801b0f42000c07180270b62166c0ef829708f602ec039851c801710340714009800e000408d800101de000420c8009002a0382004c00101c6004c2e78009125e22e415882971a3600b2004c0050042000400380c909aa08b406a871f24c2163a003c0050115) (ReplayFast.packedGroup 1 0x1000e032400481f10016004c0078001000e032407787a1001207c400680d50c7a1c743e38931113a000c002805f01764c0c068400f8026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32612 : (runProg 6 (evenMask 217) (s32612,get4 s32612 0) p32612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h14 h46 h52 h64 h78 h91 h96 h102 h112 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32612 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u96 Z3305 96) 128),Z7072,(R u1 Z4 1)⟩,⟨Z748,(R Z4314 u91 91),Z748,Z748⟩,⟨Z1566,Z5012,Z1566,Z1566⟩,⟨(R u46 Z2349 46),Z6010,(R u46 Z2349 46),(R u46 Z2349 46)⟩⟩,⟨⟨(R u68 Z170 68),Z3548,Z7243,(R u68 Z170 68)⟩,⟨(R Z969 u91 91),(R Z4650 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1787,(R Z5228 u112 112),Z1787,Z1787⟩,⟨(R u52 Z2576 52),Z6350,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u68 Z377 68),Z3803,Z7439,(R u68 Z377 68)⟩,⟨Z1135,(R (R Z4789 u14 14) u78 78),Z1135,Z1135⟩,⟨Z2005,(R Z5495 u91 91),Z2005,Z2005⟩,⟨(R u117 Z2780 117),Z6749,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4045 u14 14) u78 78),Z7649,(R u68 Z589 68)⟩,⟨Z1330,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1330,Z1330⟩,⟨(R Z2184 u110 110),Z5738,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2946,Z6911,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3373,Z7112,(R u65 Z24 65)⟩,⟨(R (R Z782 u14 14) u32 32),Z4398,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u96 Z1589 96),(R Z5044 u124 124),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2407,Z6089,Z2407,Z2407⟩⟩,⟨⟨(R u65 Z218 65),Z3593,Z7278,(R u65 Z218 65)⟩,⟨(R u68 Z1010 68),Z4713,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),Z5290,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,Z6426,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z431 65),Z3875,Z7471,(R u65 Z431 65)⟩,⟨Z1179,(R (R (R Z4807 u14 14) u78 78) u91 91),Z1179,Z1179⟩,⟨Z2028,Z5562,Z2028,Z2028⟩,⟨(R u53 Z2822 53),Z6786,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z644,Z4092,Z7702,Z644⟩,⟨Z1394,(R (R (R (R Z4886 u14 14) u78 78) u112 112) u124 124),Z1394,Z1394⟩,⟨Z2219,Z5785,Z2219,Z2219⟩,⟨(R u57 Z3000 57),Z6948,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3424,Z7164,(R u68 (R u65 Z63 65) 68)⟩,⟨Z882,(R Z4506 u102 102),Z882,Z882⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5095 u91 91) u112 112),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2439,Z6194,Z2439,Z2439⟩⟩,⟨⟨Z302,Z3649,Z7353,Z302⟩,⟨Z1070,(R (R Z4747 u14 14) u78 78),Z1070,Z1070⟩,⟨(R u53 Z1874 53),Z5336,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z6546,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z505,(R (R Z3987 u14 14) u78 78),Z7526,Z505⟩,⟨(R u96 Z1219 96),(R (R Z4824 u14 14) u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2066,(R (R Z5660 u102 102) u124 124),Z2066,Z2066⟩,⟨Z2895,Z6831,Z2895,Z2895⟩⟩,⟨⟨Z713,Z4153,Z7770,Z713⟩,⟨Z1471,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1471,Z1471⟩,⟨Z2238,Z5823,Z2238,Z2238⟩,⟨(R Z3075 u64 64),Z6983,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3491,Z7204,(R u4 Z154 4)⟩,⟨Z915,Z4566,Z915,Z915⟩,⟨Z1729,Z5163,Z1729,Z1729⟩,⟨(R u46 Z2458 46),Z6270,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u4 Z339 4),Z3737,Z7412,(R u4 Z339 4)⟩,⟨Z1116,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1116,Z1116⟩,⟨(R u46 Z1939 46),(R (R Z5428 u91 91) u124 124),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2747 117),Z6661,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4020 u14 14) u78 78),Z7588,(R u4 Z551 4)⟩,⟨Z1288,(R (R Z4853 u14 14) u78 78),Z1288,Z1288⟩,⟨(R u121 Z2123 121),(R Z5707 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z6885,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z732,(R Z4242 u124 124),Z732,Z732⟩,⟨Z1509,(R Z4965 u91 91),Z1509,Z1509⟩,⟨(R Z2290 u112 112),(R Z5869 u124 124),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R Z3209 u110 110),Z7028,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3323,Z7079,(R u1 Z10 1)⟩,⟨Z752,(R (R Z4342 u91 91) u112 112),Z752,Z752⟩,⟨Z1570,Z5021,Z1570,Z1570⟩,⟨(R u46 Z2354 46),Z6042,(R u46 Z2354 46),(R u46 Z2354 46)⟩⟩,⟨⟨(R u68 Z174 68),Z3568,Z7250,(R u68 Z174 68)⟩,⟨(R u4 Z978 4),(R Z4666 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1793,(R Z5247 u102 102),Z1793,Z1793⟩,⟨(R Z2608 u116 116),Z6366,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z387,Z3827,Z7447,Z387⟩,⟨Z1151,(R (R Z4794 u14 14) u78 78),Z1151,Z1151⟩,⟨Z2010,(R Z5501 u91 91),Z2010,Z2010⟩,⟨(R u117 Z2786 117),Z6754,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z615,Z4050,Z7661,Z615⟩,⟨Z1337,(R (R Z4874 u14 14) u78 78),Z1337,Z1337⟩,⟨(R Z2188 u110 110),Z5759,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2950 57),Z6920,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,Z7122,(R u65 Z28 65)⟩,⟨(R u96 Z792 96),Z4416,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1599,Z5059,Z1599,Z1599⟩,⟨Z2411,Z6114,Z2411,Z2411⟩⟩,⟨⟨Z238,Z3606,Z7297,Z238⟩,⟨(R u53 Z1027 53),(R Z4726 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z5298,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u52 Z2671 52),Z6462,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R Z462 u14 14),Z3880,Z7501,(R Z462 u14 14)⟩,⟨Z1185,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1185,Z1185⟩,⟨Z2032,(R Z5568 u112 112),Z2032,Z2032⟩,⟨(R u117 Z2843 117),Z6795,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z648 u78 78),Z4106,Z7718,(R Z648 u78 78)⟩,⟨Z1410,(R (R Z4890 u14 14) u78 78),Z1410,Z1410⟩,⟨Z2223,(R Z5800 u112 112),Z2223,Z2223⟩,⟨(R u57 Z3010 57),Z6961,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3430,Z7179,(R u4 (R u1 Z90 1) 4)⟩,⟨Z890,(R Z4526 u112 112),Z890,Z890⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5103 u102 102),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2443,Z6206,Z2443,Z2443⟩⟩,⟨⟨Z315,Z3682,Z7365,Z315⟩,⟨Z1088,(R (R Z4752 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u117 Z1911 117),Z5378,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2731 53),Z6578,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z517,(R (R (R Z3991 u14 14) u78 78) u91 91),Z7536,Z517⟩,⟨(R u96 Z1228 96),(R (R (R Z4840 u14 14) u78 78) u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5669 u102 102) u124 124),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u128 Z2905 128),Z6842,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z717,Z4182,Z7782,Z717⟩,⟨Z1479,(R Z4925 u102 102),Z1479,Z1479⟩,⟨Z2242,(R Z5841 u112 112),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6992,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3500,Z7220,(R u4 Z158 4)⟩,⟨Z938,Z4586,Z938,Z938⟩,⟨Z1740,Z5183,Z1740,Z1740⟩,⟨(R u46 Z2465 46),Z6294,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u4 Z346 4),Z3761,Z7418,(R u4 Z346 4)⟩,⟨Z1121,(R (R Z4770 u14 14) u78 78),Z1121,Z1121⟩,⟨Z1947,(R Z5456 u91 91),Z1947,Z1947⟩,⟨(R u117 Z2752 117),Z6716,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4026 u14 14) u78 78),Z7600,(R u4 Z560 4)⟩,⟨Z1305,(R (R Z4857 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2136,Z5721,Z2136,Z2136⟩,⟨(R u121 Z2934 121),Z6892,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z736,Z4258,Z736,Z736⟩,⟨(R u96 Z1528 96),Z4973,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2295,Z5962,Z2295,Z2295⟩,⟨(R Z3234 u64 64),Z7043,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3339,Z7089,(R u1 Z14 1)⟩,⟨Z756,(R (R Z4358 u91 91) u124 124),Z756,Z756⟩,⟨(R Z1574 u32 32),(R Z5026 u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u46 Z2362 46),Z6058,(R u46 Z2362 46),(R u46 Z2362 46)⟩⟩,⟨⟨(R u1 Z186 1),Z3579,Z7257,(R u1 Z186 1)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z4682 u124 124),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨Z1805,Z5266,Z1805,Z1805⟩,⟨Z2613,Z6378,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z415 65),Z3841,Z7454,(R u65 Z415 65)⟩,⟨Z1160,(R (R Z4798 u14 14) u78 78),Z1160,Z1160⟩,⟨Z2014,(R (R Z5507 u91 91) u124 124),Z2014,Z2014⟩,⟨(R u53 Z2808 53),Z6761,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z622 u14 14),(R Z4062 u91 91),Z7679,(R Z622 u14 14)⟩,⟨Z1346,(R (R Z4878 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2196,Z5766,Z2196,Z2196⟩,⟨(R u121 Z2977 121),Z6933,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,Z7132,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R Z4482 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5076 u102 102),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2415,Z6138,Z2415,Z2415⟩⟩,⟨⟨(R Z254 u14 14),Z3632,Z7304,(R Z254 u14 14)⟩,⟨(R u117 Z1056 117),(R (R Z4737 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),Z5305,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2677 52),Z6501,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z476,Z3884,Z7509,Z476⟩,⟨(R Z1207 u32 32),(R (R Z4816 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2040,Z5573,Z2040,Z2040⟩,⟨(R u117 Z2847 117),Z6801,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z705,Z4116,Z7735,Z705⟩,⟨(R Z1420 u32 32),(R (R Z4894 u14 14) u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2228,Z5807,Z2228,Z2228⟩,⟨(R u57 Z3014 57),Z6968,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3446,Z7189,(R u68 (R u65 Z116 65) 68)⟩,⟨Z897,Z4540,Z897,Z897⟩,⟨(R u1 Z1663 1),(R Z5136 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2447,Z6234,Z2447,Z2447⟩⟩,⟨⟨Z327,Z3691,Z7389,Z327⟩,⟨Z1101,(R (R Z4757 u14 14) u78 78),Z1101,Z1101⟩,⟨(R Z1919 u102 102),Z5395,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2737 117),Z6602,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z532,(R (R Z3996 u14 14) u78 78),Z7567,Z532⟩,⟨(R u57 Z1242 57),(R (R (R Z4844 u14 14) u78 78) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R (R Z5687 u102 102) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2917 57),Z6851,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z721,Z4198,Z7803,Z721⟩,⟨Z1495,(R Z4949 u124 124),Z1495,Z1495⟩,⟨Z2254,(R (R Z5851 u112 112) u124 124),Z2254,Z2254⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7003,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3506,Z7229,(R u68 Z162 68)⟩,⟨Z943,Z4606,Z943,Z943⟩,⟨(R Z1760 u102 102),Z5206,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2479 u64 64),Z6314,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z3778,Z7426,(R u4 Z353 4)⟩,⟨Z1125,(R (R Z4778 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1986,(R (R Z5478 u91 91) u124 124),Z1986,Z1986⟩,⟨(R u53 Z2756 53),Z6725,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4034 u14 14) u78 78),Z7633,(R u4 Z566 4)⟩,⟨Z1316,(R (R (R Z4861 u14 14) u78 78) u112 112),Z1316,Z1316⟩,⟨Z2151,(R Z5729 u124 124),Z2151,Z2151⟩,⟨(R u121 Z2938 121),Z6902,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z740,Z4277,Z740,Z740⟩,⟨(R u96 Z1537 96),Z4978,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2321,Z5978,Z2321,Z2321⟩,⟨(R u128 Z3243 128),Z7050,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z7107,(R u65 Z20 65)⟩,⟨Z767,(R Z4374 u102 102),Z767,Z767⟩,⟨(R u96 Z1582 96),(R Z5038 u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2403,Z6074,Z2403,Z2403⟩⟩,⟨⟨(R u65 Z208 65),Z3585,Z7266,(R u65 Z208 65)⟩,⟨(R u68 Z999 68),Z4694,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,Z5281,Z1815,Z1815⟩,⟨(R Z2660 u116 116),Z6414,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3866,Z7461,(R u65 Z424 65)⟩,⟨Z1174,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1174,Z1174⟩,⟨Z2024,(R Z5535 u112 112),Z2024,Z2024⟩,⟨(R u53 Z2818 53),Z6782,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z638,Z4080,Z7692,Z638⟩,⟨Z1363,(R (R Z4882 u14 14) u78 78),Z1363,Z1363⟩,⟨Z2212,Z5775,Z2212,Z2212⟩,⟨(R u121 Z2981 121),Z6937,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3417,Z7142,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z851 65),(R Z4496 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5080,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2419,Z6170,Z2419,Z2419⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3641,Z7337,(R (R Z280 u78 78) u102 102)⟩,⟨(R u117 Z1064 117),(R (R Z4743 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),(R (R Z5320 u91 91) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u52 Z2683 52),Z6510,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z490,(R (R Z3978 u14 14) u78 78),Z7516,Z490⟩,⟨Z1212,(R (R Z4820 u14 14) u78 78),Z1212,Z1212⟩,⟨Z2050,(R Z5585 u124 124),Z2050,Z2050⟩,⟨(R u52 Z2878 52),Z6820,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z709,(R Z4130 u91 91),Z7749,Z709⟩,⟨Z1447,(R (R (R Z4898 u14 14) u78 78) u124 124),Z1447,Z1447⟩,⟨Z2234,(R Z5815 u124 124),Z2234,Z2234⟩,⟨(R u121 Z3039 121),Z6976,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3471,Z7193,(R u4 Z145 4)⟩,⟨Z908,Z4554,Z908,Z908⟩,⟨(R u65 Z1698 65),Z5153,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2451 u112 112),Z6258,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z332,Z3727,Z7402,Z332⟩,⟨Z1108,(R (R (R Z4761 u14 14) u78 78) u112 112),Z1108,Z1108⟩,⟨Z1931,Z5403,Z1931,Z1931⟩,⟨(R u117 Z2742 117),Z6630,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4008 u14 14) u78 78),Z7578,(R Z544 u91 91)⟩,⟨(R u121 Z1271 121),(R (R (R Z4848 u14 14) u78 78) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),(R Z5693 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2922 57),Z6869,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z725,(R Z4226 u112 112),Z7824,Z725⟩,⟨Z1499,(R Z4960 u91 91),Z1499,Z1499⟩,⟨Z2268,Z5858,Z2268,Z2268⟩,⟨(R Z3180 u64 64),Z7016,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3543,Z7235,(R u68 Z166 68)⟩,⟨(R Z964 u91 91),(R Z4624 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1764 u102 102),(R Z5216 u91 91),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6325,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z3789,Z7434,(R u68 Z367 68)⟩,⟨Z1129,(R (R Z4783 u14 14) u78 78),Z1129,Z1129⟩,⟨Z2001,(R (R Z5488 u91 91) u112 112),Z2001,Z2001⟩,⟨(R u53 Z2760 53),Z6734,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4039 u14 14) u78 78) u124 124),Z7640,(R u68 Z581 68)⟩,⟨Z1325,(R (R (R Z4865 u14 14) u78 78) u124 124),Z1325,Z1325⟩,⟨Z2176,(R Z5733 u112 112),Z2176,Z2176⟩,⟨(R u121 Z2942 121),Z6906,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z744,Z4298,Z744,Z744⟩,⟨(R Z1551 u78 78),Z5004,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2344 u110 110),Z5994,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u128 Z3247 128),Z7065,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 (R (R Z3311 u112 112) u124 124) 128),Z7073,(R u1 Z6 1)⟩,⟨Z749,(R (R Z4322 u91 91) u102 102),Z749,Z749⟩,⟨Z1567,(R Z5014 u112 112),Z1567,Z1567⟩,⟨(R u46 Z2350 46),Z6018,(R u46 Z2350 46),(R u46 Z2350 46)⟩⟩,⟨⟨(R u68 Z171 68),Z3550,Z7245,(R u68 Z171 68)⟩,⟨Z970,(R Z4654 u112 112),Z970,Z970⟩,⟨Z1788,Z5229,Z1788,Z1788⟩,⟨Z2585,Z6354,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z378 68),Z3806,Z7441,(R u68 Z378 68)⟩,⟨Z1136,(R (R Z4791 u14 14) u78 78),Z1136,Z1136⟩,⟨Z2007,(R Z5497 u91 91),Z2007,Z2007⟩,⟨(R u117 Z2781 117),Z6750,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4046 u14 14) u78 78),Z7654,(R u68 Z590 68)⟩,⟨Z1331,(R (R Z4870 u14 14) u78 78),Z1331,Z1331⟩,⟨(R Z2185 u110 110),Z5739,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2947 57),Z6912,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3375,Z7115,(R u65 Z25 65)⟩,⟨(R Z783 u32 32),Z4406,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1593,(R Z5048 u124 124),Z1593,Z1593⟩,⟨Z2408,Z6090,Z2408,Z2408⟩⟩,⟨⟨(R u65 Z219 65),Z3594,Z7280,(R u65 Z219 65)⟩,⟨(R u68 Z1013 68),Z4714,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1825 4),Z5291,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u52 Z2667 52),Z6430,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z436,Z3876,Z7474,Z436⟩,⟨Z1180,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1180,Z1180⟩,⟨Z2029,(R Z5563 u124 124),Z2029,Z2029⟩,⟨(R u117 Z2833 117),Z6787,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z645,(R Z4094 u112 112),Z7706,Z645⟩,⟨Z1398,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1398,Z1398⟩,⟨Z2220,(R Z5787 u124 124),Z2220,Z2220⟩,⟨(R u57 Z3001 57),Z6949,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3425,Z7173,(R u68 (R u65 Z64 65) 68)⟩,⟨Z885,(R Z4508 u102 102),Z885,Z885⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5098 u91 91),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2440,Z6196,Z2440,Z2440⟩⟩,⟨⟨Z303,Z3651,Z7357,Z303⟩,⟨Z1076,(R (R (R Z4748 u14 14) u78 78) u124 124),Z1076,Z1076⟩,⟨(R u53 Z1879 53),Z5363,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),Z6558,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z512,(R (R Z3988 u14 14) u78 78),Z7528,Z512⟩,⟨(R u96 Z1222 96),(R (R Z4825 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2077 u102 102) u112 112),(R (R Z5665 u102 102) u112 112),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u128 Z2899 128),Z6833,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z714,Z4166,Z7771,Z714⟩,⟨Z1472,(R (R Z4903 u14 14) u78 78),Z1472,Z1472⟩,⟨Z2239,(R Z5829 u124 124),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6986,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3493,Z7205,(R u4 Z155 4)⟩,⟨Z916,Z4570,Z916,Z916⟩,⟨Z1734,Z5170,Z1734,Z1734⟩,⟨Z2459,Z6274,Z2459,Z2459⟩⟩,⟨⟨(R u4 Z340 4),Z3738,Z7413,(R u4 Z340 4)⟩,⟨Z1118,(R (R Z4766 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u46 Z1941 46),(R Z5429 u91 91),(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u117 Z2748 117),Z6662,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4021 u14 14) u78 78) u112 112),Z7591,(R u4 Z554 4)⟩,⟨Z1299,(R (R Z4854 u14 14) u78 78),Z1299,Z1299⟩,⟨(R u121 Z2125 121),Z5717,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z6886,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z733,Z4246,Z733,Z733⟩,⟨Z1518,(R Z4967 u102 102),Z1518,Z1518⟩,⟨(R (R Z2291 u112 112) u124 124),Z5923,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3211,Z7037,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3327,Z7083,(R u1 Z11 1)⟩,⟨Z753,(R (R Z4344 u91 91) u112 112),Z753,Z753⟩,⟨Z1571,(R Z5022 u112 112),Z1571,Z1571⟩,⟨(R u46 Z2356 46),Z6046,(R u46 Z2356 46),(R u46 Z2356 46)⟩⟩,⟨⟨Z175,Z3574,Z7251,Z175⟩,⟨(R u52 (R u4 Z980 4) 52),Z4674,(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1799,(R (R Z5251 u102 102) u112 112),Z1799,Z1799⟩,⟨(R Z2609 u116 116),Z6370,(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3829,Z7448,(R u1 Z389 1)⟩,⟨Z1153,(R (R Z4795 u14 14) u78 78),Z1153,Z1153⟩,⟨Z2011,(R Z5502 u91 91),Z2011,Z2011⟩,⟨(R u117 Z2788 117),Z6755,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z619,Z4054,Z7667,Z619⟩,⟨Z1338,(R (R Z4875 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2189,Z5760,Z2189,Z2189⟩,⟨(R u57 Z2951 57),Z6923,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,Z7123,(R u65 Z29 65)⟩,⟨(R (R Z806 u78 78) u112 112),Z4418,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1605 u91 91),Z5069,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2412,Z6118,Z2412,Z2412⟩⟩,⟨⟨Z244,Z3611,Z7298,Z244⟩,⟨(R u53 Z1032 53),(R (R Z4734 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R Z5300 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u52 Z2672 52),Z6469,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z464,Z3881,Z7502,Z464⟩,⟨Z1186,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1186,Z1186⟩,⟨Z2033,(R Z5570 u112 112),Z2033,Z2033⟩,⟨(R u117 Z2844 117),Z6796,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z649 u78 78),Z4108,Z7720,(R Z649 u78 78)⟩,⟨(R Z1415 u32 32),(R (R (R Z4891 u14 14) u78 78) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2224,(R Z5801 u112 112),Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z6964,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3441,Z7182,(R u4 (R u1 Z91 1) 4)⟩,⟨Z892,(R Z4528 u112 112),Z892,Z892⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5108 u112 112),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2444,Z6210,Z2444,Z2444⟩⟩,⟨⟨Z316,Z3683,Z7367,Z316⟩,⟨Z1090,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1090,Z1090⟩,⟨(R u117 Z1913 117),Z5386,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),Z6582,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z518,(R (R (R Z3992 u14 14) u78 78) u91 91),Z7540,Z518⟩,⟨Z1231,(R (R (R Z4841 u14 14) u78 78) u102 102),Z1231,Z1231⟩,⟨(R Z2081 u112 112),(R Z5670 u102 102),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R Z2908 u116 116),Z6843,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z718,(R Z4193 u91 91),Z7784,Z718⟩,⟨Z1481,Z4933,Z1481,Z1481⟩,⟨Z2243,(R Z5842 u112 112),Z2243,Z2243⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6995,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3501,Z7221,(R u68 Z159 68)⟩,⟨Z940,Z4592,Z940,Z940⟩,⟨Z1741,Z5188,Z1741,Z1741⟩,⟨(R u46 Z2467 46),Z6298,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u4 Z347 4),Z3762,Z7423,(R u4 Z347 4)⟩,⟨Z1122,(R (R (R Z4772 u14 14) u78 78) u102 102),Z1122,Z1122⟩,⟨Z1977,(R Z5463 u91 91),Z1977,Z1977⟩,⟨Z2753,Z6717,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4028 u14 14) u78 78),Z7602,(R u4 Z561 4)⟩,⟨Z1310,(R (R Z4858 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2140,Z5723,Z2140,Z2140⟩,⟨(R u121 Z2935 121),Z6895,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z737,(R Z4266 u102 102),Z737,Z737⟩,⟨(R u96 Z1530 96),Z4975,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u46 Z2299 46),Z5966,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3235 u64 64),Z7044,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3341,Z7090,(R u1 Z15 1)⟩,⟨Z757,(R Z4362 u91 91),Z757,Z757⟩,⟨(R Z1576 u32 32),(R Z5029 u112 112),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u46 Z2365 46),Z6062,(R u46 Z2365 46),(R u46 Z2365 46)⟩⟩,⟨⟨(R u65 Z202 65),Z3581,Z7259,(R u65 Z202 65)⟩,⟨(R u4 Z987 4),Z4686,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1808,Z5267,Z1808,Z1808⟩,⟨(R u52 Z2623 52),Z6390,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u65 Z418 65),Z3854,Z7455,(R u65 Z418 65)⟩,⟨Z1161,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1161,Z1161⟩,⟨Z2018,(R Z5521 u102 102),Z2018,Z2018⟩,⟨(R u53 Z2809 53),Z6776,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4064 u91 91),Z7688,(R Z623 u14 14)⟩,⟨Z1347,(R (R Z4879 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2198,(R Z5768 u112 112),Z2198,Z2198⟩,⟨(R u121 Z2978 121),Z6934,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3412,Z7134,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R (R Z4486 u102 102) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1637 96),Z5077,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2416,Z6142,Z2416,Z2416⟩⟩,⟨⟨(R Z275 u78 78),Z3633,Z7317,(R Z275 u78 78)⟩,⟨(R u117 Z1058 117),(R (R (R Z4739 u14 14) u78 78) u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1851 68),Z5308,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u52 Z2678 52),Z6502,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z482,Z3885,Z7512,Z482⟩,⟨(R Z1208 u32 32),(R (R Z4817 u14 14) u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2042,(R Z5574 u124 124),Z2042,Z2042⟩,⟨(R u117 Z2848 117),Z6803,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z706,Z4122,Z7736,Z706⟩,⟨(R u96 Z1431 96),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2230,(R Z5808 u124 124),Z2230,Z2230⟩,⟨(R u57 Z3015 57),Z6971,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3465,Z7190,(R u68 (R u65 Z117 65) 68)⟩,⟨Z899,(R Z4544 u124 124),Z899,Z899⟩,⟨(R u65 Z1689 65),(R Z5141 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2448 u112 112),Z6236,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨Z328,Z3719,Z7399,Z328⟩,⟨Z1103,(R (R Z4758 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u46 Z1926 46),(R Z5399 u112 112),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u117 Z2738 117),Z6606,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4002 u14 14) u78 78) u102 102),Z7568,(R Z540 u91 91)⟩,⟨(R u57 Z1248 57),(R (R (R Z4845 u14 14) u78 78) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R (R Z5688 u102 102) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2918 57),Z6853,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z722,(R Z4206 u102 102),Z7805,Z722⟩,⟨Z1496,(R (R Z4954 u91 91) u102 102),Z1496,Z1496⟩,⟨Z2259,(R Z5852 u112 112),Z2259,Z2259⟩,⟨Z3158,Z7004,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3531,Z7230,(R u68 Z163 68)⟩,⟨Z944,Z4614,Z944,Z944⟩,⟨(R Z1761 u102 102),(R (R Z5210 u91 91) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6316,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z3780,Z7428,(R u68 Z361 68)⟩,⟨Z1126,(R (R Z4780 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1995,(R Z5482 u91 91),Z1995,Z1995⟩,⟨(R u53 Z2757 53),Z6726,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4036 u14 14) u78 78),Z7634,(R u68 Z574 68)⟩,⟨Z1319,(R (R Z4862 u14 14) u78 78),Z1319,Z1319⟩,⟨(R u46 Z2154 46),Z5730,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2939 121),Z6903,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z741,Z4282,Z741,Z741⟩,⟨(R u96 Z1539 96),(R Z4991 u102 102),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2334,Z5982,Z2334,Z2334⟩,⟨(R u128 Z3244 128),Z7053,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,Z7108,(R u65 Z21 65)⟩,⟨(R (R Z779 u14 14) u32 32),Z4380,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 Z1583 96),(R Z5040 u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2404,Z6077,Z2404,Z2404⟩⟩,⟨⟨(R u65 Z212 65),Z3586,Z7272,(R u65 Z212 65)⟩,⟨(R u68 Z1002 68),(R Z4698 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1816,(R Z5282 u124 124),Z1816,Z1816⟩,⟨(R Z2661 u116 116),Z6418,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3868,Z7462,(R u65 Z427 65)⟩,⟨Z1176,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1176,Z1176⟩,⟨Z2025,Z5538,Z2025,Z2025⟩,⟨(R u53 Z2819 53),Z6783,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z639,Z4084,Z7694,Z639⟩,⟨Z1364,(R (R (R Z4883 u14 14) u78 78) u112 112),Z1364,Z1364⟩,⟨Z2214,Z5777,Z2214,Z2214⟩,⟨(R u121 Z2982 121),Z6940,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3418,Z7146,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z854 65),(R Z4498 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5081 u112 112),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2420,Z6174,Z2420,Z2420⟩⟩,⟨⟨Z281,Z3642,Z7340,Z281⟩,⟨(R u117 Z1065 117),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1862 68),(R Z5325 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u52 Z2684 52),Z6522,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z3982 u14 14) u78 78),Z7517,(R Z491 u78 78)⟩,⟨(R u96 Z1213 96),(R (R Z4821 u14 14) u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2055,(R (R Z5656 u102 102) u112 112),Z2055,Z2055⟩,⟨(R Z2883 u64 64),Z6823,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z710,Z4134,Z7754,Z710⟩,⟨Z1450,(R (R Z4899 u14 14) u78 78),Z1450,Z1450⟩,⟨Z2235,(R Z5817 u112 112),Z2235,Z2235⟩,⟨(R (R Z3050 u91 91) u124 124),Z6977,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3472,Z7196,(R u4 Z146 4)⟩,⟨Z911,Z4558,Z911,Z911⟩,⟨(R u65 Z1700 65),(R Z5154 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2452 u112 112),Z6260,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z333,Z3729,Z7405,Z333⟩,⟨Z1113,(R (R Z4762 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u46 Z1933 46),Z5408,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2743 117),Z6634,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4010 u14 14) u78 78),Z7579,(R Z545 u91 91)⟩,⟨(R u121 Z1279 121),(R (R Z4850 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),(R (R Z5695 u102 102) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2926 57),Z6871,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z728,(R Z4228 u112 112),Z7834,Z728⟩,⟨Z1500,(R Z4961 u91 91),Z1500,Z1500⟩,⟨Z2270,(R Z5860 u124 124),Z2270,Z2270⟩,⟨(R u128 Z3195 128),Z7017,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3545,Z7238,(R u68 Z167 68)⟩,⟨Z966,Z4626,Z966,Z966⟩,⟨Z1765,(R Z5217 u91 91),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6326,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z371 68),Z3792,Z7435,(R u68 Z371 68)⟩,⟨Z1130,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1130,Z1130⟩,⟨Z2002,(R (R Z5492 u91 91) u112 112),Z2002,Z2002⟩,⟨(R u53 Z2761 53),Z6736,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4040 u14 14) u78 78) u124 124),Z7643,(R u68 Z583 68)⟩,⟨Z1326,(R (R Z4866 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2177,(R Z5734 u112 112),Z2177,Z2177⟩,⟨(R u121 Z2943 121),Z6907,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z745,(R Z4302 u124 124),Z745,Z745⟩,⟨Z1553,(R Z5005 u112 112),Z1553,Z1553⟩,⟨(R Z2345 u110 110),Z5998,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3263,Z7068,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,Z7076,(R u1 Z8 1)⟩,⟨Z750,(R Z4328 u91 91),Z750,Z750⟩,⟨Z1568,(R Z5018 u124 124),Z1568,Z1568⟩,⟨(R u46 Z2351 46),Z6034,(R u46 Z2351 46),(R u46 Z2351 46)⟩⟩,⟨⟨(R u68 Z172 68),Z3563,Z7248,(R u68 Z172 68)⟩,⟨(R u4 Z973 4),(R Z4658 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,Z5231,Z1789,Z1789⟩,⟨Z2605,Z6358,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z379 68),Z3823,Z7444,(R u68 Z379 68)⟩,⟨Z1137,(R (R (R Z4792 u14 14) u78 78) u112 112),Z1137,Z1137⟩,⟨Z2008,(R Z5499 u91 91),Z2008,Z2008⟩,⟨(R u117 Z2783 117),Z6752,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4047 u14 14) u78 78),Z7655,(R u68 Z592 68)⟩,⟨Z1335,(R (R Z4872 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2186,(R Z5740 u124 124),Z2186,Z2186⟩,⟨(R u57 Z2948 57),Z6914,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3376,Z7119,(R u65 Z26 65)⟩,⟨(R (R Z784 u14 14) u32 32),(R Z4410 u124 124),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1594,(R Z5055 u124 124),Z1594,Z1594⟩,⟨Z2409,Z6102,Z2409,Z2409⟩⟩,⟨⟨Z225,Z3596,Z7284,Z225⟩,⟨(R Z1018 u116 116),(R Z4722 u124 124),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5294 u112 112),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u52 Z2668 52),Z6438,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z440,Z3877,Z7476,Z440⟩,⟨Z1181,(R (R (R Z4809 u14 14) u78 78) u91 91),Z1181,Z1181⟩,⟨Z2030,Z5565,Z2030,Z2030⟩,⟨(R u117 Z2835 117),Z6788,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4096 u112 112),Z7707,(R Z646 u78 78)⟩,⟨Z1403,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1403,Z1403⟩,⟨Z2221,Z5794,Z2221,Z2221⟩,⟨(R u57 Z3002 57),Z6954,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3427,Z7176,(R u68 (R u65 Z65 65) 68)⟩,⟨Z887,Z4522,Z887,Z887⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5100 u91 91),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2441,Z6197,Z2441,Z2441⟩⟩,⟨⟨Z304,Z3675,Z7359,Z304⟩,⟨Z1079,(R (R Z4749 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u53 Z1885 53),Z5369,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2728 53),Z6570,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z514,(R (R (R Z3989 u14 14) u78 78) u91 91),Z7533,Z514⟩,⟨(R u96 Z1223 96),(R (R (R Z4838 u14 14) u78 78) u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5666 u102 102),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u128 Z2900 128),Z6834,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z715,Z4174,Z7776,Z715⟩,⟨Z1473,(R Z4914 u112 112),Z1473,Z1473⟩,⟨Z2240,Z5830,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6987,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3495,Z7209,(R u4 Z156 4)⟩,⟨Z917,Z4574,Z917,Z917⟩,⟨Z1736,(R Z5176 u112 112),Z1736,Z1736⟩,⟨Z2461,Z6282,Z2461,Z2461⟩⟩,⟨⟨(R u4 Z341 4),Z3741,Z7414,(R u4 Z341 4)⟩,⟨Z1119,(R (R Z4767 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u46 Z1942 46),(R (R Z5449 u91 91) u102 102),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2750 117),Z6677,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4022 u14 14) u78 78) u112 112),Z7594,(R u4 Z555 4)⟩,⟨Z1300,(R (R Z4855 u14 14) u78 78),Z1300,Z1300⟩,⟨(R u121 Z2126 121),(R Z5718 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2932 121),Z6888,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z734,Z4248,Z734,Z734⟩,⟨(R (R Z1524 u14 14) u32 32),Z4970,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R (R Z2293 u112 112) u124 124),Z5954,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3232 u64 64),Z7038,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3331,Z7084,(R u1 Z12 1)⟩,⟨Z754,(R Z4346 u91 91),Z754,Z754⟩,⟨Z1572,Z5023,Z1572,Z1572⟩,⟨(R u46 Z2359 46),Z6050,(R u46 Z2359 46),(R u46 Z2359 46)⟩⟩,⟨⟨(R u1 Z176 1),Z3575,Z7252,(R u1 Z176 1)⟩,⟨(R u4 Z982 4),Z4676,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1802,Z5260,Z1802,Z1802⟩,⟨(R Z2610 u116 116),Z6374,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3830,Z7450,(R u1 Z392 1)⟩,⟨Z1155,(R (R (R Z4796 u14 14) u78 78) u124 124),Z1155,Z1155⟩,⟨Z2012,(R Z5504 u91 91),Z2012,Z2012⟩,⟨(R Z2805 u102 102),Z6758,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z620 u14 14),Z4058,Z7673,(R Z620 u14 14)⟩,⟨Z1339,(R (R (R Z4876 u14 14) u78 78) u112 112),Z1339,Z1339⟩,⟨Z2193,Z5762,Z2193,Z2193⟩,⟨(R u57 Z2953 57),Z6927,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,Z7128,(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z4470 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1634 96),Z5072,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2413,Z6126,Z2413,Z2413⟩⟩,⟨⟨(R Z249 u14 14),Z3613,Z7301,(R Z249 u14 14)⟩,⟨(R u53 Z1038 53),(R (R Z4735 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5302,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u52 Z2673 52),Z6494,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R Z466 u14 14),Z3882,Z7506,(R Z466 u14 14)⟩,⟨(R Z1203 u32 32),(R (R (R Z4814 u14 14) u78 78) u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2035,(R Z5571 u112 112),Z2035,Z2035⟩,⟨(R u117 Z2845 117),Z6799,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4110 u124 124),Z7724,(R Z650 u78 78)⟩,⟨Z1418,(R (R Z4892 u14 14) u78 78),Z1418,Z1418⟩,⟨Z2225,Z5802,Z2225,Z2225⟩,⟨(R u57 Z3012 57),Z6965,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3443,Z7183,(R u4 (R u1 Z92 1) 4)⟩,⟨Z894,Z4532,Z894,Z894⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5111,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2445,Z6214,Z2445,Z2445⟩⟩,⟨⟨Z321,Z3684,Z7383,Z321⟩,⟨Z1093,(R (R Z4754 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u117 Z1914 117),Z5388,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2735 53),Z6590,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z523,(R (R Z3993 u14 14) u78 78),Z7552,Z523⟩,⟨Z1235,(R (R (R (R Z4842 u14 14) u78 78) u102 102) u112 112),Z1235,Z1235⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z5684 u102 102) u124 124),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z2914 57),Z6845,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z719,(R Z4194 u91 91),Z7788,Z719⟩,⟨Z1485,(R Z4934 u124 124),Z1485,Z1485⟩,⟨Z2245,(R Z5845 u112 112),Z2245,Z2245⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6996,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3503,Z7227,(R u68 Z160 68)⟩,⟨Z941,(R Z4594 u112 112),Z941,Z941⟩,⟨Z1746,Z5202,Z1746,Z1746⟩,⟨(R u46 Z2469 46),Z6302,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u4 Z351 4),Z3763,Z7424,(R u4 Z351 4)⟩,⟨Z1123,(R (R Z4776 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1982,(R Z5476 u91 91),Z1982,Z1982⟩,⟨(R u53 Z2754 53),Z6719,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4029 u14 14) u78 78),Z7618,(R u4 Z563 4)⟩,⟨Z1311,(R (R Z4859 u14 14) u78 78),Z1311,Z1311⟩,⟨(R u46 Z2147 46),Z5724,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2936 121),Z6898,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z738,Z4272,Z738,Z738⟩,⟨Z1531,(R Z4976 u124 124),Z1531,Z1531⟩,⟨(R u46 Z2302 46),Z5970,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3237,Z7047,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3351,Z7095,(R u1 Z17 1)⟩,⟨Z758,(R Z4364 u91 91),Z758,Z758⟩,⟨(R Z1577 u32 32),Z5030,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2401,Z6066,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z206 65),Z3582,Z7260,(R u65 Z206 65)⟩,⟨(R u52 (R u4 Z989 4) 52),Z4690,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1813,Z5268,Z1813,Z1813⟩,⟨Z2639,Z6406,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z421 65),Z3860,Z7456,(R u65 Z421 65)⟩,⟨Z1163,(R (R (R (R Z4801 u14 14) u78 78) u91 91) u102 102),Z1163,Z1163⟩,⟨Z2021,(R (R Z5525 u102 102) u112 112),Z2021,Z2021⟩,⟨(R u53 Z2810 53),Z6779,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z625,Z4066,Z7689,Z625⟩,⟨Z1349,(R (R (R Z4880 u14 14) u78 78) u124 124),Z1349,Z1349⟩,⟨Z2207,(R Z5769 u112 112),Z2207,Z2207⟩,⟨(R u121 Z2979 121),Z6935,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,Z7139,(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R Z4490 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1638 96),Z5078,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2417,Z6146,Z2417,Z2417⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3635,Z7323,(R (R Z276 u78 78) u102 102)⟩,⟨(R u117 Z1059 117),(R (R Z4740 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),(R Z5311 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u52 Z2679 52),Z6506,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R Z487 u78 78),Z3886,Z7513,(R Z487 u78 78)⟩,⟨Z1209,(R (R Z4818 u14 14) u78 78),Z1209,Z1209⟩,⟨Z2044,Z5582,Z2044,Z2044⟩,⟨Z2859,Z6812,Z2859,Z2859⟩⟩,⟨⟨Z707,Z4126,Z7738,Z707⟩,⟨(R u96 Z1432 96),(R (R Z4896 u14 14) u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2232,Z5812,Z2232,Z2232⟩,⟨(R u121 Z3036 121),Z6972,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3469,Z7191,(R u68 (R u65 Z118 65) 68)⟩,⟨Z901,Z4546,Z901,Z901⟩,⟨(R u65 Z1692 65),Z5148,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2449 u112 112),Z6238,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z329,Z3725,Z7400,Z329⟩,⟨Z1105,(R (R Z4759 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1928,(R Z5401 u112 112),Z1928,Z1928⟩,⟨(R u117 Z2740 117),Z6610,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z541,(R (R (R Z4004 u14 14) u78 78) u102 102),Z7572,Z541⟩,⟨(R u121 Z1268 121),(R (R (R (R Z4846 u14 14) u78 78) u102 102) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R (R Z5691 u102 102) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),Z6857,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z723,Z4214,Z7809,Z723⟩,⟨Z1497,(R Z4957 u91 91),Z1497,Z1497⟩,⟨Z2261,(R Z5854 u124 124),Z2261,Z2261⟩,⟨(R u46 Z3177 46),Z7006,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3534,Z7232,(R u68 Z164 68)⟩,⟨Z950,Z4616,Z950,Z950⟩,⟨Z1762,(R Z5214 u91 91),Z1762,Z1762⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6318,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),Z3786,Z7429,(R u68 Z365 68)⟩,⟨Z1127,(R (R (R Z4781 u14 14) u78 78) u124 124),Z1127,Z1127⟩,⟨Z1998,(R Z5484 u91 91),Z1998,Z1998⟩,⟨(R u53 Z2758 53),Z6728,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4037 u14 14) u78 78) u124 124),Z7635,(R u68 Z577 68)⟩,⟨Z1320,(R (R Z4863 u14 14) u78 78),Z1320,Z1320⟩,⟨Z2164,Z5731,Z2164,Z2164⟩,⟨(R u121 Z2940 121),Z6904,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z742,(R Z4286 u112 112),Z742,Z742⟩,⟨(R u96 Z1541 96),(R (R Z4995 u102 102) u112 112),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2336,Z5986,Z2336,Z2336⟩,⟨(R u128 Z3245 128),Z7061,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,Z7109,(R u65 Z22 65)⟩,⟨(R Z780 u14 14),Z4382,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u96 Z1587 96),(R Z5041 u112 112),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2405,Z6078,Z2405,Z2405⟩⟩,⟨⟨(R u65 Z213 65),Z3589,Z7273,(R u65 Z213 65)⟩,⟨(R u68 Z1004 68),Z4702,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1817,Z5283,Z1817,Z1817⟩,⟨(R Z2662 u116 116),Z6422,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3873,Z7463,(R u65 Z428 65)⟩,⟨Z1177,(R (R (R Z4805 u14 14) u78 78) u91 91),Z1177,Z1177⟩,⟨Z2026,Z5541,Z2026,Z2026⟩,⟨(R u53 Z2820 53),Z6784,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z640,Z4088,Z7699,Z640⟩,⟨Z1365,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1365,Z1365⟩,⟨Z2216,Z5781,Z2216,Z2216⟩,⟨(R Z2998 u124 124),Z6941,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3420,Z7158,(R u4 (R u1 Z39 1) 4)⟩,⟨Z859,(R (R Z4502 u102 102) u124 124),Z859,Z859⟩,⟨(R u96 Z1643 96),(R Z5085 u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2421,Z6178,Z2421,Z2421⟩⟩,⟨⟨Z289,Z3644,Z7347,Z289⟩,⟨(R u117 Z1067 117),(R (R Z4745 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1865 u116 116),(R Z5328 u102 102),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 Z2688 52),Z6538,(R u52 Z2688 52),(R u52 Z2688 52)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z3984 u14 14) u78 78),Z7522,(R Z492 u78 78)⟩,⟨(R u96 Z1216 96),(R (R Z4822 u14 14) u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2056,(R Z5657 u102 102),Z2056,Z2056⟩,⟨(R u128 Z2893 128),Z6824,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z711,(R Z4142 u102 102),Z7756,Z711⟩,⟨Z1469,(R (R Z4900 u14 14) u78 78),Z1469,Z1469⟩,⟨Z2236,(R Z5821 u112 112),Z2236,Z2236⟩,⟨(R u52 Z3067 52),Z6979,(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3488,Z7197,(R u4 Z152 4)⟩,⟨Z913,(R Z4562 u112 112),Z913,Z913⟩,⟨Z1706,Z5161,Z1706,Z1706⟩,⟨(R u46 Z2455 46),Z6262,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨Z334,Z3730,Z7406,Z334⟩,⟨Z1114,(R (R Z4763 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u46 Z1935 46),(R (R Z5424 u91 91) u112 112),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2744 117),Z6642,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z546,(R (R Z4012 u14 14) u78 78),Z7582,Z546⟩,⟨(R u121 Z1280 121),(R (R Z4851 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),(R Z5698 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2927 57),Z6875,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z729,Z4230,Z729,Z729⟩,⟨Z1505,(R (R Z4963 u91 91) u124 124),Z1505,Z1505⟩,⟨Z2272,Z5864,Z2272,Z2272⟩,⟨(R u128 Z3197 128),Z7022,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3546,Z7239,(R u68 Z168 68)⟩,⟨(R Z967 u91 91),Z4630,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1773,(R Z5218 u91 91),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6330,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z3795,Z7436,(R u68 Z372 68)⟩,⟨Z1132,(R (R Z4785 u14 14) u78 78),Z1132,Z1132⟩,⟨Z2003,(R (R Z5493 u91 91) u112 112),Z2003,Z2003⟩,⟨(R u53 Z2762 53),Z6740,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4042 u14 14) u78 78),Z7646,(R u68 Z586 68)⟩,⟨Z1328,(R (R Z4867 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2178,(R Z5736 u112 112),Z2178,Z2178⟩,⟨(R u121 Z2944 121),Z6908,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z746,Z4306,Z746,Z746⟩,⟨Z1564,Z5008,Z1564,Z1564⟩,⟨(R Z2346 u110 110),Z6002,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7070,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3321,Z7077,(R u1 Z9 1)⟩,⟨Z751,(R Z4330 u91 91),Z751,Z751⟩,⟨Z1569,Z5020,Z1569,Z1569⟩,⟨(R u46 Z2353 46),Z6038,(R u46 Z2353 46),(R u46 Z2353 46)⟩⟩,⟨⟨(R u68 Z173 68),Z3566,Z7249,(R u68 Z173 68)⟩,⟨(R u4 Z976 4),(R (R Z4662 u112 112) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1790,(R Z5232 u124 124),Z1790,Z1790⟩,⟨(R Z2607 u116 116),Z6362,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z384,Z3826,Z7446,Z384⟩,⟨Z1146,(R (R Z4793 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2009,(R (R Z5500 u91 91) u124 124),Z2009,Z2009⟩,⟨(R u117 Z2784 117),Z6753,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z599,(R (R Z4048 u14 14) u78 78),Z7657,Z599⟩,⟨Z1336,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1336,Z1336⟩,⟨(R Z2187 u110 110),Z5745,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2949 57),Z6917,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3378,Z7120,(R u65 Z27 65)⟩,⟨(R u96 Z790 96),Z4414,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1595,(R Z5058 u91 91),Z1595,Z1595⟩,⟨Z2410,Z6110,Z2410,Z2410⟩⟩,⟨⟨Z228,Z3599,Z7295,Z228⟩,⟨Z1023,(R Z4724 u124 124),Z1023,Z1023⟩,⟨(R u4 Z1831 4),(R Z5297 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u52 Z2669 52),Z6450,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R Z461 u14 14),Z3879,Z7480,(R Z461 u14 14)⟩,⟨Z1182,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z1182,Z1182⟩,⟨Z2031,(R Z5566 u112 112),Z2031,Z2031⟩,⟨(R u117 Z2836 117),Z6790,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z647 u78 78),Z4100,Z7712,(R Z647 u78 78)⟩,⟨Z1404,(R (R Z4889 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2222,(R Z5798 u112 112),Z2222,Z2222⟩,⟨(R u57 Z3003 57),Z6960,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3428,Z7178,(R u4 (R u1 Z89 1) 4)⟩,⟨Z888,Z4524,Z888,Z888⟩,⟨(R u96 Z1649 96),(R Z5101 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2442,Z6202,Z2442,Z2442⟩⟩,⟨⟨Z306,Z3680,Z7364,Z306⟩,⟨Z1087,(R (R Z4750 u14 14) u78 78),Z1087,Z1087⟩,⟨(R u117 Z1909 117),Z5371,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2729 53),Z6574,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z515,(R (R (R Z3990 u14 14) u78 78) u91 91),Z7534,Z515⟩,⟨(R u96 Z1226 96),(R (R (R Z4839 u14 14) u78 78) u102 102),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2079 u102 102),(R Z5667 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2901,Z6839,Z2901,Z2901⟩⟩,⟨⟨Z716,(R Z4178 u124 124),Z7779,Z716⟩,⟨Z1478,(R Z4918 u124 124),Z1478,Z1478⟩,⟨Z2241,(R Z5838 u112 112),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6989,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3498,Z7217,(R u4 Z157 4)⟩,⟨Z935,(R Z4578 u124 124),Z935,Z935⟩,⟨Z1738,(R Z5177 u112 112),Z1738,Z1738⟩,⟨Z2463,Z6284,Z2463,Z2463⟩⟩,⟨⟨(R u4 Z345 4),Z3756,Z7417,(R u4 Z345 4)⟩,⟨Z1120,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1120,Z1120⟩,⟨(R u46 Z1944 46),(R (R Z5450 u91 91) u102 102),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u117 Z2751 117),Z6678,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4024 u14 14) u78 78) u112 112),Z7599,(R u4 Z557 4)⟩,⟨Z1302,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1302,Z1302⟩,⟨(R u121 Z2128 121),Z5719,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2933 121),Z6889,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z735,(R Z4254 u91 91),Z735,Z735⟩,⟨(R u96 Z1527 96),(R Z4972 u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2294 u112 112) u124 124),Z5958,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R Z3233 u64 64),Z7042,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3337,Z7086,(R u1 Z13 1)⟩,⟨Z755,(R Z4354 u91 91),Z755,Z755⟩,⟨Z1573,Z5025,Z1573,Z1573⟩,⟨(R u46 Z2360 46),Z6054,(R u46 Z2360 46),(R u46 Z2360 46)⟩⟩,⟨⟨(R u1 Z180 1),Z3577,Z7254,(R u1 Z180 1)⟩,⟨(R u4 Z984 4),Z4678,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1803,(R Z5261 u112 112),Z1803,Z1803⟩,⟨Z2611,Z6377,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z398 1),Z3837,Z7453,(R u1 Z398 1)⟩,⟨Z1158,(R (R Z4797 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2013,(R (R Z5506 u91 91) u124 124),Z2013,Z2013⟩,⟨Z2806,Z6759,Z2806,Z2806⟩⟩,⟨⟨(R Z621 u14 14),Z4060,Z7675,(R Z621 u14 14)⟩,⟨Z1340,(R (R Z4877 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2194,(R Z5765 u124 124),Z2194,Z2194⟩,⟨(R u57 Z2955 57),Z6929,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3386,Z7131,(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z4474 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1635 96),(R Z5073 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2414,Z6130,Z2414,Z2414⟩⟩,⟨⟨(R Z250 u14 14),Z3620,Z7302,(R Z250 u14 14)⟩,⟨(R u117 Z1053 117),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z5303,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u52 Z2674 52),Z6498,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z469,Z3883,Z7507,Z469⟩,⟨Z1205,(R (R Z4815 u14 14) u78 78),Z1205,Z1205⟩,⟨Z2038,Z5572,Z2038,Z2038⟩,⟨(R u117 Z2846 117),Z6800,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z651,Z4114,Z7733,Z651⟩,⟨(R Z1419 u32 32),(R (R Z4893 u14 14) u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2226,Z5803,Z2226,Z2226⟩,⟨(R u57 Z3013 57),Z6966,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3445,Z7185,(R u68 (R u65 Z115 65) 68)⟩,⟨Z895,Z4538,Z895,Z895⟩,⟨(R u96 Z1653 96),Z5114,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2446,Z6222,Z2446,Z2446⟩⟩,⟨⟨Z322,Z3686,Z7385,Z322⟩,⟨Z1098,(R (R (R Z4756 u14 14) u78 78) u102 102),Z1098,Z1098⟩,⟨(R u117 Z1917 117),Z5393,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2736 53),Z6592,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z526,(R (R Z3994 u14 14) u78 78),Z7558,Z526⟩,⟨(R u57 Z1239 57),(R (R (R Z4843 u14 14) u78 78) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,(R Z5685 u102 102),Z2083,Z2083⟩,⟨(R u57 Z2916 57),Z6850,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z720,(R Z4196 u91 91),Z7797,Z720⟩,⟨Z1487,Z4946,Z1487,Z1487⟩,⟨Z2248,(R Z5848 u112 112),Z2248,Z2248⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6998,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3505,Z7228,(R u68 Z161 68)⟩,⟨Z942,(R Z4596 u112 112),Z942,Z942⟩,⟨Z1752,(R Z5205 u124 124),Z1752,Z1752⟩,⟨Z2472,Z6306,Z2472,Z2472⟩⟩,⟨⟨(R u4 Z352 4),Z3775,Z7425,(R u4 Z352 4)⟩,⟨Z1124,(R (R (R Z4777 u14 14) u78 78) u112 112),Z1124,Z1124⟩,⟨Z1984,(R Z5477 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2755 53),Z6721,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4032 u14 14) u78 78),Z7624,(R u4 Z564 4)⟩,⟨Z1312,(R (R Z4860 u14 14) u78 78),Z1312,Z1312⟩,⟨(R u46 Z2149 46),(R Z5725 u112 112),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2937 121),Z6901,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z739,Z4274,Z739,Z739⟩,⟨Z1533,Z4977,Z1533,Z1533⟩,⟨Z2308,Z5974,Z2308,Z2308⟩,⟨(R u128 Z3242 128),Z7048,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,Z7098,(R u1 Z18 1)⟩,⟨Z765,(R Z4366 u91 91),Z765,Z765⟩,⟨(R u96 Z1581 96),Z5034,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2402,Z6070,Z2402,Z2402⟩⟩,⟨⟨(R u65 Z207 65),Z3583,Z7262,(R u65 Z207 65)⟩,⟨(R u52 (R u4 Z990 4) 52),Z4692,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1814,(R Z5274 u124 124),Z1814,Z1814⟩,⟨Z2658,Z6410,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),Z3861,Z7458,(R u65 Z422 65)⟩,⟨Z1167,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1167,Z1167⟩,⟨Z2023,Z5534,Z2023,Z2023⟩,⟨(R u53 Z2817 53),Z6781,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z637,(R Z4074 u102 102),Z7691,Z637⟩,⟨Z1358,(R (R Z4881 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2210,(R Z5772 u112 112),Z2210,Z2210⟩,⟨(R u121 Z2980 121),Z6936,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3415,Z7140,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z849 65),(R Z4492 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5079,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2418,Z6158,Z2418,Z2418⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3637,Z7334,(R (R Z279 u78 78) u102 102)⟩,⟨(R u117 Z1062 117),(R (R Z4742 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),(R Z5313 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u52 Z2680 52),Z6509,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z3976 u14 14) u78 78),Z7514,(R Z488 u78 78)⟩,⟨(R u96 Z1210 96),(R (R (R Z4819 u14 14) u78 78) u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2046,(R Z5584 u124 124),Z2046,Z2046⟩,⟨Z2875,Z6818,Z2875,Z2875⟩⟩,⟨⟨Z708,Z4127,Z7748,Z708⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z4897 u14 14) u78 78),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2233,(R Z5814 u124 124),Z2233,Z2233⟩,⟨(R u121 Z3037 121),Z6973,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3470,Z7192,(R u4 Z144 4)⟩,⟨Z905,Z4548,Z905,Z905⟩,⟨(R u65 Z1694 65),Z5151,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2450 u112 112),Z6242,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨Z330,Z3726,Z7401,Z330⟩,⟨Z1107,(R (R Z4760 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u46 Z1929 46),(R Z5402 u112 112),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2741 117),Z6618,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4005 u14 14) u78 78),Z7575,(R Z543 u91 91)⟩,⟨(R u121 Z1270 121),(R (R (R Z4847 u14 14) u78 78) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),(R (R Z5692 u102 102) u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2921 57),Z6860,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z724,Z4218,Z7818,Z724⟩,⟨Z1498,(R (R Z4959 u91 91) u112 112),Z1498,Z1498⟩,⟨Z2264,Z5855,Z2264,Z2264⟩,⟨(R u46 Z3178 46),Z7010,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3540,Z7233,(R u68 Z165 68)⟩,⟨Z956,(R Z4622 u112 112),Z956,Z956⟩,⟨(R Z1763 u102 102),(R (R Z5215 u91 91) u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6322,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z3787,Z7431,(R u68 Z366 68)⟩,⟨Z1128,(R (R Z4782 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2000,(R Z5487 u91 91),Z2000,Z2000⟩,⟨(R u53 Z2759 53),Z6733,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4038 u14 14) u78 78) u124 124),Z7637,(R u68 Z580 68)⟩,⟨Z1322,(R (R Z4864 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2166,(R Z5732 u112 112),Z2166,Z2166⟩,⟨(R u121 Z2941 121),Z6905,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z743,Z4290,Z743,Z743⟩,⟨Z1544,Z5003,Z1544,Z1544⟩,⟨(R Z2342 u110 110),Z5990,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u128 Z3246 128),Z7062,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z7110,(R u65 Z23 65)⟩,⟨(R (R Z781 u14 14) u32 32),Z4385,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u96 Z1588 96),Z5042,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2406,Z6082,Z2406,Z2406⟩⟩,⟨⟨(R u65 Z214 65),Z3591,Z7275,(R u65 Z214 65)⟩,⟨(R u68 Z1008 68),Z4704,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,Z5288,Z1818,Z1818⟩,⟨(R Z2663 u116 116),Z6425,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3874,Z7468,(R u65 Z430 65)⟩,⟨Z1178,(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),Z1178,Z1178⟩,⟨Z2027,Z5555,Z2027,Z2027⟩,⟨(R u53 Z2821 53),Z6785,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z641,Z4090,Z7700,Z641⟩,⟨Z1367,(R (R (R Z4885 u14 14) u78 78) u112 112),Z1367,Z1367⟩,⟨Z2217,(R Z5783 u124 124),Z2217,Z2217⟩,⟨Z2999,Z6943,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3422,Z7160,(R u68 (R u65 Z62 65) 68)⟩,⟨Z864,(R (R Z4504 u102 102) u124 124),Z864,Z864⟩,⟨(R u96 Z1644 96),(R Z5088 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2438,Z6182,Z2438,Z2438⟩⟩,⟨⟨Z301,Z3647,Z7350,Z301⟩,⟨(R u117 Z1069 117),(R (R Z4746 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,(R Z5333 u112 112),Z1871,Z1871⟩,⟨(R u53 Z2721 53),Z6542,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z493,(R (R Z3986 u14 14) u78 78),Z7525,Z493⟩,⟨(R u96 Z1217 96),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2062,(R Z5658 u102 102),Z2062,Z2062⟩,⟨(R u128 Z2894 128),Z6826,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z712,Z4150,Z7760,Z712⟩,⟨Z1470,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1470,Z1470⟩,⟨Z2237,(R Z5822 u112 112),Z2237,Z2237⟩,⟨(R u52 Z3072 52),Z6982,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3489,Z7199,(R u4 Z153 4)⟩,⟨Z914,(R Z4564 u112 112),Z914,Z914⟩,⟨Z1712,(R Z5162 u124 124),Z1712,Z1712⟩,⟨(R u46 Z2456 46),Z6266,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u4 Z335 4),Z3735,Z7411,(R u4 Z335 4)⟩,⟨Z1115,(R (R Z4764 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1937,(R Z5427 u91 91),Z1937,Z1937⟩,⟨(R u117 Z2745 117),Z6654,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4018 u14 14) u78 78),Z7583,(R u4 Z548 4)⟩,⟨(R Z1282 u91 91),(R (R (R Z4852 u14 14) u78 78) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2121 121),(R (R Z5699 u102 102) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),Z6884,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z731,Z4238,Z731,Z731⟩,⟨Z1507,(R Z4964 u91 91),Z1507,Z1507⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z5866 u124 124),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R u128 Z3199 128),Z7024,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3547,Z7242,(R u68 Z169 68)⟩,⟨(R Z968 u91 91),Z4634,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1782,(R (R Z5219 u91 91) u124 124),Z1782,Z1782⟩,⟨Z2560,Z6340,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z373 68),Z3801,Z7438,(R u68 Z373 68)⟩,⟨Z1134,(R (R (R Z4787 u14 14) u78 78) u102 102),Z1134,Z1134⟩,⟨Z2004,(R Z5494 u91 91),Z2004,Z2004⟩,⟨(R u53 Z2763 53),Z6742,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4044 u14 14) u78 78),Z7647,(R u68 Z587 68)⟩,⟨Z1329,(R (R Z4868 u14 14) u78 78),Z1329,Z1329⟩,⟨(R Z2183 u110 110),(R Z5737 u112 112),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2945 121),Z6910,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z747,Z4308,Z747,Z747⟩,⟨Z1565,Z5010,Z1565,Z1565⟩,⟨Z2347,Z6006,Z2347,Z2347⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7071,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32612 ok32612)
