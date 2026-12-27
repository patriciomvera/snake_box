import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s26327 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918829990421299246) (lf 90117) (lf 90117)) (node (lf 8707709974640019669132) (lf 16643981398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192783) (lf 6936768482219049484300) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 1044957171152650288) (lf 974931) (lf 974931))) (node (node (lf 112709673787531) (lf 1008908577555300380) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337380) (lf 846754801915494414) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16644776136) (lf 990910674807488526) (lf 16644776136) (lf 16644776136)) (lf 2056411)) (node (node (lf 18143888236557) (lf 113261375242286) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548473) (lf 1022431475628900388) (lf 1548473) (lf 1548473)) (node (lf 107598678076773038304280612) (lf 6125039693076896153626) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359023)) (node (node (lf 15503581351) (lf 1008918473160163404) (lf 15503581351) (lf 15503581351)) (node (lf 15638143177) (lf 138003609075782) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 990906277968871456) (lf 2056431) (lf 2056431)) (lf 3375457))) (node (node (node (lf 106501) (lf 1008918475643289676) (lf 106501) (lf 106501)) (node (lf 96218744414351) (lf 126458870415456) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353743) (lf 122055186432012) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859795) (lf 936852081955291196) (lf 1859795) (lf 1859795))) (node (node (lf 13892968591) (lf 136347495596060) (lf 13892968591) (lf 13892968591)) (node (lf 1466535) (lf 1022420479438716948) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029609626) (lf 6493974571253223391252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2040033)) (node (node (lf 1826971) (lf 139649654702126) (lf 1826971) (lf 1826971)) (node (lf 8338874188302428700867) (lf 1022418282294476848) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 7969822186842263846938) (lf 131407143297191) (lf 131407143297191)) (lf 3359035)) (node (node (lf 15637749927) (lf 13825114190) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 127558584352872) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 846766894060372004) (lf 16175177957) (lf 16175177957)) (lf 3342697))) (node (node (node (lf 598033) (lf 14630469639) (lf 598033) (lf 598033)) (node (lf 11879702701) (lf 136354877866086) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 7674512145478718750734) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 1044949469739221054) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 15435874332) (lf 10805715085) (lf 10805715085)) (node (lf 16711622837) (lf 137999044558874) (lf 16711622837) (lf 16711622837)) (node (lf 17114587355) (lf 747678906165018644) (lf 17114587355) (lf 17114587355)) (lf 3195149)) (node (node (lf 3422855203) (lf 9150611980239078457396) (lf 3422855203) (lf 3422855203)) (node (lf 1630279) (lf 1022435875017654328) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 6789140497428692369440) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342661)) (node (node (lf 12550791339) (lf 126450683002964) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 7674512144379207122956) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449731119) (lf 828753595062485030) (lf 7449731119) (lf 7449731119)) (lf 3473779))) (node (node (node (lf 10403029131) (lf 16644087928) (lf 10403029131) (lf 10403029131)) (node (lf 3959840787) (lf 1022420478901846028) (lf 3959840787) (lf 3959840787)) (node (lf 1540295949653041222) (lf 7969741115451901263886) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 13872496543863466033208) (lf 1044956073788506192) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12080816260) (lf 1116987273641639980) (lf 12080816260) (lf 12080816260)) (node (lf 9224218816401005428890) (lf 1022424878290599968) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305041) (lf 999902481301864468) (lf 15101305041) (lf 15101305041)) (lf 3211553)) (node (node (lf 125906229469349) (lf 1008908577555529786) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028807) (lf 1044938474623098940) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052578913616040) (lf 7969822190140798730272) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424597)) (node (node (lf 97318390292621) (lf 1144040757645852756) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858267791) (lf 6125039685380314759180) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488242360368) (lf 846773491130138672) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3441023)))) (node (node (node (node (lf 548871) (lf 11678031918) (lf 548871) (lf 548871)) (node (lf 34637904994343) (lf 123159932829786) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418129) (lf 6936804511016068513804) (lf 62127843418129) (lf 62127843418129)) (node (lf 679987) (lf 999902483717783608) (lf 679987) (lf 679987))) (node (node (lf 918813498284261508) (lf 1080976068271767580) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447589) (lf 1022431474152505358) (lf 103916265447589) (lf 103916265447589)) (node (lf 1558312547387064394) (lf 6125012668180596998164) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 14093884496544902529086)) (node (node (lf 33537051025421) (lf 1116988373153251374) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416589985) (lf 1044959919126413348) (lf 12416589985) (lf 12416589985)) (node (lf 128108474179749) (lf 720660606935629850) (lf 128108474179749) (lf 128108474179749)) (lf 3244337)) (node (node (lf 3288670247) (lf 1117004865827684428) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 138003474939984) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 8560262115688654241824) (lf 1859755) (lf 1859755)) (lf 3514795))) (node (node (node (lf 1155205) (lf 13690830855) (lf 1155205) (lf 1155205)) (node (lf 8781442908838841073806) (lf 9372063005305799114848) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178579145) (lf 990906276626694156) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007157) (lf 990906279847919676) (lf 2007157) (lf 2007157))) (node (node (lf 2214731791) (lf 139646433148956) (lf 2214731791) (lf 2214731791)) (node (lf 66524279119913) (lf 1022431474555158548) (lf 66524279119913) (lf 66524279119913)) (node (lf 123160135155916) (lf 7305631310497920057364) (lf 123160135155916) (lf 123160135155916)) (lf 3195139)) (node (node (lf 1318945) (lf 112162266251316) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 936845486160740400) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 936833390257618970) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506491)) (node (node (lf 12416589993) (lf 8855446074954330406990) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 6493893502061884063756) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 936838887815757860) (lf 15906676909) (lf 15906676909)) (lf 3506539))) (node (node (node (lf 1187973) (lf 15033475168) (lf 1187973) (lf 1187973)) (node (lf 11879702673) (lf 139654083887216) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369477) (lf 6125012664882062114830) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800663) (lf 14899970110) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027071633) (lf 1144050653250650140) (lf 14027071633) (lf 14027071633)) (node (lf 34638710399003) (lf 124809334964250) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287299617) (lf 7969786154746709934100) (lf 53332287299617) (lf 53332287299617)) (lf 3211535)) (node (node (lf 11476983971) (lf 131953475846196) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 882808887701962812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803303) (lf 999890387479085088) (lf 136905372803303) (lf 136905372803303)) (lf 3375437)) (node (node (lf 6862972516324592599178) (lf 14630469716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8117504253868195217548) (lf 8559955859918876213260) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 120957419634726) (lf 17114718439) (lf 17114718439)) (lf 3375481))) (node (node (node (lf 11476787339) (lf 17046683655) (lf 11476787339) (lf 11476787339)) (node (lf 1532083) (lf 1022435872064864268) (lf 1532083) (lf 1532083)) (node (lf 66526426882133) (lf 990888684574605326) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114409) (lf 127558248792168) (lf 16712114409) (lf 16712114409))) (node (node (lf 3825475609) (lf 123156845821996) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504349) (lf 124809335013408) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101206689) (lf 120956211675156) (lf 15101206689) (lf 15101206689)) (lf 3195173)) (node (node (lf 8412526037914533249156) (lf 123157785346106) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 118753900298302) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 990895282852429856) (lf 909387) (lf 909387)) (lf 3408215)) (node (node (lf 103915728511141) (lf 16643981396) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609439662223) (lf 720652910354235404) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177961) (lf 122057602351152) (lf 16175177961) (lf 16175177961)) (lf 1089543)))) (node (node (node (node (lf 1138821) (lf 12080021511) (lf 1138821) (lf 1138821)) (node (lf 34637770711055) (lf 131956025983066) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461298454544) (lf 999900281741705228) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007267) (lf 999907981276004408) (lf 2007267) (lf 2007267))) (node (node (lf 1171471) (lf 1026933971449659420) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 1044959917650018318) (lf 134702859460773) (lf 134702859460773)) (node (lf 122610379350227) (lf 693635710636474388) (lf 122610379350227) (lf 122610379350227)) (lf 17114783967)) (node (node (lf 33537050976269) (lf 119858445107246) (lf 33537050976269) (lf 33537050976269)) (node (lf 103366442483872) (lf 1022420480646676518) (lf 103366442483872) (lf 103366442483872)) (node (lf 9003056068993060733092) (lf 999887088541499418) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424565)) (node (node (lf 3825541157) (lf 123158993305676) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 138003475005528) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 6789194542823244169252) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457381))) (node (node (node (lf 122887) (lf 688133) (lf 122887) (lf 122887)) (node (lf 1450033) (lf 9371981942711529554020) (lf 1450033) (lf 1450033)) (node (lf 8265082710607389065360) (lf 8560262104693537964044) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852564565) (lf 122060556173372) (lf 7852564565) (lf 7852564565))) (node (node (lf 3288473613) (lf 15033171996) (lf 3288473613) (lf 3288473613)) (node (lf 1405189058262794264) (lf 138003474448404) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14832845004) (lf 999887088138846228) (lf 14832845004) (lf 14832845004)) (lf 3383707)) (node (node (lf 10625756950164750401552) (lf 12080283700) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 112713432342723) (lf 124809335144496) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273498665) (lf 999907979262738458) (lf 57731273498665) (lf 57731273498665)) (lf 3309887)) (node (node (lf 3154485291) (lf 9150621001731984375886) (lf 3154485291) (lf 3154485291)) (node (lf 12249124496039062568972) (lf 5682263784414951669772) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523751535) (lf 999913477492047908) (lf 8523751535) (lf 8523751535)) (lf 3441009))) (node (node (node (lf 1646737) (lf 15301910628) (lf 1646737) (lf 1646737)) (node (lf 11879686289) (lf 1022398488668962828) (lf 11879686289) (lf 11879686289)) (node (lf 12544308436063486623764) (lf 6493974567954688507918) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783975) (lf 8560262135479863541828) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422773267) (lf 98967589650476) (lf 3422773267) (lf 3422773267)) (node (lf 94905178124558541550665770) (lf 1044959918455324698) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520556703776) (lf 7969822183543728963604) (lf 193520556703776) (lf 193520556703776)) (lf 3195157)) (node (node (lf 88253503491431971867082756) (lf 8265060181606887161914) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035941177416278210) (lf 1022431477239513148) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 132506789388489) (lf 7305703374689027883040) (lf 132506789388489) (lf 132506789388489)) (lf 3490125)) (node (node (lf 26941055082509) (lf 1035953265466703956) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 6789095450437302304780) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 999913477626265638) (lf 17114718383) (lf 17114718383)) (lf 3473785))) (node (node (node (lf 7453250302387237781643) (lf 1144008871808172060) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 1044959917515800588) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332287332425) (lf 990895281644470286) (lf 53332287332425) (lf 53332287332425)) (lf 16712016057)) (node (node (lf 50031738724379) (lf 136350985551916) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 1044959918857977888) (lf 12685107381) (lf 12685107381)) (node (lf 811075) (lf 7969930269934786052116) (lf 811075) (lf 811075)) (lf 3211559)) (node (node (lf 10846892702916925472774) (lf 136351925076026) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027399367) (lf 1022431477776384068) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 972865486348337184) (lf 614443) (lf 614443)) (lf 3277145)) (node (node (lf 130304007577741) (lf 1035951066443415638) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781587041621250719886) (lf 999887087601975308) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175145137) (lf 7969930285327948841008) (lf 16175145137) (lf 16175145137)) (lf 136347495137287)))) (node (node (node (node (lf 1597579) (lf 12482723845) (lf 1597579) (lf 1597579)) (node (lf 97318524510375) (lf 8486529217773582450784) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178595533) (lf 999902480764993548) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023651) (lf 8560262128882793775160) (lf 2023651) (lf 2023651))) (node (node (lf 11745239183) (lf 13825064988) (lf 11745239183) (lf 11745239183)) (node (lf 9002839869819446395028) (lf 1022408384810631188) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245066907) (lf 999883789603913748) (lf 122610245066907) (lf 122610245066907)) (lf 2089201)) (node (node (lf 14966595739) (lf 126455514972206) (lf 14966595739) (lf 14966595739)) (node (lf 14161584323) (lf 1022435873809694758) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 999890387076431898) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227961)) (node (node (lf 7046897705) (lf 9372026965513663807564) (lf 7046897705) (lf 7046897705)) (node (lf 14698537163) (lf 15235530972) (lf 14698537163) (lf 14698537163)) (node (lf 7584194605) (lf 828752495550857252) (lf 7584194605) (lf 7584194605)) (lf 3424615))) (node (node (node (lf 204807) (lf 1089622) (lf 204807) (lf 204807)) (node (lf 91882494582086001678942224) (lf 9372063007504822370404) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8855446076609772716176) (lf 5903624714399380570126) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712114357) (lf 1044942872669356094) (lf 16712114357) (lf 16712114357))) (node (node (lf 5436219409) (lf 1117018059967332380) (lf 5436219409) (lf 5436219409)) (node (lf 1515689) (lf 1022407285701640218) (lf 1515689) (lf 1515689)) (node (lf 15101321435) (lf 738671706910261268) (lf 15101321435) (lf 15101321435)) (lf 3260681)) (node (node (lf 1319057) (lf 12080300084) (lf 1319057) (lf 1319057)) (node (lf 8412634141899923931268) (lf 1022420481854636088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738601) (lf 8560262112390119358490) (lf 66527500738601) (lf 66527500738601)) (lf 3195205)) (node (node (lf 11611234467) (lf 136353267253326) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 6789068428839538032652) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 6789194543922755797030) (lf 7449927759) (lf 7449927759)) (lf 3539313))) (node (node (node (lf 1006739467) (lf 16107044869) (lf 1006739467) (lf 1006739467)) (node (lf 16174686353) (lf 1022408384273760268) (lf 16174686353) (lf 16174686353)) (node (lf 48934106587207) (lf 999887087736193038) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440164409) (lf 122060556255302) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 83417800140907063963435012) (lf 113261241024556) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124557991190806554) (lf 1022418281220735008) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025179345) (lf 846758097967349780) (lf 123710025179345) (lf 123710025179345)) (lf 3326229)) (node (node (lf 125905692565667) (lf 8855364999165921312826) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 124809335242812) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063144) (lf 999895885037305888) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260753)) (node (node (lf 90673421184014633310388236) (lf 1144039658134208596) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12322920481182758551566) (lf 7969687071156861091852) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129454063665) (lf 828759092620623920) (lf 62129454063665) (lf 62129454063665)) (lf 3416479))) (node (node (node (lf 80999653353768227677749252) (lf 1026919677798285340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538930286613) (lf 1022407284896333838) (lf 33538930286613) (lf 33538930286613)) (node (lf 103971162662587912732344344) (lf 990900779202691086) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1040507)) (node (node (lf 14698373275) (lf 9371756733043346669614) (lf 14698373275) (lf 14698373275)) (node (lf 69823216705583) (lf 846766896543399972) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 8560262109091584475156) (lf 1859779) (lf 1859779)) (lf 3391789)) (node (node (lf 11745435815) (lf 8855365009061525962828) (lf 11745435815) (lf 11745435815)) (node (lf 14564270277) (lf 1044959921273897028) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 990899680899006496) (lf 2056429) (lf 2056429)) (lf 3473755)) (node (node (lf 6936768500368374268044) (lf 15301640278) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 7969732107153134878732) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 990910677089189936) (lf 974965) (lf 974965)) (lf 918828890909671468))))) (node (node (node (node (node (lf 90119) (lf 1008901980485435399) (lf 90119) (lf 90119)) (node (lf 8707709976289488437388) (lf 1144050653250650198) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434513) (lf 7674638245168773726220) (lf 62127843434513) (lf 62127843434513)) (node (lf 974899) (lf 846777889176649784) (lf 974899) (lf 974899))) (node (node (lf 112711552835723) (lf 12482723868) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 1022420479036063758) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136354476007624) (lf 999917874062229518) (lf 136354476007624) (lf 136354476007624)) (lf 2056379)) (node (node (lf 33537319477275) (lf 9371873826633658515502) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685025441) (lf 936838890701586468) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076771388835266596) (lf 6493974574551758274586) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440943)) (node (node (lf 1035923583082487970) (lf 1117004865827668044) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1663051) (lf 1044959921408114758) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 999913477223612448) (lf 1958091) (lf 1958091)) (lf 3408225))) (node (node (node (lf 172037) (lf 1026932874152804428) (lf 172037) (lf 172037)) (node (lf 131403384938639) (lf 131956428636256) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085573265) (lf 1044912086343729164) (lf 123709085573265) (lf 123709085573265)) (node (lf 1859763) (lf 972880879511126076) (lf 1859763) (lf 1859763))) (node (node (lf 927837190414786698) (lf 688156) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 2023591) (lf 81370504740884) (lf 2023591) (lf 2023591)) (node (lf 9224362949183415074970) (lf 6789122476433113088020) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1974497)) (node (node (lf 14966546575) (lf 837768492375031860) (lf 14966546575) (lf 14966546575)) (node (lf 1613893) (lf 846773493613166640) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 990893083426488346) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391803)) (node (node (lf 11879653541) (lf 1080977167783477326) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921925) (lf 5460875833932270125068) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177933) (lf 7674692301558441803812) (lf 16175177933) (lf 16175177933)) (lf 3359083))) (node (node (node (lf 335897) (lf 1080987064797626464) (lf 335897) (lf 335897)) (node (lf 97318524526737) (lf 9372063008604333998182) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107586627) (lf 990873291411587086) (lf 6107586627) (lf 6107586627)) (node (lf 8121147495) (lf 120960775290942) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 1117024657037197340) (lf 11879456909) (lf 11879456909)) (node (lf 16711622825) (lf 1022424877887946778) (lf 16711622825) (lf 16711622825)) (node (lf 17114587343) (lf 6789194534027151147028) (lf 17114587343) (lf 17114587343)) (lf 3244301)) (node (node (lf 11208532131) (lf 9150620987438333214772) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 124809335210040) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205353373736) (lf 6936714450018637217824) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162439)) (node (node (lf 11745452171) (lf 136347495612500) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 7969660049559096819724) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 999900283486535718) (lf 16175194343) (lf 16175194343)) (lf 3506547))) (node (node (node (lf 11476770955) (lf 1144050653250650119) (lf 11476770955) (lf 11476770955)) (node (lf 1482931) (lf 1022424876948422668) (lf 1482931) (lf 1482931)) (node (lf 1540295949585891398) (lf 990883187016384526) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16712130793) (lf 122060556402776) (lf 16712130793) (lf 16712130793))) (node (node (lf 2214797333) (lf 11543429164) (lf 2214797333) (lf 2214797333)) (node (lf 1126002723126591642) (lf 1022425977802244128) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101304993) (lf 8560136008302017871892) (lf 15101304993) (lf 15101304993)) (lf 3244321)) (node (node (lf 125906229502117) (lf 12482953274) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 1044959920737026108) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 990893083829141536) (lf 893003) (lf 893003)) (lf 3473749)) (node (node (lf 103915460059301) (lf 1117024657037197396) (lf 103915460059301) (lf 103915460059301)) (node (lf 131406606508239) (lf 6493974566855176880140) (lf 131406606508239) (lf 131406606508239)) (node (lf 16175194345) (lf 999902483180912688) (lf 16175194345) (lf 16175194345)) (lf 3473791)))) (node (node (node (node (lf 155659) (lf 11677319175) (lf 155659) (lf 155659)) (node (lf 26941189316623) (lf 125358956118106) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192721) (lf 828739301411323916) (lf 62128917192721) (lf 62128917192721)) (node (lf 111830139851395718072385586) (lf 972878680487870520) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7527046280383705464964) (lf 1117004865827602460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103916265447573) (lf 1022435872199081998) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558312547387064346) (lf 6493947549655459119124) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 1720444884832141374)) (node (node (lf 18143888187405) (lf 11677630510) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515697) (lf 1022413883576811558) (lf 1515697) (lf 1515697)) (node (lf 9003074085041039229124) (lf 7674566195271317061658) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260721)) (node (node (lf 3825541159) (lf 13690912844) (lf 3825541159) (lf 3825541159)) (node (lf 6107521091) (lf 124809469624400) (lf 6107521091) (lf 6107521091)) (node (lf 2056395) (lf 122060555943968) (lf 2056395) (lf 2056395)) (lf 3375461))) (node (node (node (lf 1220741) (lf 13825064965) (lf 1220741) (lf 1220741)) (node (lf 1071953480082866318) (lf 139653010145376) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 123709085556881) (lf 999913475881435148) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121131109) (lf 999913479102660668) (lf 8121131109) (lf 8121131109))) (node (node (lf 3288473615) (lf 14630469660) (lf 3288473615) (lf 3288473615)) (node (lf 66524279119897) (lf 1022435872601735188) (lf 66524279119897) (lf 66524279119897)) (node (lf 123160135155916) (lf 7674566191972782178324) (lf 123160135155916) (lf 123160135155916)) (lf 3416479)) (node (node (lf 53328528777241) (lf 113261777895476) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926090784102505085681668) (lf 1022431476434206768) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 972862187813453850) (lf 1908841) (lf 1908841)) (lf 3522875)) (node (node (lf 15637815465) (lf 123159127523406) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531386436) (lf 639588117061419020) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906480301) (lf 999906880422182948) (lf 15906480301) (lf 15906480301)) (lf 3285391))) (node (node (node (lf 1384581) (lf 15033171975) (lf 1384581) (lf 1384581)) (node (lf 16174686383) (lf 139654620758136) (lf 16174686383) (lf 16174686383)) (node (lf 48933972254741) (lf 693632412101591054) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 127558247841854) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 17046683676) (lf 14027202705) (lf 14027202705)) (node (lf 33539064487963) (lf 138003474497562) (lf 33539064487963) (lf 33539064487963)) (node (lf 193520556769360) (lf 990888684977258516) (lf 193520556769360) (lf 193520556769360)) (lf 3244303)) (node (node (lf 8338730055520019054755) (lf 136351522422836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 1022424880169648188) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915977) (lf 6936768493214165762080) (lf 136904835915977) (lf 136904835915977)) (lf 3391821)) (node (node (lf 1417261) (lf 1026943867054456916) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 5903651734897633214476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 122056931262502) (lf 16040911055) (lf 16040911055)) (lf 3408249))) (node (node (node (lf 13624270987) (lf 810742494416699420) (lf 13624270987) (lf 13624270987)) (node (lf 1466531) (lf 124809334849548) (lf 1466531) (lf 1466531)) (node (lf 48934106603545) (lf 999895883829346318) (lf 48934106603545) (lf 48934106603545)) (lf 16712114393)) (node (node (lf 5972959257) (lf 125355869110316) (lf 5972959257) (lf 5972959257)) (node (lf 33539064438813) (lf 138003474546720) (lf 33539064438813) (lf 33539064438813)) (node (lf 8302034753247350751392) (lf 1044916484390240276) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3260709)) (node (node (lf 8412526040113556504708) (lf 125356808634426) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 124809065988158) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 999902482107170848) (lf 909355) (lf 909355)) (lf 3424599)) (node (node (lf 97318390243469) (lf 1144050653250650196) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 7674566187574735667212) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177937) (lf 7969876242132420296752) (lf 16175177937) (lf 16175177937)) (lf 94560953008135)))) (node (node (node (node (lf 1335429) (lf 1144013270325116980) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 9372026973210245202010) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461164236816) (lf 846753699920838668) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007251) (lf 999913478834225208) (lf 2007251) (lf 2007251))) (node (node (lf 9961448974183116652550) (lf 1035941170838618140) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 1022401787740766228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610379350219) (lf 7674539170375017906196) (lf 122610379350219) (lf 122610379350219)) (lf 17114718431)) (node (node (lf 10478020865789331144716) (lf 8855446057362144362542) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4765294659) (lf 1022424878693253158) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 8560009910810986151962) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473717)) (node (node (lf 7046766629) (lf 125358016593996) (lf 7046766629) (lf 7046766629)) (node (lf 14698520779) (lf 124809469689944) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 6936768495413189017636) (lf 1941613) (lf 1941613)) (lf 3506533))) (node (node (node (lf 319495) (lf 1089620) (lf 319495) (lf 319495)) (node (lf 62125695688749) (lf 131956697071716) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855378520966094717072) (lf 122060555780108) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7852564533) (lf 1044956072446328892) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957261) (lf 1144037459110920220) (lf 5435957261) (lf 5435957261)) (node (lf 11511308765289616048152) (lf 124809469132820) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15034196172) (lf 8560009907512451268628) (lf 15034196172) (lf 15034196172)) (lf 3178761)) (node (node (lf 1297089471455658008) (lf 1144013269855010868) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 125907840311491) (lf 138003474677808) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 990906277566218266) (lf 66528037642343) (lf 66528037642343)) (lf 3350935)) (node (node (lf 3959791659) (lf 126457662455886) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531337228) (lf 5903624713299868942348) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584211023) (lf 999917875538624548) (lf 7584211023) (lf 7584211023)) (lf 3457393))) (node (node (node (lf 1646761) (lf 15301640199) (lf 1646761) (lf 1646761)) (node (lf 16174686381) (lf 1022401787203895308) (lf 16174686381) (lf 16174686381)) (node (lf 102762974708232082422267924) (lf 6789122473134578204686) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2089207) (lf 122060556238916) (lf 2089207) (lf 2089207))) (node (node (lf 1220629) (lf 837764094462738476) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1022407286104293408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212121) (lf 990893083023835156) (lf 123710025212121) (lf 123710025212121)) (lf 3227925)) (node (node (lf 88255274378863047984037892) (lf 8855355991966666555450) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126457260597442) (lf 972880880249536572) (lf 126457260597442) (lf 126457260597442)) (node (lf 136904835899593) (lf 7674638256163890004000) (lf 136904835899593) (lf 136904835899593)) (lf 3359055)) (node (node (lf 33538393350157) (lf 1080989262411497556) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 6936669403027247153164) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 999917875672842278) (lf 16040714415) (lf 16040714415)) (lf 3506553))) (node (node (node (lf 1155085) (lf 1080959575597105180) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 1022398488803180558) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769429) (lf 999902480899211278) (lf 66526963769429) (lf 66526963769429)) (lf 16711884985)) (node (node (lf 10404224881745549475850) (lf 139649520484396) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685107373) (lf 1022408385884373028) (lf 12685107373) (lf 12685107373)) (node (lf 811043) (lf 990906277163565076) (lf 811043) (lf 811043)) (lf 3309863)) (node (node (lf 10847144904496058220550) (lf 139650460008506) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270279) (lf 1022435875822960708) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 120957016981536) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359067)) (node (node (lf 103915460010125) (lf 1080987063388209238) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297806) (lf 8560009903114404757516) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132506789224625) (lf 990906279042613296) (lf 132506789224625) (lf 132506789224625)) (lf 229381)))) (node (node (node (node (lf 1597603) (lf 12483338298) (lf 1597603) (lf 1597603)) (node (lf 97318524510351) (lf 8855464099248444571744) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858316945) (lf 8560136003903971360780) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023635) (lf 122060556140600) (lf 2023635) (lf 2023635))) (node (node (lf 13892722831) (lf 5772050460) (lf 13892722831) (lf 13892722831)) (node (lf 9002857884217955877012) (lf 1022413882368851988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245001371) (lf 8559982885914686996500) (lf 122610245001371) (lf 122610245001371)) (lf 2089185)) (node (node (lf 1319055) (lf 9150666020136072118318) (lf 1319055) (lf 1319055)) (node (lf 13624729795) (lf 124809335062566) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 7969786158045244817434) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277113)) (node (node (lf 11342766245) (lf 136353133035596) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 16846143708) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 7674674287159932289060) (lf 7315693645) (lf 7315693645)) (lf 3457383))) (node (node (node (lf 335879) (lf 704519) (lf 335879) (lf 335879)) (node (lf 11216124826914795126800) (lf 139653278580836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 6124985643284297842702) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 122059078811710) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956877) (lf 15301640220) (lf 9731956877) (lf 9731956877)) (node (lf 2039993) (lf 1022413882771505178) (lf 2039993) (lf 2039993)) (node (lf 15101321423) (lf 7674584206371291693076) (lf 15101321423) (lf 15101321423)) (lf 3293449)) (node (node (lf 1843361) (lf 1144013269855027252) (lf 1843361) (lf 1843361)) (node (lf 1026930679425286276) (lf 1022424879901212728) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 122060555894810) (lf 66528037642313) (lf 66528037642313)) (lf 3227973)) (node (node (lf 12550774955) (lf 139651802185806) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 6936642381429482881036) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 990888686185218086) (lf 7449927727) (lf 7449927727)) (lf 3359091))) (node (node (node (lf 1812045835) (lf 16107217008) (lf 1812045835) (lf 1812045835)) (node (lf 8855234388183685070992) (lf 1022413881831981068) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12618104419557713788998) (lf 7674584203072756809742) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66527500640313) (lf 999917878491414608) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83418980732527781374738436) (lf 94563772039212) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1126003273486450858) (lf 846764697520144416) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709890961617) (lf 7674692292762348781588) (lf 123709890961617) (lf 123709890961617)) (lf 3162395)) (node (node (lf 125906229436579) (lf 113262180548666) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 138003474776124) (lf 4899528773) (lf 4899528773)) (node (lf 8855486620552901755048) (lf 6936804522011184791584) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342673)) (node (node (lf 90673421238059478307651596) (lf 1080990361923141716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920481182758518798) (lf 990876589812301836) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13577312605488510992464) (lf 990893084902883376) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3359103))) (node (node (node (lf 81000833945388945089052676) (lf 1035926877187244060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 1022408384407977998) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048137830297449857048) (lf 999907978457432078) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 1007707)) (node (node (lf 120409073868939) (lf 102266258800686) (lf 120409073868939) (lf 120409073868939)) (node (lf 174830805049390) (lf 1022420480512458788) (lf 174830805049390) (lf 174830805049390)) (node (lf 1859747) (lf 122060555845652) (lf 1859747) (lf 1859747)) (lf 3440941)) (node (node (lf 15503532199) (lf 9150512914241415659596) (lf 15503532199) (lf 15503532199)) (node (lf 15638012101) (lf 1022431477910601798) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 999906880153747488) (lf 1941707) (lf 1941707)) (lf 3490139)) (node (node (lf 8707709976289488486564) (lf 15435874390) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 747674508118507532) (lf 53331750412365) (lf 53331750412365)) (node (lf 958547) (lf 999917876343930928) (lf 958547) (lf 958547)) (lf 11543814188))))) (node (node (node (node (node (lf 155655) (lf 1116988373152940039) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 17046683734) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 990888684440387596) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 7674692312553558081592) (lf 811091) (lf 811091))) (node (node (lf 112711552868493) (lf 927853678659469340) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025196665124454420) (lf 1022424877082640398) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136354476007624) (lf 122060555796494) (lf 136354476007624) (lf 136354476007624)) (lf 2089087)) (node (node (lf 15944730714125) (lf 95663283666990) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548465) (lf 1022435873675477028) (lf 1548465) (lf 1548465)) (node (lf 130307766132901) (lf 6789122479731647971354) (lf 130307766132901) (lf 130307766132901)) (lf 3457327)) (node (node (lf 1384489) (lf 13690896460) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 1022435876628267088) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 990910676015448096) (lf 1958059) (lf 1958059)) (lf 3440993))) (node (node (node (lf 303109) (lf 13690830853) (lf 303109) (lf 303109)) (node (lf 792729753094504590) (lf 9372026976508780085344) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 132505178595473) (lf 999906878811570188) (lf 132505178595473) (lf 132505178595473)) (node (lf 1728691) (lf 120958896029756) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 136347495612444) (lf 1187857) (lf 1187857)) (node (lf 135252279705766) (lf 1022424877485293588) (lf 135252279705766) (lf 135252279705766)) (node (lf 9224371956382669815962) (lf 6936696429023057936404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139654621692128)) (node (node (lf 1826959) (lf 837768492509249588) (lf 1826959) (lf 1826959)) (node (lf 55531042021443) (lf 882802290632196144) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394278) (lf 999900282681229338) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440955)) (node (node (lf 12416524453) (lf 13825130574) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921869) (lf 5903597691702104670220) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 7969840206738331500580) (lf 16175177901) (lf 16175177901)) (lf 3391851))) (node (node (node (lf 598057) (lf 1080987063388209159) (lf 598057) (lf 598057)) (node (lf 132503030849709) (lf 139653412798566) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 999880490666328078) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 122060286918718) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 16107044892) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 1022431474957811738) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479630) (lf 6936768486617095995412) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3293453)) (node (node (lf 11476967587) (lf 126455917625396) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1044959920468590648) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404901) (lf 7969732118148251156512) (lf 132506789404901) (lf 132506789404901)) (lf 3211591)) (node (node (lf 12550758563) (lf 704596) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 990873291277369356) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194319) (lf 8560118003799113007142) (lf 16175194319) (lf 16175194319)) (lf 3539315))) (node (node (node (lf 13624254603) (lf 17046683653) (lf 13624254603) (lf 13624254603)) (node (lf 12550840499) (lf 1022425976460066828) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 999890386271125518) (lf 1777753) (lf 1777753)) (node (lf 16712130777) (lf 1044956074325377112) (lf 16712130777) (lf 16712130777))) (node (node (lf 3825410069) (lf 119858310889516) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 1022431475360464928) (lf 1548349) (lf 1548349)) (node (lf 15101272273) (lf 936830091722735636) (lf 15101272273) (lf 15101272273)) (lf 3277089)) (node (node (lf 6641602578041397330052) (lf 119859250413626) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 124807723647038) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 999900283083882528) (lf 892971) (lf 892971)) (lf 3490133)) (node (node (lf 95119232770189) (lf 16107044948) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945487) (lf 6789122472035066576908) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175194321) (lf 972874282441359408) (lf 16175194321) (lf 16175194321)) (lf 3506559)))) (node (node (node (node (lf 286739) (lf 12080021509) (lf 286739) (lf 286739)) (node (lf 34637904994319) (lf 9150621008329054142554) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553310987325458780586000) (lf 7674674273965792755724) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023669) (lf 122058139222072) (lf 2023669) (lf 2023669))) (node (node (lf 918828891447050372) (lf 13690830876) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973625493) (lf 124809334865934) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547386998810) (lf 6789095454835348815892) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 1720444884832075838)) (node (node (lf 33537319477269) (lf 1116988373153267758) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515681) (lf 1022418281623388198) (lf 1515681) (lf 1515681)) (node (lf 9003074085041039229092) (lf 7969714100451206758426) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309873)) (node (node (lf 7046766631) (lf 119860458373196) (lf 7046766631) (lf 7046766631)) (node (lf 6107521035) (lf 1044959922079203408) (lf 6107521035) (lf 6107521035)) (node (lf 2056363) (lf 1044956070567280672) (lf 2056363) (lf 2056363)) (lf 3391845))) (node (node (node (lf 1351813) (lf 13825515598) (lf 1351813) (lf 1351813)) (node (lf 1071953480082833550) (lf 9150621013826612281444) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 132505178579089) (lf 990910674673270796) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121131093) (lf 990910677894496316) (lf 8121131093) (lf 8121131093))) (node (node (lf 5435957263) (lf 1026943867054456860) (lf 5435957263) (lf 5435957263)) (node (lf 1405154423310975000) (lf 120956211978260) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15034196186) (lf 7969714097152671875092) (lf 15034196186) (lf 15034196186)) (lf 3449251)) (node (node (lf 53328528777233) (lf 98961818550324) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926681079912863791333380) (lf 936845487771353136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 120956614328346) (lf 62129454243941) (lf 62129454243941)) (lf 3309885)) (node (node (lf 15637881001) (lf 9150611994532729618510) (lf 15637881001) (lf 15637881001)) (node (lf 12248998395249496195084) (lf 7674485122781442850828) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 999907979933827108) (lf 1957999) (lf 1957999)) (lf 3375473))) (node (node (node (lf 1646725) (lf 1144037459110920199) (lf 1646725) (lf 1646725)) (node (lf 11879686313) (lf 138001326563388) (lf 11879686313) (lf 11879686313)) (node (lf 12544308436063486623812) (lf 990876589946519566) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130791) (lf 7969930296323065118788) (lf 16712130791) (lf 16712130791))) (node (node (lf 7674638256168252850316) (lf 783720898934194220) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638576115755) (lf 124809469181978) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401054597152) (lf 828743699457835028) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3293455)) (node (node (lf 1351717) (lf 139650057355316) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 891816086956720188) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835915945) (lf 792721499508572192) (lf 136904835915945) (lf 136904835915945)) (lf 3440973)) (node (node (lf 26941055131685) (lf 1035951066443415636) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 6125012663782550487052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 999906880556400678) (lf 16040911023) (lf 16040911023)) (lf 3424633))) (node (node (node (lf 11476885643) (lf 1080958476085461020) (lf 11476885643) (lf 11476885643)) (node (lf 12550824099) (lf 138003474382860) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 828740400922951694) (lf 66526963769431) (lf 66526963769431)) (lf 136905641238745)) (node (node (lf 5973155865) (lf 126455380754476) (lf 5973155865) (lf 5973155865)) (node (lf 33538661785629) (lf 122056528912416) (lf 33538661785629) (lf 33538661785629)) (node (lf 827491) (lf 8560172037099036901396) (lf 827491) (lf 827491)) (lf 3309861)) (node (node (lf 8412526040113757855876) (lf 126456320278586) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047159881) (lf 127558583386174) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 8560136014899087638560) (lf 811083) (lf 811083)) (lf 3473751)) (node (node (lf 130304007577765) (lf 17046683732) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 7969714092754625363980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177905) (lf 7674737344151785357360) (lf 16175177905) (lf 16175177905)) (lf 98959536390151)))) (node (node (node (node (lf 1597573) (lf 1008908577555300359) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122137102) (lf 136354072559706) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858317001) (lf 7969840193544191967244) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007219) (lf 990910677626060856) (lf 2007219) (lf 2007219))) (node (node (lf 9961593089371192508422) (lf 1080977167783411740) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002857885867424759972) (lf 1022405086275698708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610379350171) (lf 7969687075554907602964) (lf 122610379350171) (lf 122610379350171)) (lf 1148555360443678942)) (node (node (lf 1319067) (lf 123156980039726) (lf 1319067) (lf 1319067)) (node (lf 13356277955) (lf 1022425978204897318) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 999889287564787738) (lf 57731273252903) (lf 57731273252903)) (lf 3178809)) (node (node (lf 3825606697) (lf 126457528238156) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 1044959922616074328) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 990888686051000356) (lf 7584194661) (lf 7584194661)) (lf 3359079))) (node (node (node (lf 581639) (lf 688135) (lf 581639) (lf 581639)) (node (lf 62125695672337) (lf 9372026978707803340900) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609906966672) (lf 1044956069225103372) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7852433461) (lf 1044957171957956668) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288604689) (lf 1035953265466703900) (lf 3288604689) (lf 3288604689)) (node (lf 1515701) (lf 1044959918052671508) (lf 1515701) (lf 1515701)) (node (lf 123710025195727) (lf 6493992585651732906004) (lf 123710025195727) (lf 123710025195727)) (lf 3211529)) (node (node (lf 1297089471455625232) (lf 981883680853770292) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125907840344261) (lf 1044959919931719728) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642341) (lf 990910675612794906) (lf 66528037642341) (lf 66528037642341)) (lf 3547567)) (node (node (lf 3959808043) (lf 9371981930616901648462) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 6124985642184786214924) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 1044956070835716132) (lf 7584210991) (lf 7584210991)) (lf 3482023))) (node (node (node (lf 109962438246532) (lf 15436128358) (lf 109962438246532) (lf 109962438246532)) (node (lf 132503030833297) (lf 1022405085738827788) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308434414017740820) (lf 7674566188674247294990) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023655) (lf 999917877820325958) (lf 2023655) (lf 2023655))) (node (node (lf 46731190542357) (lf 102266124582956) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 1022408385615937568) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101321437) (lf 999900282278576148) (lf 15101321437) (lf 15101321437)) (lf 3277077)) (node (node (lf 88255274414891845003001860) (lf 112162668904506) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 126457663258823) (lf 1022435875286089788) (lf 126457663258823) (lf 126457663258823)) (node (lf 136904835899561) (lf 7969786161343779700768) (lf 136904835899561) (lf 136904835899561)) (lf 3457359)) (node (node (lf 33538124849165) (lf 1117018059967332436) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 693631312589963276) (lf 44535523106831) (lf 44535523106831)) (node (lf 9372026984762097385646) (lf 1044957170481561638) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3187075))) (node (node (node (lf 24740957921293) (lf 11677319196) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579221) (lf 1022401787338113038) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426865737) (lf 120955809021966) (lf 66526426865737) (lf 66526426865737)) (lf 136904835801273)) (node (node (lf 12550627467) (lf 810743596210094126) (lf 12550627467) (lf 12550627467)) (node (lf 12685058221) (lf 1022413883442593828) (lf 12685058221) (lf 12685058221)) (node (lf 1876195) (lf 990910675210141716) (lf 1876195) (lf 1876195)) (lf 3326247)) (node (node (lf 10847144907794593103878) (lf 927853679196356684) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638012103) (lf 124809335308356) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 122056528609312) (lf 1958125) (lf 1958125)) (lf 3391835)) (node (node (lf 130304812884133) (lf 15033172054) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125265038) (lf 6493992581253686394892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16174948529) (lf 999913478297354288) (lf 16174948529) (lf 16174948529)) (lf 1089564)))) (node (node (node (node (lf 106663500660868) (lf 12482723847) (lf 106663500660868) (lf 106663500660868)) (node (lf 97318524477583) (lf 125359358771296) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573321) (lf 936825693676224524) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023603) (lf 1044956072177893432) (lf 2023603) (lf 2023603))) (node (node (lf 11745222795) (lf 123151745450012) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 1022418280415428628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029675210) (lf 6051252713483388846100) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16712081633)) (node (node (lf 1826977) (lf 131953073193006) (lf 1826977) (lf 1826977)) (node (lf 14161600707) (lf 138003608813606) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 990888685379911706) (lf 131407277777063) (lf 131407277777063)) (lf 3309881)) (node (node (lf 11879653543) (lf 139651667968076) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 127558584336488) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 990893084097576996) (lf 7315693613) (lf 7315693613)) (lf 3260777))) (node (node (node (lf 204817) (lf 14630469637) (lf 204817) (lf 204817)) (node (lf 11216124826914795094032) (lf 9150666050922397696102) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839167571) (lf 6789068429939049660430) (lf 5839167571) (lf 5839167571)) (node (lf 136355885383860) (lf 120960238354494) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 11879456911) (lf 1080990361923141660) (lf 11879456911) (lf 11879456911)) (node (lf 16711622825) (lf 846761398985261082) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612367) (lf 7969732111551181389844) (lf 140202699612367) (lf 140202699612367)) (lf 3326217)) (node (node (lf 2617548835) (lf 119858847760436) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 1022425979412856888) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642281) (lf 1044957169676255258) (lf 66528037642281) (lf 66528037642281)) (lf 3260741)) (node (node (lf 11611234443) (lf 123151745466452) (lf 11611234443) (lf 11611234443)) (node (lf 130306960662733) (lf 666609714825691148) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735119) (lf 999895885439959078) (lf 8523735119) (lf 8523735119)) (lf 3391859))) (node (node (node (lf 1812062219) (lf 16107044871) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 1022418279878557708) (lf 1466419) (lf 1466419)) (node (lf 1540295949653041234) (lf 999889286759481358) (lf 1540295949653041234) (lf 1540295949653041234)) (node (lf 13872496543863466164312) (lf 8560262142076933308496) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83418980840616371656237060) (lf 1116987273641623596) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1126003273486450842) (lf 1022420480244023328) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101305049) (lf 7969840197942238478356) (lf 15101305049) (lf 15101305049)) (lf 3490077)) (node (node (lf 99517413531813) (lf 12482936890) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 122058407960636) (lf 5436416071) (lf 5436416071)) (node (lf 9150634525732254580904) (lf 7305739403486046912544) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375445)) (node (node (lf 90673421238057828838834188) (lf 1117019159478976596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300559) (lf 999883789067042828) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992432) (lf 999900284157624368) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3383707))) (node (node (node (lf 81000834017446539126980612) (lf 1080962874132037660) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864357) (lf 1022413881966198798) (lf 64325255864357) (lf 64325255864357)) (node (lf 15034163400) (lf 990906276760911886) (lf 15034163400) (lf 15034163400)) (lf 1007675)) (node (node (lf 119859250946186) (lf 112161863598126) (lf 119859250946186) (lf 119859250946186)) (node (lf 12685090993) (lf 1022424878559035428) (lf 12685090993) (lf 12685090993)) (node (lf 57731139018789) (lf 1044956069761974292) (lf 57731139018789) (lf 57731139018789)) (lf 3457325)) (node (node (lf 11745419427) (lf 113263388508236) (lf 11745419427) (lf 11745419427)) (node (lf 14564335817) (lf 1022435875957178438) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 7674737335355692335136) (lf 1941675) (lf 1941675)) (lf 3539291)) (node (node (lf 8707655931444491223180) (lf 16107044950) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 999890386136907788) (lf 62127843434573) (lf 62127843434573)) (node (lf 958515) (lf 8560262124484747264048) (lf 958515) (lf 958515)) (lf 1144008872278605868))))) (node (node (node (node (node (lf 286727) (lf 11677319173) (lf 286727) (lf 286727)) (node (lf 26941189349391) (lf 8855446081551400173658) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192781) (lf 999895883695128588) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 990895284463042616) (lf 811059) (lf 811059))) (node (node (lf 774698310208405636) (lf 1008918473160097820) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915996995749) (lf 1022425976594284558) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794139) (lf 5903651739295679725588) (lf 1794139) (lf 1794139)) (lf 1720444884832141422)) (node (node (lf 33537051025429) (lf 1035923578652622894) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548449) (lf 124809335046180) (lf 1548449) (lf 1548449)) (node (lf 134705812644005) (lf 6936696432321592819738) (lf 134705812644005) (lf 134705812644005)) (lf 3178801)) (node (node (lf 2751782949) (lf 1080976068271849548) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 124809335406672) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 999917875270189088) (lf 1859787) (lf 1859787)) (lf 3490145))) (node (node (node (lf 565253) (lf 13691297868) (lf 565253) (lf 565253)) (node (lf 1071953480082866342) (lf 136354475212896) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123709085556937) (lf 999907978323214348) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056518695862450) (lf 1044938474622795836) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1140973581) (lf 704540) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 1022425976996937748) (lf 1515577) (lf 1515577)) (node (lf 123709890977997) (lf 720657308400746516) (lf 123709890977997) (lf 123709890977997)) (lf 3162371)) (node (node (lf 122056529363086) (lf 102266661453876) (lf 122056529363086) (lf 122056529363086)) (node (lf 55531042054213) (lf 1022424879364341808) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 990895282449776666) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473723)) (node (node (lf 15637749925) (lf 119860592590926) (lf 15637749925) (lf 15637749925)) (node (lf 42336231399437) (lf 6124958620587021942796) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 999902482375606308) (lf 15906676941) (lf 15906676941)) (lf 3457387))) (node (node (node (lf 79791760605869320014184452) (lf 15033171973) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879702697) (lf 136355548954736) (lf 11879702697) (lf 11879702697)) (node (lf 14631461058) (lf 5903651735997144842254) (lf 14631461058) (lf 14631461058)) (node (lf 8523800679) (lf 1044953867785797694) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879587985) (lf 16643981340) (lf 11879587985) (lf 11879587985)) (node (lf 34638710399027) (lf 1022435873004388378) (lf 34638710399027) (lf 34638710399027)) (node (lf 1843297) (lf 7674638249566820237332) (lf 1843297) (lf 1843297)) (lf 3162383)) (node (node (lf 12013838499) (lf 9150666023434607001652) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 103360737296444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 999889287967440928) (lf 136904835916005) (lf 136904835916005)) (lf 3342663)) (node (node (lf 12550758539) (lf 139646433149012) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 999880490532110348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194287) (lf 999902482509824038) (lf 16175194287) (lf 16175194287)) (lf 3252619))) (node (node (node (lf 10403045515) (lf 17046741118) (lf 10403045515) (lf 10403045515)) (node (lf 12148170915) (lf 1022431474018287628) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 7674638246268285353998) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456473) (lf 1044957173837004888) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972893717) (lf 9371927868729675431980) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504365) (lf 1022435873407041568) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101272225) (lf 972858889278570516) (lf 15101272225) (lf 15101272225)) (lf 3178789)) (node (node (lf 8412490009117514285188) (lf 8855446063959214129210) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 124808529051710) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 846764695037116448) (lf 909411) (lf 909411)) (lf 3359063)) (node (node (lf 103915460059277) (lf 1144046255204073556) (lf 103915460059277) (lf 103915460059277)) (node (lf 113813078204559) (lf 6936696424625011425292) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194289) (lf 120958090723376) (lf 16175194289) (lf 16175194289)) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080685108) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637770743823) (lf 126458467762266) (lf 34637770743823) (lf 34637770743823)) (node (lf 101553901283135817486237712) (lf 990893082486964236) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056437) (lf 999906881764360248) (lf 2056437) (lf 2056437))) (node (node (lf 918828891648401540) (lf 1008919572671741980) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915996881045) (lf 124809469083662) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696388194831515674) (lf 6936669407425293664276) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 14093884496544902529086)) (node (node (lf 33537319477261) (lf 11677646894) (lf 33537319477261) (lf 33537319477261)) (node (lf 1450145) (lf 846767996055027750) (lf 1450145) (lf 1450145)) (node (lf 8707908163813707907236) (lf 990879889286758426) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3375413)) (node (node (lf 3288670245) (lf 9371927886321861476428) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 124809335472216) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 1044957170078908448) (lf 1663147) (lf 1663147)) (lf 3424613))) (node (node (node (lf 1613957) (lf 13825064967) (lf 1613957) (lf 1613957)) (node (lf 1071952929991475342) (lf 126459138850916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8855446076609906966728) (lf 999917873928011788) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8121131061) (lf 999917877149237308) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214731789) (lf 1080987063388209180) (lf 2214731789) (lf 2214731789)) (node (lf 11511308765289616048152) (lf 124809334915092) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123160135155916) (lf 990879888884105236) (lf 123160135155916) (lf 123160135155916)) (lf 3514795)) (node (node (lf 1297054836503805968) (lf 1116991671688134708) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 97926681115941660810297348) (lf 1022435874480783408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 122056125956122) (lf 66527500755045) (lf 66527500755045)) (lf 3162431)) (node (node (lf 1400875) (lf 125358150811726) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 990869992742436876) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211047) (lf 7969930278730879074340) (lf 7584211047) (lf 7584211047)) (lf 3408241))) (node (node (node (lf 1384593) (lf 15301640197) (lf 1384593) (lf 1384593)) (node (lf 132503030833321) (lf 1022395190134030348) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544182333624451366932) (lf 6125039686479826386958) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2040055) (lf 8560226106682844512324) (lf 2040055) (lf 2040055))) (node (node (lf 1812111379) (lf 95669054717996) (lf 1812111379) (lf 1812111379)) (node (lf 34638576115739) (lf 138003608715290) (lf 34638576115739) (lf 34638576115739)) (node (lf 193520556769312) (lf 7674674278363839266836) (lf 193520556769312) (lf 193520556769312)) (lf 3326223)) (node (node (lf 55528894341157) (lf 7600977394952135344186) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263121064130) (lf 936852083230507068) (lf 113263121064130) (lf 113263121064130)) (node (lf 136905372803301) (lf 7231916398394055458848) (lf 136905372803301) (lf 136905372803301)) (lf 3457357)) (node (node (lf 33538393350181) (lf 15033172052) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 6493947545257412608012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 999907980068044838) (lf 17114718415) (lf 17114718415)) (lf 3449251))) (node (node (node (lf 13624369291) (lf 11543085084) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 124809469067276) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 999900281875922958) (lf 53332287348761) (lf 53332287348761)) (lf 16712016089)) (node (node (lf 1269787) (lf 131952938975276) (lf 1269787) (lf 1269787)) (node (lf 11658617006051033448476) (lf 124809469231136) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 843875) (lf 999907978860085268) (lf 843875) (lf 843875)) (lf 3162407)) (node (node (lf 1368103) (lf 131953878499386) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1022425980218163268) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 936836688792502304) (lf 811051) (lf 811051)) (lf 3211609)) (node (node (lf 103915728511117) (lf 14630469718) (lf 103915728511117) (lf 103915728511117)) (node (lf 8191291231262545068174) (lf 990879888347234316) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175145169) (lf 999907980739133488) (lf 16175145169) (lf 16175145169)) (lf 123151744991239)))) (node (node (node (node (lf 1335435) (lf 1116994970222804999) (lf 1335435) (lf 1335435)) (node (lf 91277957943849737030778894) (lf 139652607492186) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085573325) (lf 990895281510252556) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056439) (lf 999917876880801848) (lf 2056439) (lf 2056439))) (node (node (lf 9961593105863934074886) (lf 1117005965339246620) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 9002857885867424759956) (lf 1022407285298987028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733439131) (lf 990876590349172756) (lf 121510733439131) (lf 121510733439131)) (lf 2089209)) (node (node (lf 10805797007) (lf 125356003328046) (lf 10805797007) (lf 10805797007)) (node (lf 13624713411) (lf 1022431475763118118) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 747682204699901978) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211577)) (node (node (lf 7046832169) (lf 131955086458956) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 14899970147) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 8560081973902582349860) (lf 7584194637) (lf 7584194637)) (lf 3408231))) (node (node (node (lf 139271) (lf 704517) (lf 139271) (lf 139271)) (node (lf 11215841098488869093392) (lf 136354743648356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8855446076609906933904) (lf 1044957168736731148) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712114405) (lf 122058944577598) (lf 16712114405) (lf 16712114405))) (node (node (lf 5436088337) (lf 1080989262411497500) (lf 5436088337) (lf 5436088337)) (node (lf 16711622837) (lf 1022405086678351898) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862875) (lf 6936714443421567451156) (lf 140202833862875) (lf 140202833862875)) (lf 3227913)) (node (node (lf 10625756950164750401552) (lf 1116991671688151092) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 918844288368394372) (lf 846777891659677752) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500738633) (lf 999917874867535898) (lf 66527500738633) (lf 66527500738633)) (lf 3178821)) (node (node (lf 11745468587) (lf 131955220676686) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 6493920523659648335884) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 1044957170347343908) (lf 8523735143) (lf 8523735143)) (lf 3506545))) (node (node (node (lf 1138699) (lf 15435874311) (lf 1138699) (lf 1138699)) (node (lf 16174686377) (lf 1022407284762116108) (lf 16174686377) (lf 16174686377)) (node (lf 12544308436063486509076) (lf 990879888481452046) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2039929) (lf 8560262136579375169606) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 112161729380396) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178115550791936065562) (lf 1022413883174158368) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025212065) (lf 8560117993903508357140) (lf 123710025212065) (lf 123710025212065)) (lf 3293461)) (node (node (lf 99517413499043) (lf 8265069188806141919290) (lf 99517413499043) (lf 99517413499043)) (node (lf 126457663250626) (lf 120958896332860) (lf 126457663250626) (lf 126457663250626)) (node (lf 9150666052579048063176) (lf 990888685782564896) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244369)) (node (node (lf 90673421238059478307651620) (lf 15301640276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920481182758551622) (lf 7674539165976971395084) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1974385) (lf 6936804530807277813808) (lf 1974385) (lf 1974385)) (lf 3219847))) (node (node (node (lf 42334217805837) (lf 98961684070428) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538930286629) (lf 1022405085873045518) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426865689) (lf 122055320649742) (lf 66526426865689) (lf 66526426865689)) (lf 9187586568371679461560)) (node (node (lf 14698111115) (lf 98967723868206) (lf 14698111115) (lf 14698111115)) (node (lf 103916332548268) (lf 1022418281489170468) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892579) (lf 999917874464882708) (lf 1892579) (lf 1892579)) (lf 3375405)) (node (node (lf 11342766243) (lf 8265069198701746569292) (lf 11342766243) (lf 11342766243)) (node (lf 14027399365) (lf 124809469526084) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 1044923081460006944) (lf 1941731) (lf 1941731)) (lf 3440987)) (node (node (lf 130304812884109) (lf 1117018059967332438) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092016033906830) (lf 6936714439023520940044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8892402629997261095088) (lf 8560226095687728234544) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 229383)))) (node (node (node (node (lf 1089541) (lf 112159112200268) (lf 1089541) (lf 1089541)) (node (lf 131403519221927) (lf 8855473106447699329120) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178595529) (lf 120955674804236) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056419) (lf 1044957171689521208) (lf 2056419) (lf 2056419))) (node (node (lf 13892706443) (lf 131948912214044) (lf 13892706443) (lf 13892706443)) (node (lf 1515687) (lf 846758100450377748) (lf 1515687) (lf 1515687)) (node (lf 9224371956933029675162) (lf 6125039689778361270292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2040049)) (node (node (lf 1269903) (lf 136351119769646) (lf 1269903) (lf 1269903)) (node (lf 14161633475) (lf 1044959919260631078) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 7674674281662374150170) (lf 128108608413863) (lf 128108608413863)) (lf 3326265)) (node (node (lf 12416524455) (lf 1035941170838667342) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 138004280344680) (lf 14698504331) (lf 14698504331)) (node (lf 7315497005) (lf 8560118002699601379364) (lf 7315497005) (lf 7315497005)) (lf 3309929))) (node (node (node (lf 335889) (lf 14630821978) (lf 335889) (lf 335889)) (node (lf 11216124826914660876304) (lf 131956831289446) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107603027) (lf 666610814337318926) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 122059749982270) (lf 2023543) (lf 2023543))) (node (node (lf 14026940559) (lf 1117019159478976540) (lf 14026940559) (lf 14026940559)) (node (lf 12416622761) (lf 1022420479841370138) (lf 12416622761) (lf 12416622761)) (node (lf 14967070927) (lf 990882087907393556) (lf 14967070927) (lf 14967070927)) (lf 3178765)) (node (node (lf 2885984291) (lf 123157382692916) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878649892996) (lf 1022431476971077688) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807456308923179341512744) (lf 6493992592248802672672) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293509)) (node (node (lf 11745452195) (lf 125351037157460) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 7231790286609372577804) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 8560081975002093977638) (lf 8523735087) (lf 8523735087)) (lf 3424627))) (node (node (node (lf 9597722763) (lf 1144046255204073479) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 846753702403866636) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788998) (lf 7305658328797149446158) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13872496543863466164280) (lf 122060556337232) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220740) (lf 11543412780) (lf 1220740) (lf 1220740)) (node (lf 1126003273486385306) (lf 124805307678752) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123709890961569) (lf 990895282047123476) (lf 123709890961569) (lf 123709890961569)) (lf 3178785)) (node (node (lf 125905692598437) (lf 1144016568389894202) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 124809469460540) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579047833768) (lf 7674674284960909033504) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391829)) (node (node (lf 97318390292645) (lf 15435874388) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609573945543) (lf 8559982881516640485388) (lf 122609573945543) (lf 122609573945543)) (node (lf 13577312605488510795824) (lf 8560118009296671146032) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3408255))) (node (node (node (lf 81000834017453136398098436) (lf 12080021532) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538661720085) (lf 1022418280012775438) (lf 33538661720085) (lf 33538661720085)) (node (lf 16644833497) (lf 999913476015652878) (lf 16644833497) (lf 16644833497)) (lf 2089211)) (node (node (lf 18143888236565) (lf 927837186387722286) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685090977) (lf 936838889090973732) (lf 12685090977) (lf 12685090977)) (node (lf 107598678076773038304280644) (lf 1044957169273602068) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522861)) (node (node (lf 15503515811) (lf 112155958083660) (lf 15503515811) (lf 15503515811)) (node (lf 15638077641) (lf 124809335324742) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 999907979665391648) (lf 1958115) (lf 1958115)) (lf 3318163)) (node (node (lf 8707709976289488486540) (lf 1144046255204073558) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 6789194529629104635916) (lf 53331750412361) (lf 53331750412361)) (node (lf 974947) (lf 122060556075056) (lf 974947) (lf 974947)) (lf 1144008871808172039))))))
set_option maxRecDepth 524288 in
private def p26327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7e18f84469f4f16dc28c421984320a927d2c67b0cfa25927d1c59d029e075a7d0c67b0cf2285a7cfc4fb0b1205a40fe4f9d870a0fec1ec4f9b8c8e19244fd4f998b7e16dc48c4f97983e33a40858d729f2b0dcc1bc83209f2703fc0858bda9f2317141c783f2995333ec0858c32987332ac61c83d51951311e6238ba5020a30e23c8c72b0e6a1e427c7c64f1f013e3612982029f1703947774f8984a606ec0fe46fd8f6a1bf2742c3891ced340e0828ab69a03340c650810517c5327e0da8e8497c334045f08105193d341e0cc8eee8eab1ed43aa4ceb99d6308c0858d7697cf2f4c5f381051a0d2f4e07f810b17a511ee225847a8f231f9c79247138f221ed43894f87805200b412281b703f93e1608587f49efb18e47be4ebb9d76182a7bec02b005a098c7be4f83830e2c7a7bdc0471ef601fa7c0c2bb05491dce2e185248a9f1dcc3ee87810995142e27a86370a9e142a7bfc7b50f213df615d82989ecb16dc28b441188221d6609a87590f561b9235bc7c70d6e011a3decf65008d1dc6023877102a11dbe3ec87bd0c1511ee23d80db0ede1b463eb86d088f70d9423d4f7b9eda1ad27bcc6e3026d3dde0748eee9eeb1c343bf86cc9dd308f415887098e321c22360cee90d813dce31987bf8f9e1efc3054f718dbe1b1e3ea86c69edf192c22d8ef30a2d3db63eb86c09ed7032402a4f69864611327b3c75d08a11dc637486b48d73011c35c87709ecb1adc3e3875684ab095402a4f63817e015277dc5bf0c923bea12cc25904ae01527b0c2451ebf171c1154f5d863a0d3a7adcf4b0946164422281bd037200727acc72b0e6a1df2755ceab0ee51dae3e7876a9eaf032c02a4f558e6a1caa3cdc24104551a263da879a8c0719e4344860305a13d4e2ee8231044d3d46220848a9e9f110424447538fba1d4a780c4ef1e013d3632385b70d0d3d2e2c3862109453d260e08f129e8f0d0c28b4ea98b3e01dc7544f45871e0f1a7a1c37b00a939ce3418e7105c239cc1368f208db71b7c3ea86da9e831b9479fc6b9008d39c6341858f038a071c7384f3d8dc61c663e387188e3b1dfc38e4f3b8882117279cc51f0ab91e9e2d886868ae71e9c2b94f378b4a0e647934f1f8d0618941368f1f09493cd61fe85de9e6703bc73c4f318d06070416f4f2f81420fca1cdc39b0ed51e1e3ee87728d1b19e434646af8d5e1e1a741c6831d053bb60238eed05653cb60e380f51e253cae233845c9cf31a0c73c42e38d060b8a794c6830ab13c9e2e2859087371f3c3f0439787360e5c00e4f258cf2191c2db86888a3713bc28d4ed9871e3b62791c1a1033614323d1c4f709f6060a358c6b10f4615ca3bdc6af0ef51dd63ec87749e430e7c78fc39d00393c761ca839100393c6e3438435886a1dd278cc52d0a313c5e3cc87e09e2b13e427d801c9e271a0c13482e29e231924343474f8f6a1d3a787c59907fa0e1403b83ae9e1b39d43d647018b323c0c2ee87010fba1eb276cc5ab1db13c2e2d88f098cf21a223edc6b10fb53c1e0508f05838208aa3edc7db0d0d1e663e78798842706d41094f03836208cc10947a58f4a15ca780c3430a353bce3cd87b50ed91a3e3478ef304253bfe2b987790f6a1e9a77ec25303f53bee33d81b505f203c4750cea10d1d3be60788ea2840f15942b885df040e0f62343c6790d0d1ab633c86ac9def12241d787730fba1d22356c7990d5a1f843434ef581de045416a82e506211c163da8704842f19e40da82f9042e1a3c779c7050f6a1f8a778c64f057619da777c2b1008e3bb638d86b98f561ae228ec31506a1087e28e821f03050a76016819b028605a2149c2930c2a0a72043c02903de021a099c0e3019e03640998eeb8da23ba63eb86e09dcf02bc09740f3800600140794ee584ca0b6a771c02b0c720382736c6551cd935f61af83691af93b8627b85210b213b7e0a1816702ca18ec14b4edd8286059a18dc31b071e0d3a76dc36f06e20f1a76cc6830376164276bc5cb071e164276ac19f00a93b4e0ca82ac9da31a0475f80891d9f06dc2d58ecd87261642765c37107be10da764c5ef08713b1e1ba80549d8b07cc75f4ec39d7e02242d581fa9d830dfc33885ef0abd3afe01480868dd31f5c37447438faa1d0a213c42700a90b0e16180549d7b0dfc02a4ebb8f7e1f3c3924eb981f23a9a746c681096a3a323d4c7510ae61abc3d44eb7887a119c22d4eb58ba60fda759c0f700391c863ee87209d6309ac15c817782ee0a92757c3f706e23abc02a841b09653abe0bc824704593ab674784ca9d571f743c046ab898e12ca21ac6ab0fbd10be217805108693aa61fd8385075d39be73784a49d4f1a0c0dd82f305bd1c8e33c87230e521aac35787df0ef61a1c2b4848c9d4b0bd41884ea38cf20be42df81b50d1a3a8674482d49d0313b4319859d1d013a7e06b84509d3b099414d4e9b8ee610fc19486b10eba113274cc46709953a5e27a850a9d2b1a041c984a29d270b0414b4e9184d2189a747ce750f013a361cc849c9d171a0c13482da9d131f7c743c7d90e453a1612f82d09d0709a40e082da9d03053c2814e7f87f6132a73ec37b0abd39ee34180f91cf309a416e47a58fb21e9273bc67b087e122273ac7dd0fb539ce251862505c139c62518e6f888a0072736c4f70b9a06042944e6b86360d5a2acc6530d29155e2ab80530ab1) (q (ReplayFast.packedGroup 6 0xcea390c5ef086d180e73a87210c0541d633e85ff0ae61c9c3f186028bff17fc30390739e123a241685071873212fc252506f834605a2836c1a502cd41ae32782a49e8700bc7a150698f1e197a833c441087a2722832c64508da116a831c4671c5d418635d87c8a0bf02ac0548d52a0bb017404a505b816e02b462845298caa14a23bfc3691719150e35a877f0a8541666ab8df39bf213246f950578c5a18bc49950558c8e3c9478b87c29def0dbc77b50538f1e1f82828c13d02a1413e0f58166a09b2ad413f8b08a097119c06b9049887a1142823c0c1011d41162e5817f0a51410e2df8f08a083404c226503f81ae0a0a4c3c3fb130d4056233843d1e5618d406b9014a07b166c810503b870e0ec281cc0d708a940de2df8912a06b19043454fb588da119c4f14959856e3ed24a9c95907f6254a347c5bf0d1d40ce0a68500a063053c31985009f6b098c7da42db85e60b6a817c6430f7d40b60db81fea05706dc11550298c76189a813c23102520c42812c1b70b21408e21f848aa0430ca4281501f84020f0c289501d88a2406e3af87dea03318ec74b50178ada122280ac45120271d7c3b4501180be0072807c46908b94036234844c92f30e241c38978a01706c4358500983823b92803c78f0cc13d067a0812e9e5710f47954e938c723a4a802c94905d225ba477c94905da23ba801c34d003907d60fa85909fa710f47e950018b52144a7ffc25f05ad3ff60d982d49ff7174c2c84ff99d1e133a7fbc3010ced0b6e0dd82da84eb1d843c787bf08a209d43304ff586d606643dec7bd081d3fce0dd8ee49fe3018c75f4fef82ae07ea7c6c3931f193b961788ee49fdb0c6419b4feb9cea12242b486869fd318c421e844d0ec61d747bf876709fe116c7f3c52b1fcb0d042914fe38ef6122a7f0c5cd0a453f7e0a381649fbb0c541a74fdb8c5611042348f6e9fb30e042914fd78eea12227eac32b0e66011a7e9c46908b53f463e78fcf8cba1e263c487c89f9b169c19a8e969f971dbc3ef4fc9838208ba7b7c3291edd3f1e0d6855a9f8b18ac297865e9f87116c3b587769f831c3435a4fbf8d6a3ef6386823c9f7714bc7a8c59b1ea13dbe7b78e769f731f7c3ba8e769f6f06640c587cc9f6b18e414b4fb3882e0e3c1f642498492091c02a4fb188e6132a7d3c4411f3f0e1c2444f8d894e12727c4c1ab0ab53e061c484889ef7094412680549edf11347b2c7610eed3d6e31684730cb908fe35a870d047d3d4619484fe9e9f11b432e4f47836a0b62781c76b08b50fbe2c183ee9def0c541a94ef588d2197273bc3871ced3b7e33e8ef49da300847bd4ec38d023d6a103c5c1040d1a3e33c868e9cdf19ec77b4c9f89ea3e7a5e9c4ef1edd1c061198700826703fc09947dd8d0239ba3ecc02d1dbd1f5e0148ed08fab00a476147cf8c963d1a10bc5bf042d1f362778fa68f8f04345e947c58cfa327a3e1c4ef1ec91f062d28f8c8f6b16947c447b384d23e023d5c6791ea11e7633d8f4e8f2b16d478142d58cfa0b5227fc4ed09fd036601180d88a2f13bc28b4153804a054a0aac02502a905460128150865b009c196432b804e0caa197c027065d01f6010807c80f3008403c407b804201ea03fc02100fd024e0188092812b00c404a40978062025a0b9c03302e505c6019817082eb00cc0ba40dd8046037206dc02301b50d1e01a8346869300d41a44345806a0d12345c6790d15146627785188df31f6437c474b8fb21d2a3afc7d90ebd1e363ec878c8d771f7435d47898fba1e523b3c7dd0ecd1cf63d5873c8dd71eac375473b8f561e72385c7ab0e151cd63e3873a8da71f1c36946ff8e6a1bfa3b2c7890ec91d463c487508dbb1e2436e45738f6a15ca3d0c7b50f651e3e3e787cc8e231f3c38847618f9e1d823a0c7cf0f1d1cce39987408f3f1ccc3d0475b8e661d6a3a3c7330e8d1dfe3bf879e8e631dfc398472d8efe1cb2386c77f0e191bce3bf86f28ddb1dfc376400f8fae003a39cc7d70e711a9e3ea86a68e5f1f5439746ef8faa1bba305c7c50c151eee3e1860a8d7b1f0430546bb8f76182a023c6bd008d1ad635d80468d671ad402346a98d66011a007c6a9001d3a8617c85bf0cf203c40da8ea08e571cac39a87e71e113c662d784ef1e310b4633e82d085b319f416c42d38cfa0b4a16bc67d05ad123633d848c891319ec244448b8cf6122a247c67b091d140627685008a0713b42814f9589f23e523b9c4f70ee53e4620c8f909ec306dc7b0421f833a087a043c0c3010d3c8e27a8f229e0f174c7834faf8b7a3c42772c6831dc93b760cd8edc9d8306b476046958cfe1a522acc67f0ab1059e016816689431a04250449f8d02127a252c68109491276340849c89471a04251408d80520232044c0290111052e27d814a864313e419040df8056037a294c4f70a51022e014808a811f00a404740e180560382286c4f50a19144627a85108a4f13dc293452589ee1492291c4f70a450596016816482db00b40b64169805a05a20b5c02d02d50ce60178338866f00bc19b433d805e0cf219dc02f06750cfe017833e85b71a0c16d42dd8d060b7216fc68305bd0b8634182e08a1f13d4287451389ea144a285c5a10a153e1e2d28f869e971a047a546a78d4e003a7d6c06b0b213eae1a984f9063a189a7d4c5891f5111ee073802708f53ea62c380711e29) (ReplayFast.packedGroup 6 0x467e1dd8430a33b02cc1d4807aa337016c03d5199835a01528cbc059014e025279ec12f1e7a0ac28cac6e1026d464e02f80bb01111f5603087d4a12700d4849519180220152840cf6d2101037685180dc862f0c5c19c4fd5806a0c4c7ea4ec986fe1384764518f835a15728c6c5cb0a490a2e14580e0a13f038c84f518b80c601942c8518986fa11f283fc37b20fd461e1088092a1ef066c87b5159804645628c2c3130a2a0d1a8c1c0bb1d7d460601480c100a942261be90888b9f173c34a445f8c8a10f431686610f921d9c22f517f897e12728bec3e707d616428bdc0cf04f603628bcc01b069a060a283c507053945de35a871d055945d60c882aca2e70d541ab80510032028a8b8c05108f945be0c3813d02a943e605a90f8a2db168c1e7421b80d2086c05140db82623bac06d4ebd81963af28b5c21d0306005c0515169804e0d9479f4bb180ba024a3e3c7c71762040c5dd4a6194c2043c0818a5296d7162427a84fb22c6022402780c302d207ea5b3cb6b09922d9a8b3c0671e292b1e56384c91589458e2c49162a1b710fc86d514f967e13245a04b39a29e2bdc59c827f153945960548a88a2c7080483781fea2c31764572515f856e287a8aeca9501ce2b9a4e8c53313a1452613c80e501b13e0e8a48b7906c62e32579caf31f062c22828c27f20a117c62f88556a2b703ac0718aaaa2b33cfc36a80da94c32afc0808a60a2a300b40148200a247162431184f509f618440ff81fb224645428a6cf3f0cb645328abc0af22ab016c03c506f89ea13ec837515381be0a5a8a8c29702d107ae0f58310928313d427b865b1281453e8a78aa104ee2a5a8a7c27904f62bea588cb1104f22a628a6c71b055d2d465a884c916a9452e1df808895e7064c0c68af2a2930dac1b38b70a28f451c08681031525451e55080ff157d451605780b714cd4206368908093870f0c19e49bf937e270a89ed13d14c2042c550513d821a44f28a1c28d143d45065c684c9172944fe02f80a2a27b043c52842398bb208e2585cb0b166a062458f4b0b832e0634585513b95de2e2e5c584c9172544e655584c915512b3607f8acc93bb2b8407f8ac293ab17cc7e3494781fe11ee067847a92872e1c461c5d9166122d627a84f7116922f64ea852d13b922d646188bd0a6614d445a4941928625042968946a22b1b1c0494a1f89ea13ec88a4a1b9686196c5c74a199436286429a8a1e943714bc2998a1a938302d411f49bf89ea13dc4e0852f137d22f627a84f7117a14bc45b513781360fca89acae922672e1c2648b8ea26313d427d81a702d144be570844b15cd44b6220848aa25713d427c833a993f012402780c50196327a894c4f709f20d4a11cc20b0471449e1dc8377067144960d082a4a24700ac888512196122ad413d8b44918713d427b88b9118614b445f511f89ea13dc43e887b0a5a21e288ed11310ed1e4617c87910f89446e535810b155d43e635b90f89f833f0411b5119818a10c288bc0f71e2944560d28168a2272b64569827b152944460308f14a21f0dfc2f9910d819610da885c5cf0986156279cc5b10c823c2235cc3751e7111e635c8478a2131ad438e8ed2a20f15d42be822a8e3f15043cf871f0561441614e90f7220716a474b510185e239e287fc37309013ce60d08f38a1fb0c5419d50fb87320fca87cc6e3026943de0a18164a1eb030c75f506588824192879c169053a069c29250f1957a297c08280e1153d43be28981a71d2d43b62d5820089ff18ac27f50eb8b4610a419883caa1d317d418850e788e619b6320866d099d439607c8f1f9e3e4382871c393094e1282870c0f921c20b8a78fc6251e3d43862c781c5038e1f72803d0070fc1437e3ed87c8a1bb1f2433047cf89de1f3a738c6250922126473882e2a1b7153c7c04eab9d563ec286cd0c70bb53f462d984ef0a663f4278fc4a5073e3c7a7bcc6b71ef1435e29a865c85bb03e416e4ed789ee3b5a748c6831d2143563f0878f0cb9434e0dd82f31d15434631d8163219f0bd414a50cd8cba1e2428b50cb9e1215ac16850c98cbe431e3c787b0a18b414c78450c39efe1de2860c7510f2542fe2a38676a17b0d0c7d787e30eaa0f5a85dc67f0ca6421285cc7510f6d42de2d88597080e176a85ac1b305a142ce29582310bb93d1620b8f44a163187414a50aba1561f8a3c6c78d0f5d41a683487e089ff14d427f50af8f1a1f2a819cf7f20651ee62958ef08dff1bfc3dc50ad8b4e0f1c1e78e97018a15542a98054a1571e842ee50a98c3619da336ce8f0d0d199e33686670c4d05c61088170a14f09ec0a843d18b9a089a1e4c5750b060f2a1e2c3d10af60f221dbc3c5076e1642852c0d9055a428e38e86d6a14302dc7bc509f819e03fc06d509d851a03821fac63b0a250fbe1f783f4a137172434a42398d6a1c3411c5099819610e284bc0c5086d42561ba835491bb15d42c183cc91b72374239846d11b5237646e846711c140962d59024a1270d8435b509184c641aa847c6550b9a0604292508d8af6163c0fd42bf857e0c42845c3b507821642369c6d3012942262728438a10f0f8405146bd8d121af2369c6d30d9542161318626828f051c0b4508387c20d52840c0d9001601e283fc509067541f6067810501b541ee0308088a0f30554373c1730dde1b9a376c6ed0dad41de18a8ef70a8e))) (q (ReplayFast.packedGroup 6 0x49ce93982d6a50b129c9424f2184ce3c8292bc4bb24ad4b362e58522a597478431346078ade181c16852c987f213aa963cedd05314b163278639056e19da961c5a70795059631b8164a153184c85452c1820a2fba95fc0f91e254af629583231d2d495e20b9256a57719342914215806600c410a461d8c2a187433b52b98b4e4812935c0f124d54ade32e844909fd4ad607f8450a56714ac84752678b5e499a958c5331de94abe02981829e5303e479452ad8286060a955c5af0a66190c28c52a99ee204c2953c5a71d2d4a9606780d88e6b008c0138454865b1d5c39a832ca547169c2874f2984d23ca2941c4ef25054a860e181bf00394a7e1fe83aaa53b0e64797529b88963612860c1270132015281dd0c120754a660b78518a52f1d943dd52958fb20a4a949c4b921c54a4600d833302c93bd63168ef4a51f123c2b882d4a49318b4924500d887a403293fc62d24fd4a362e983990b214a2e03080fca51306041525287a34e13aa77ac6451de91bfe37f85dea50b12e487192271d651e363c685da9a4703fc69152838c961efa940c16f054e0a9293fc4ef0c8648ea215c267085549f62348450885706e421542018af6163c1005265871e499293dc02d005207e293bc5d10ab114361d285de87eb0fd493b850ca4f30c6493b500f8c8a403a93bc37b066d49d61c783cca4e7181c2b94ecd8b463b32938c0770b3e076a937ccdf182e042c6b4526d822235a2935c43f24d30e242474f358b663cd2933c5330bb9499620b83f2a4c7291c930ca330a5e28fa92fc53514813ca617185851e51497621f9258a4b704340878bc8a4b30e1c2475257871e3cba92ac0c3011d494e19183c6a4a316d42ee524f82b60072926d18b21e9492e023875b0819492632284690cc134766ab8ccb01fe34727ecc48121fe3f622c1c5830949491e77f848ea3a303148e852458a5a29121e8c18107a1490e2998a3080df01bc03083cc9e473c8c0c152419d1616142ac523f8c8616bc29985190f12197a91ec59903b548ee33d843f0edd39f6791850d1cfa144a0cfc19f2473037c14c51cf8c5a473a78fc0f909723c7a877c4bb0142049a0b2c51321de059291bc6890a353cbe2e98f2ea46b07041714fd79e2211047eb87dea467018404650338a6a18ac2ca90ab1e7208c43f1903303f542c630690b09fdf06e47f752318302195484782a50a560a9c32f50b38b9a089c8598524a45f14ac2ee522d81360fba790c6251e421292915c4a1073e0072914c17f0295489e222839d093910ae0ab814a884f10ac21352258b8a12d41f95223a0d23ce2910c62b13d142ae2d885951e7214d4855521f83623e8a7a9c5cd211e06042958f52a43b06dc2d28590a43739b4847920986ea0d3a864d0c90bb947ee8298f38a16b097c17390b493a314d44e850ad8c6e42b280fc5a7203d036e07180da9fab0d6c7ea51238aee448a852c0e521493f463258fd09cdf0e1c73751f981da48228fbc36d23f1117e234845e96d715dc5b550bd8b7a42f22ffc5670bfd3dbe3188f6e8e0316d43804133804604ca3ecc19b0fb1472e01691f6a19f0ad4867517b81ca45ea1e0c3bf078146161b39184a05313d48145051830e41428b5c0bd22d5429e0c890a6a0ef0dec83b4fc58c863f128bfc1a723f50e561ca91ca89b313648c45163873245fa875c39121d5327e2bb8c9e89ff165427f51578aee458a88ac10122ad424615b90908f9f16e43e750458caa4112827c1a3209d417e056905ea0b702e482d4fb78c8e3eda3e6c6470f991f0e32387c28f67193c3d94707815608f488a8706a307017c8c1421b817a086a87ec36f21f944fe05d913ea4330de4895509b8ca2426a7eec36f1fb914761b7851c9dbb00b476e52178ba60284117502d848a40b2246c0f1091948568d085228e471c8c16b5213886a3c22868c263056a4342908c3810909483e0d48054a41b0da405c86a8a417031404752098cb60ac280cc1652032059a903c18d09fa054e09e8152a40b18dc2865203817a028c10d8faca403070c1118faca3ff15ec1f951fd8ba60fc28fdc50902d147e60cc80ed0d6d47de76e90f70c763f328fac5a50bed47ce06191d0a3e316142c783f6a3df3db48df51ed818a0efc83d51eb82ce006c83f51e98aea16140fd51e78e161b928f2c0bf0145022e062808a9d7b06ac75e406d80de01b42c851e3819606ac2f9825a8193032421c51e184ce0072218c3e5017e10c28efc5c5071e168c2c843ab870a0eaa867c263219d47761b88350845b01442414225845a161411251db8a8e423a8ecc7e70d190f0634083c100c23d2c8c551c9a3920f1a8ebc5d70d49475617482d2a3a70c3c2fb40c1818247460308ebea39f192c2348fd09ce3189473890e0a39b1a1435251cb810606f403851c98b563afc1e251c78b86148a8e2c30d0ced470e1f78ef723420c6c2e583f281170eec04551c1869e46341a951bf80b2029c03d51bd86e601528ddc0351ef146e61b883e1069d46de3a38046a36b1254255514b818a452a8d9c27b056545d613d9174a3031c741574203870246020fcc1f90afa080a8d8c26f055946be24a84aca35b04148cd433b86f60cea8d5c37506a5440e0b2910302d146a61e18088a34f19d41c08480a34b03040444eeb81b23bac09751a381823afa814c2632051468618a836f066d) (q (ReplayFast.packedGroup 6 0x462a7fdc1c11ff53e062208f80a56f171c0db8245256e08a2198c39106614c0e2ce931aa523188c98150218c624082936c10b24d94a362d39290a44b1a049464ecd8d023b32210c421244947e60cc91f8a5db1684976503d8c6240f228dc6470a354b9e2d192e6a5af162496b4f518c623d4294ec4bf253948863189220a45309ac91450318b3a40c29b6c52b0a5e148c522534b84824d2a654cca91b1541863289060a6d71ddc3be87bf1eaa15bc16b536988320fb2857c2e711e515162a2850e9f7714bc7dd90af1eb53ad60508eb487570e141d553678b2a14d486b90c726c943662d7853321b14d962d984010bb5436686c8f5a85a306d41684f358b2e3cd29b1c46d13894d8604d80cca6bf12cc456535d8b62176a9adc59711ad3b3e34084f70b9a3b3a976c5c325d94d661fc84caa6af479c09751d581e247529aac4ed0b364d4e33e85bf036a15ca9a8c67d036616642b950d78c56435a9a7c34d1d653ee67dc8f08a69b0e8c2b9534b836e07ea9a4c0a104824d1e2e9902aa68b11b426550ef827643ba9a1c93d05ea23929a0c1b70b8e09141134605870e181299fc3fd13414cf629987ce8c0b1814247525981e2496299dc5c50b46106418285f6a673100426553338b7e4cca99bc2e911ed4cd60ef81ed0b214cce2de8900a59319742ed846525914cbe2c6822aa62f169c78e801d06660f1a983c2ed25d306c41199270a59b16841fac63b07e93d9e1c78f6683b306c411981d88507035c1748282a57b170c986527d8c5a49f23cdc5d10f350cc62148331078d26a62d885bd1351196632c8f38a46f0e142ed8fe707ad1db691b876ca56f464c0fe42d98e560b627ddc62d1f7549ce3d584351e2146962d88f10a02f19ec34387e1202e1f7a870c2eb0366166493947a98c5a10f43d450cb8caa4b3285ac061234941ce2d8901d8c821a1a7b4c2f91e711c4e0a790310e260a127b3c5c50832432c87e83c6996f053c1768cb69d77191475d4f0388d210f431687610f1e3c0c2294f6585f216fc0da90729e074af477a4ebb8c5a10f423486bb1ecd3abe3df8777091135c62288f65091134ae29a84ed0c8219e431687e30fc23dfc3c792b70f7d337605085d31e5e163c1154b6984c60ad415246598fbe3a1c85a42cb8b820e143584275859624fc9838a2b109218b445880d70cb209d44b4826921c212fc4fa89ab087a11a480e8fae84eb1964165893f1162035c13a9307145619044248657058a0be4174891508fe27d421e84691d5e12fc2e980a107324a7475a837101c2092466e902b05ed1966165893f1162035c32b84ad262d15b621f80d70c5a097c07882e90cb2123c2b8856d1d760b5a13ac2cb127e4c1c51586410cf218b432b847f13ea1a2c21e84690fc22da413a42cb856a098c9838a2b0c82212432b932912d20b2c17c891508fe27d421e84691a5635c4757c9ab1f5e4ba478187e09ae30e6425f85d301423cbc757932e9a5722c450484ad01e234d40908e6285974ca44b488b1056a4c1c51586410cf218b432b847f13ea10f42348b690d4a3da448a85bf036a3c243f087df0ec21efc74382cb1a560b5417588e904a63b7a165d2b5059635c41838e229ed3195c13189f508d24c1c352843d14561904316868b0fc21d843c792311dea2884295852f143a18ec2d08f68a66316140ff532fa44e128424e80f70c360074996c17d05494cae3129301073a1292994c269252a0bc415a860d22a54c9e2df8686a64b16ac991c24103f94c862de8686a63f14bc3e6531d8b4a07fa98dc52f2061146e2db851aa633038466f530f85f2410a983c6530d324c3c25e9306a61f4c3c32b84ad248222c449f80d7262f11fc4fa846901be33d294ad0d304d20bc415a82a501be4a52920c2f11cf204849205315a61a1dda987c653261e12f434c9307a60e4c4e2e492eea62306d416b415b8c76056c14c5109832a442232cc25f0c5a1ddc3be877b0ec21c447aa845105060b5c32c856f0f754c3e5048969116203c434c84ad0cae11fc4fa84691a6a442c090909b260d4c363228469087a1dac3c7845b1fce3bd2985c1b704820f4296ec46925b94c262ca8572a60f288c4d589f5239e28828b5c19d22d54c160ce825aa607184427a8edd05294c06135801ca5ff163c1ce839f22a20072456c39925fd221e443832911594bfe25f84a087eb493c1fa4287850e189a97ece750ded4bee016802b053541d62de838520e912f625e85cea5f3023491981c71e2548562e1921482c33c6c73b415b82c2056c0c152158a8a485474b52f78142089297ac0f92469405e3df8775202d4bce2e284190bed17fe33c85fea5a702847c852a19e964a8425150cb88324b4c975460b8d02171c76745ff8bfe182c3df8f550fc2432a2ffc56f0bfd4bc604e8070a43b171c90e521ba4ee12f490d52ef89821562976c5450bed4a8622292a10b214bae2d1841924e94ba61a083431cda2882973c41925cb0e3c1e552e382de4aaa970c4c30b9d4b7e0888bca9d5710047558e84a0c3172429147a98c8a418477a43ab8f520eaa96ec5331c8d493e017802d0a250fd692783f49ed33da474b4f6f887e3dba93ec43d24f9403e21e900ea5b70e4c1e64d1b81fe346a96cc655054940be277902ea5af3c4c96ac0f51e294b4e8c183f0a5a3462c04652cf8b0e189a949c0f92525) (ReplayFast.packedGroup 6 0x1e842ed85dd01723dfc27f8365004e261441a89c908f23bfe1c38fd69de7081c34a8a1113ca265c7ed89fc9d1b081c34a86291d1a27944cb832913fa11a421e9041201d3a3630a82dd040e1a5483985950b6214d43f18f7f0f4213fc2ed83f91d1a26144ae8c2507464d5494e890a9d1b081c83987e31efe1a543c985351ea211a44c54c25a67e2612208c0eb016e104251ecf4d0fc21e3c3cc82070d2a1854306931f25023f1248dc6a304e91ede1038469087a11723cdc5c31fc91e5e0b78181263e277a3c9c64120e6414c86b47838a721ef23b6d08f121d1d463a885c30b9626da3a8ca3f0b8a26ca35cc6491149182e233904888b7183431c863b0b46184430791df08320e3c1d885c516d2116c87e86b925ce49342fb445b8c1a2da40a483f100d24a540e443b18b8a092c2fb8b690d7208841f842918ebe1e0a103c6390522292c34c8206852318e43068291123e0ec417c879a8843033c1308f46876b12ec1f743b18c720a4448f89e9040e280432485bf1e121f843b586a31e56289a167c39920e212fc08f84211f220eaa148c639059e26e430983b10c1a1a5410389e905220ed450a9383144e3f3c5b48a4102de28047cd83431e563bcc28d43b593720e242de867909da3a143bc85730b3a1db447842cf840e0ec431c900912e227a434a84ed0c5210641da8a15087e0e3c92b80a1144e47f41a08a010c92119c22d87690ed61dd491d87e120461e7416785691e110ed61d8820708324a721d8c639133618e44f486950652081c3148fcf0d4628047cd8a27087a119c8208f2a852318e414888f1036625c40d89009123d0a4617a82070c720ec448f82450c1e184490e85c70b4a27a41488a15087e15c42b281af0d2a18a40fd81ff029a01cc305899b076a47d4295848921861402305c329207640f21d8c639036a3fcc4b842918c7218343cd860f0c22081c31c81b5123e06cc478921d073e091430585a50b8e06bc31d83b105224adc0fe808902f2060402880c50aba47d21d8c639040e06bc0da891f036623c430885a50c1e48744f486950c16266c19482450ae2159484681ff029a01cc81087930ea20ec23b6c24505ea0ad47b0811b06211d4e375871a88c71db423142078c72081c4f443d9898e1a9216ec2f105b90f462338a00875712cc8b142078c721e5c1e88639142a0f6448d8a3d0c721a54103899b0c264e0a103c5b10b2a19e4276832907fa0e1494f83ab0e921d4473a87530f6e3d341eb820714820d04736891e947b16c434a863b0c7218a4309860d147a1f8c3f08f7f0ec23bfc25a8e8d1f1a266c46383291ea214ac2968a411402172c21e852308aa43f427184e11af643ec085919318493bfe31c89b8947b1a1c32486391401246e31c8a468f2f47341ec43d187b218e48e683d107b218ec31c8a47265225c448d85571482191c34a852d0c7227a430684bb16d205bc78c8e4b0f2e0be43ba891f1cee495c4cd491b8c720f44994897113d2218448d83d90c1a3f3c48f8a0105f219247dc899b071e105c25d900316d1246e1ec86390b6e16c42df8a3d1f9e246a346c2f90d190f4631c89e907b219e434a84ed0c72291c4dc85950b660e241e889711dca06bc77f8e8487a31a542ca84ed0c720e242d993a50cf21de43bd857326a24d4c3f281af11e2247c7a6824107a229029d2d26b118d4e8e2d8868ca74314b43e7479ba52a25c21ecc69509da18e43068a4b13d2291c970869b0b2a26e451385b308020f6450a84c12136290429693650f621e643e78a0087b319ec1c48e850ef21d542b983d9035e02447728971036a06cc48f879b11e14e7e0678eeb81c63baa801c5cb02fe0fcc1f6809f2005160e97784c10b054e762e38ecca7370e642525399a53a13848b14fcf856a3f3a9cbc39309494c561e584b2a04f07041e84fcf8c2a183494447038e061e141099027099d28de011802708ad278e34d8274922f133c26580e9016e45da429c6431f9e1f32427c5c7049617da34ac63b13ae18e451b884f147618344298695122e28bc26084c3141626bc4fc89dba62a3a1248bc63b0c7228dc4eb89db04ea213c51d860d0d3228cc23986290c8614cc32e87d116d21a2497148538c76213c51d86930c76213c51d8639146e275c306909b0b9e28bc34c89af1466473c4fc484f8c76278c48b85bf0c7228dc32089d713b609d4239884f10a609bc31490e70d0e1f843f2878f0d5e3d6c33084cb033203a405b836b22ed278e31d89f90c7618e451b864113ae276c13a84730c52185421e845d0fc23d3451792310f921d9c795445d8ed611724edc63b0c7228dc4eb89e3147627e4807876b0fc241cc4ed539385f2084a909d2130f5541a61c4938c93c718ec342939293b71a8c51949d38c8241a483949038b6616d448149d193a6278c29789da917b274445e539593ca27a429a89d6a7271a6c51d53918a6614b451b496b92ca25744b58f6f12a94e3e1b98352a63b094c98e519986fe46629c6c5bd1fad4e2e1cc8eb49cdf167c03b8e6e9d330fec74c53898c9e19da9c3c7e120e53a7e31a8e9ea70b056c152538389723e329c0c1bf24494dfe02a837326fb0df41f7537b802e03f29bccef520a63c429bbc05901254dd60f791f2a6e7189c24b80fca41f0de401780bd241d4bc60e092f0a6e314ac287536f871e10641e3531b8bce)))) (q (q (ReplayFast.packedGroup 6 0x7363f087110fc61bf47bf859d0366097c1738633029e40c40eb8281039a0a142818367032e3e2a3cdc64920851e5e0858c128f17110493446ff8b2e16d411986ff24e11e0e1b883528ee708c4112463b8c9618ea3b8c0d10d02161c1cf92ca8ed31a0496784a48bff10f432485fe876311142bd83b08eaf03c47ff475184663cd239ac4ed26110ece0628ec8875b0ecc2b183ac8e5713dc27a855c8e0703bc988426d834e059a0e2c26d038a0b8a34ad18b010d18ee2dc8f008c730e7419045cf8c12180417c872b1e8d166e0a08a2908ce280a29bc18101424a7475e8224897b0344016802b0531121e20d913687eb034406f829a87630e7c1c983f4840f098c06882b516d2454c06f82f5270a4b1a0cfc19b033d034625e8207090e19141d880d10d2a18ec306869b0d3209d49708f2b0ece1f2432284691dea435c93089b7142217244ed44bd840e121c1d8846901a21a5431d86390c521834260869b0d3211fc25e909b0aae14dc29a8e668a6f28fc16389b68a470e3c9b444a9800e0542243c207076212a4243827489ff1a6450844a98a46081c1d8847301a21a5425489ef0982426c27f89fb0c864d9a291c207076203442548e850f0e1e047d8840109ff1a644fe44a981a2442c4d244878d3603421d8c0d10d36121c068860d0762173c4d043b1890e273c06882070c7618e4314869921364e544ef83b10f9e2712243c9cf01a2081c34a863b0c7218a434c84c313ca4e544d089c50b2a4d94863847687631a243e8847713890b1e32283430b720b1a068c3b101a227b223bc6451e9d11d62dd851688bb1694816445b828a0722226c2f511e50ec61d880d114090ec610383b11dea1f243b3900e888719147e943b1840e03444f68443028209d4306869507620d0429a8a490a5e291443288690a7214dc1378a050c8a4af47e987850ece1f2448b92488887081c34a853501a21a8c52443b18a5e14d45248a450b864db2192c52b0682418206ac47701aa115a167c64123f6435a163c52f219907360ee80b103ad04fe05c80b303b5034633c82070d2a13b431d863904de18a4163883510620b3c4d085bd01a227241c48325272a279483985950f26274c3f187df0f4a03b47bf87a109fe14042ed85dd06ca06440e6813f08061dc2192c2c7040e0c943519363139d0e363b58f3a864b0b1c16789a101a2272410386410d2a18a430693210fc21dac3c7865d0a5614bc4ef86a30b86273c291834120ca2712068c2cf058e034410386410d2a18a4309860d2706273c1c687e10ed61e3c4e28a3d08da277c3c9865d08c22794295879a859f034434286390c260c949c182cf0d490c961638831106a03441d082070d2a18ec31c862913920c949ca89e520e616542d8879313a61f8c3ef80ed1efe1e843ba84ff0a02176c2ee8365032202e435987390656110c1c58488864b03441c782c7040e190431d86390c22183c30685a30d4610648ef89cf090e257415a8b690762116c4e2816f12160bd4833846d0b7e0be422e8702858f034410386410c7618e4308860f0c1a0c9422685a308ea0b1c4d3838f0832477c4f783b10f6e24443f09326890f168c0dd84ad1ecd0b1e309861505ba0b1c167895a858f0b1c2438a3d1365121e30982ce858f081c30980d1270609d432082c70a563d6c3e48e750d0e16fc16784a8858f034430885c31d9a183410386390c264e0c23f81410c8219e434a84ed0c521dcc29181490682121c21e92bd1fa61f843b486870d161dbc2df82c7095212fc99d8e2e89533f3c4804487934a20e49a7907088eb113410386410d2a09bc31485bd0d4609d40a086870fc21f943c786af1eb6198429b85390f6e20dc41d8916889b1a1431c86a5064a034410386950c264e0c508879308d227ba192c4870c521a5410380d107420c9422684c7087e190431d860d08f21e2c3ae87ad0f921cd42548ef50cba11d423b89fd0b2a16c42ed85dd0a02063c05c840d0eae20ec35b44a98a6a49844db85cb24ae27f448e930d0b7e1f84788444d887e190413a81410f2611e442e88590eba1e043e48451089a3ec42678f5b064e02dc0718782890f034410386390c52246c2d1843f090e190434284c708e611fc25684791cc61d743c084c5089a4d641c7925288f31e1c7f543258b7a081c3208f1b1d09034606886a3064a0344103869509da1854309860d130a166c23c82dd075625744d0838d070a1f8c9a9868916d21e5c4854479840e273c4e2846d130a18e423f86410d0a18a430684a91392398c7d38387098a1ddc7eb85c50ed61e3c2db90650cba3f9c4ef438d840e19047a686870b7a16fc4cf8fcf11fd0c961038275028203442eb86410d2a18341c6832508f2166c1948f6f1f76283c3a88fe913dd11e61c684a9040e050431d8639265225ac51e847f132a390c7e782f911f90c96103869504de18a4192438d8c260eac1038275028203442eb86410d2a09bc314860d064a25f42cd83291f761d444d98fe913490c9632085bd0d0e1f843f287610f1e1abc51b8f5b0cc239fc29b85391052245a068c6850c720344352414188e609d2068c2070d2a18a42638e8d1de641cc2ca85b10a6a1e4c4e987e30fbe03b47bf87a10eea13fc28085db0bba009c0c884791a563d441928449028220a44c68489091648341c680d10d4d11e62d885950a6a) (q (ReplayFast.packedGroup 6 0x3641378a1f15fa09fc5a5817104ab0bf4593417195c2038c5618023016a1adc3658fc7150a2ec41068b64826304f4374802316e2095414f8b130be204c4593830d15c2038c5b28189006608240b88fbe9fcb0bfc5a5467189ea13ec0e581d120da2bf2098cfe70ce22a147f48a6300b204f4374829f162617c4019825516e23db401180e31fca042c57e91bf030e1adc37186cb012a0fec0984fe985fa13ec27a904f15fa0a7c589813d0dd21b445a5827f20a2072c87a80611586033c08380d901c63f9e1848ae08ce319c47e3c0291d93017c78a4671853e2c4c09e86e90be206a457e8a630ce219d617e8b4a835306a409e8f6d09ea13ec0168a1f02ce413c14481cb14c62d2c088915522ce2b0a338c1d520a117c65b884f509f602e405680b3164e2a145318fe7209e3fa45a58afd0396414212ac35904a904f614f813c87d306b433a8ec884ab13d427b8b7106d23e0c5b98675231d05c627a84f70bae17645bc86710aad04f65898b77027a038c08e8ae0827b2d94378802309ea13ec2f8825516f2408481e8171027a2bf40168a1f034a059c1448ff316960fa454280ab014e3f1a1f4c4f709f2459c56182c912da14545b783e906ad095612a8b6500661bc48208afd027a05c60b88125150941060d684f509f600b48af80551d920d645b886b3016602e47e3ca63209e2c9a2f8c189031a2c9c2f88b7884ab13d427b80512082061c0c4818d15fa2c9c5bc82551f8d4106052805116ca00cc37884f509ee1acc8108b79231e457c33a8afd16e604f41b4817116e202fc542503d80660634359503b80660a7c58945f189ea13dc33885f0a05b14bc5bc502186b20d8480ed12916dd4046311861103d20a5c8374fff8cae3ff627a84f70be13fae0f991829fd3017c87a4fe780be021a7f2c1e902ba2d2c0e5810f00f13f6e05a9357046d3f4e5a28b0904ee2d8a78dc57f0b1208ac78d4a7d815202d453e4fcf81fe3d025b3c4f509ee1a84351855695bf2d9c56f4d038c46340a7e2c02b22cd3ee60858a569edf1b7c0974f63929a3d4646582e912e53c664b990af129921c657d88709de73bcc571477f8efe0db41b58b848eff1dfc5ca4efd89ea13e48934ef395aa14545784e8b86ce0db45b94d2b94c629a42258a509a074b5491a4b6da25e2a5254dca9b165d275627a84f706fe275257dc97305d6232a409c813048b042c0808a9282bb13d427d8f1880cf019c1808067056a253450f815d0b1213d457d8e8b04892bee2c485771df92bd6028842901112aee52a8ad703a22b4a55cc1a1030523e655c8abb03a2294a409cd0315291ff60ce87a2848b3d8c4b940679f722db40ae8afb048a072c7c5806704de0bdc07091210bde3d4402692d680cf3ee431186112472019a12bc191032a2bd2033c24503962bec5b6815d0c3215fc2c4862310260bdc78982a51e2a019c12b822b11f21e8c0d08ef284af13dc27d8256848b3ee43088245129a433c47942459f722db4122826f02ba18642c4862309ee13ec78990d3054a1ff40708f152242019c0d08183049634aa12bc2570496060a122c6230c320a941378afb1f722db40ae857f0b1213dc27d84f905ee03841298245224200a40d08183202208aa7a8c6190afe188c2bb85f70d3e44943954afb8c4618640ae8f6f0b123a2c3088fb90c460a542bb81fb11e6253427a89731ea22bea7dcc6190c4613d47dc829d05493ee67dc8fbb8c4618448a94fb98c32188c27a82f51f633b7415243bb8c3218442f7867686730eec19c425589ea13ec01681a304aa059a7c5c6190c463dbe12b824b0f460a925b6c15d09ea28ec27b8a450a5e1a7c525424f96a22b72122c5890aee07f4122824f0f45057627a84f71492057451cd2451475057651c8b6d02ba09bc30c862309ea0a9414e80e122412db60ae8a390c32188c5b682a49ec73d444798afb85ce2bea5b6c26f226228e427b84f50aae068433786a10ab628ac1bf80e116720c1c8898eb5227105760ae894d1472188c30891530c4613d427d861105ea09b491c415d82ba29242bf858909ea253417a88f316da2cd41198921044e08ac76e9183161207445384b6d9472188c30881e92471057651c86190c4613dc27d8611129a0a547b1815d16da09047b3c18305492db62c48e8b12e62d8c51c912316d93d8e51c86230c324a441524a39856a253418084f709ea0aec2ab8a4914720ad450f8b6301c241327a8ca3b029e23ca5b6cb6d05922b427a7c27b21493d1613d8b049ddf03a40968eee9e5f0bd40b349b58b5e16cc4da4a9b9536112c59348c391862e7278dc1a10f45290e028804f0ab528e627b8a390a6a14b45214a3989ea13dc9218a3883d313d427d81e91e33068c0b3494392862e72782caf122c22b5a780c1ff02cd0f361e6833c9de72a445b6820d16693ba61be84369d930dfc3954eb5929a232c06b89ec9d1b02bc071810b025d34ae2e38f0498270df47b1451b9e9a3c5c28d4a3d84ea289a51bc57523fd28a63fa82ed101d280e2d485472409276e320862d028211e486e49d3882e0fba4cfc385217925ae2de901c92370e247eb47839e5e1e0c75a4917a44e3acc91545498a924aea16ec26505b923fe2d58f4490bb022404785a523151f6e1c783bb062a0fc23a4c7db0e9121660ca8ee88f6f097c8ea450385d63ff2140c1211e91) (ReplayFast.packedGroup 6 0xf0c574428b95e20a2c56c81990e2a2b941b5861909ea13ec27c861124322b9c33b80ed0cb61474808904f03d205747e28a5515ba072c19e90fd156e02cc1d08ae3021200d4768451d8afe15dc78285f7148d0a2e578871515ca13d427d81a5143e450c0b3826f05122a5490c8ae701ce2ba414583c323250a2e0118add03960dac2c4857714aa07fc0598111210240f43658ad4839f073c5134119801a04641458873001a44ac1bb84f707a6147427c84f50676224490c86190c2226c48e288b491232e341ea8b8290e713dc1e9851d15c60f54439428b82320a2c0068715001a13d427c833b012215fc2c389d507e22e0c27a84f711262244296852f112a1a7c44b428b82320244006857f0b0e13d427b8341051621cc3d1871507e22e3444988910a5a26c444a49dd89ea13e419e8b8707420f0c8df8a66911f1bcc36645f389ea13dc2f948738e2a2b922f9c5f31f110a2e1a08119012215fc2c383f907e20a2c0069219068213d427c833b09ee224c27a88910c3218445788ef30a5e225c14f86768517161c1a0857f01220fe41f88119001a0a2c4398885823a2e62439c3c30f46221427183f9111e26c42038894851704544ee4119801a0464439828b15d214c627a84f913850a2e55b8031012218642bf858709ea13e43088a550042204c053810924322ba456e8ae71dfa27541458d7d15ca0fc4571833d06762b6433b83d507422bc4076865b0a6121ce08c887313b9286626084ac93bb0034048802f1f51275627a90fc936315fc2bb91d290e7047400684f509f2270c5cc433989ea13e41bb83388233045408c8aee8e2b0ddc895411982321c523d1c4f509f20cea38acae9092a1c52298c4f509ee26c44d6852d0a621ef238ac4d5095919c627c800d09ea0cf22f8d1ef0dc10c262c3857726290c0e1068706801b003406f8aa484ab0efc259423986fa12120e7c4f509ee28620a8c26f01c104c62f7855681a70efc9054079856a0382006cb770262034c006807913ba46bc5ba413196ea13545bb407996ca073c531807902a22c9c0988b3b01ca3b4c08a811b0e2a2b0c54286c7015608345d841cf81a600340828ac302160c220a8c0d3001a0544531810b02222b841818b4a82a30c3c069800d15c2277408693751695034e0988b3b01a606540c88b2720222bf203cc131167613d427d826f04f609e457e8b4b03e605aa006c1cf16e204c459d80e501a6008c31184f70c2219c412a871b0daa17c43d18a8500621acc374807915fa0a6413d917b01b22b0c006815102aa06a453181d1164e21ec1578fff205901e60e78b710be2008c3388131167603943d18a8500621acc7b682550daa034c2bf858909ea15dc27d84f9005a4044593823904de036400580cf003a2b0c0308a6300f2072c1368edd16f217dc58982290bb2082c43942398262034c8088b2700622cec072802309ea13ec14e913102d62c4c5bc81cb04711e8e0e78b710be2095436a867102622cec072802309ea13ec3d18b2713aa2bf401691671586033c06c826f04f20a74898816b16962c4c5bc81cb03e640f45318f6d0ce9275612a86d50f462c9c0e78b710be219c40988b3b01ca008c13d917b01b22b0c002800d22ce1acc01486e914c607440a847a382622cec069901115fa45ec08f8ac28be302e405b8b27061e2b8212ac1cf16e21bac12a80b9015a17c45938a8516261c760ce86cb843a1e8a12ac023039e2dc433881311676039479f8033162600140988b3b09ea095414e8afd04f61fb2338c35906ba407212ac26f2149073e12a8ac3019e04c459d81cf04de19c485241cf84aa2b0c0678131167603940e780d90dae1c7433882ac8ceb016c0588078839f09545618131167619c407280d3004613d427d827b04f22bf45a59011226205ac14e81f3164e2de40e58b1314c602c40199155039e1b0a12ac25506130454570425584aa02a4184467189ea13dc0c28199032a2de459385f306fe156a12ac13116760394097813116761b8c372870b04aa2bf433a826f0ce119d60988b3b01a64044593819501ca008c27a84f709f613e4898816b053a05a45bc81cb1626014c849823716de082c1a883e1150919c60988b3b01a6095457e9011164e0654371871901ca0ab21f4c7cb0cb90956371871902e303948ba413d89ea13ec13682f5226104c627b8131027a2c9c1868ae101c605c41f486e304aa3b045bc43e9816a04ba184cb7702462a1212ac13d164e065c1868ae1016a038c81d8023039f408435b413d827a3f9c0b8c1710262042c53191ed16e904f60b8813d14c606a60149110827b04f47b6825503522a1402c8079039605741f48afc835309540e7813d03522bf41848ae101c642041f4c1d50ce909560578fe6839f09bc50f8afd04fe19d20b8c1cf15c204f47b68ac302e2298c082825506122c9a12ac0b10ce245520e7cac302e2298c09e8f6d01c64454365867104aa2d2a0b8cac3019e40ec098813d0da2073c57089dd01c603641378a1f15fa0fa40b8818f03262c9c4ea8b7887d304c45b983e920422de25b9c0c500522dcc745835f16f22dbc0d68ec6839f0c2459381cf1fca1b2e067813d0da2041c06c826f04fe287c57e41cf82620314014813d0dd2039c5b9837d1daa3dac58981a515fa0bfc5a581cf20a105c656180cf027a1b4457089dd01c6))) (q (q (ReplayFast.packedGroup 6 0x13f453d8515061607a65458a910c3213d427b86110cee29fc32d8a2c839f02a47e384d9151d01067e381310afe161c1fb84d900523f1c27d805f09ea413c0548a7902620f4c543807f152201040528a8b039e07a453d819d00a907a6005831309fa46143a286e90e7245bc197826f0896038453941cf9f8e13ec02f84f5209e02a453c813103520f4c543800b00fe2a4427e85890c4613dc20e841f039e0a7c17e8a7b15060b848c285150e8a25b4374916f05ce481a0e7c0a91f8e2a2c005805f00fe2a4427d84f5209e29e427e86190c2219dc53f81cf0cb604b445c413181523f1c08c83df151d046627b84f923b901fe1bf85f280bf02d405b8a7d12822cac02f914b166101ee27a84f7026100361b08f3e8017003490c800d09ea13e419d811909ea13dc27d800b00fe0614209807b172a0ce40cb8193031a2cbc58c904f03d20cf40c1407b801a0a2c27a84f9138601ea144c4f509f62c2c8278af280f701fc03d818d0826002c006828b1dfa046422e8b1709920a2222ec29f001507a689e81e91f722a5a19ec4f509f6059c0f4915f08ba22d2144c043007e061427a84fb153229645798a1f02ce09bc0e5810b0ce101ee209807f008600fc0c2800b001a0a2c77e811909ea13ec8a08ab5067a287c0b3826f0512072c5b1810d00f629c4338d0812329104e03f800b22860cf614f8af286732e540c98b0480ff037c209872b16fa01fc08c800d05163bf45c280b7172a13d427c915b1556008c84986e3067a0f0c5428a6880ff003427a90fd001a44ac006828b1dfa1dfc209807b14d2002c153833914ba19c41d08119170a02dc27a84fb00a6037c8ad91390d66042c7b6807f0396059c58281d506022d42209c00d05163bf408c89d50232104c005800d05163bf43bf872b14ba1fc407584f509f21b0c01186b31eda0cf4006828b1dfa04642648b8b01d60e841e18a6702161c548df812315111b0e08c8413099200341458efd0d8514c63598f6d14c9104e00684f509f221b4006828b1dfa04644ea828b001a3bf43bf800b0fe21cac52b8a5d023203ac1538a5b0a620ce420986b31eda29944ee8efd01be2aa454983d514e6048c559441394ba046407582a70672011c3ad84128a6314c40064a5b8516003477e877f00161fc43958a5d023203ac27a84f90046011c35b875b0dc62a144e18413801a3bf453384130bb20c2c52d4a858232042c09b4a5794ba046407582a7001a3bf401784f509f20cf41e1914506721acc0238f6d0eb610345338a650d862b1408591bf14ad2996080919a8673008c01280210672294252ec29f1185225607f889493ab02943d1914500be46a23f8c00d09ea43f408c800d05163bf45c680b7228203ac3bf8b83006a01ec538802113aa3de203dc00d0a620a2a005c00d051613d427c807b00161fc44e18a70912b033c8ac47f1801a0a2c03d800b0c32184433b8119112a3bf43bf84f509f20cf487e83a1078629945348a6714ba00d432d84c9016e037c52880230fe101ee54281970332064c590807b15ed2a165a2819503222cd4584807b81be4042005c07b02322254006828b1dfa1dfc00589d5023202bc010800d09ea43f48dd8b8293ab046408580df1569002e08c800b13aa042c06f8a9c93ab00341458efd001601ec08c80af004222543bf89d523762cf2005c07b023218643088677112a00341458efd0efe002c54280df15552a1608c80af0042003427a865b21fa3bf427a84f9067a0e8436187f1006a277606f8aa68fe313d427b80470eb6104c9c88a408d87037c554400b80f6046405780210c32184433b8895001a0a2c77e877f02162754005865b0fe23de2005c00b16f901ee08c8895001a0a2c77e877f09ea450406f913913ba2d0400590fd16f9002e0cc8119021602bc010800d006a424c36180210d661b4427a84fb09f244ac19e8053074201ec768800b039603640b38f4493bb0464006828b1dfa450406f9139021602bc0108895005e132459f81990e2a1cac5bd90930d86277452bd16715111cae4ea800c8e2b0464085800d05163bf40578ac70e2a27545bd471580b6008427a84f921261b0c436807a8517003438a828a879b13d427b83cd0e5514760d68f42879b0eec2ad433994ae450c52e428b801a13d427c85770516161c1e6428b8232003419c828b016e2e1a145c51d173a13d400680df21fa2dfc01a8aaf00462e3c19c8b87051604648ad91332142424c8fb818d16860a7c58d428b801a037c28e833902322e741458a63959203fc557428b970e15fc2bb8aaf021a2d649ba85f706020a2a4e6cac902062d62389c6330e25272e8f382369363196c6834941816a02bc52d48c3806a00cc58a489581d622460748b4090e74aa45d847a3816e4592297c9cd0a5e272a145c6190c2219dc50d88c3148d0466145811b02311b2e0ca90a4823314741458119001a037c54692191dfa2a2c5398a910c3215fc31185770c220c1c187830d15060a5c2fb8a7f0cee09e44a0451d8f460032145c119001a13d427c8a7706761c5406f8af115ca0dac54a851d14aa02cc365828b01ca039c56c920f15cd0a2e1458ad30e3a2b540198af10326009401784f509f21acc7b69167156e21b48d646cb8a3a0a2c017857f0b1215dc78285f7157607f48b386ca90db0e8419e46cb94aa204c436451da326) (ReplayFast.packedGroup 6 0x214419e85950f5a177c1fc8407104e16ac1e5401f8026216c42a801f04661fec93d82f505ca0bcc407881b05f206de3e28f550fce4e8a00fc01f10aa16fc0db8861074a0e9c3d643a58a16004c42d88550b7e19e4016802f0bba177c29587f1107e143c22e88270b520ea41d287fb164a402a285c01310b6165c2cc88270ff649ec38a886d1035117622e88330c521d742ee85df0a5620fc41383a9201a20e20dbc01310b621542df86a1067a1eb40db88510c6e1176016802f249e14442c9922e867b004c42d8e75234a20e20dbc59510662124017804d0bba13f441c847d08ce37aa00fc7f50026216c42a802b005200b400f81b7060a0c2c149880f04fe09ec60441b7805206dc11987fb24f60bcc17a83011036203c17c827b181506de0158029005a06dc0fc8c010ff60bac514881b01a23a720dbc02906022ffc13d8361101d007e009885b10aa00ac014801f177606dc40d850b101e28a413b87fb17720c2c93d41b7805200ac17c8bbc803f00ac0148305176e2ef411982f90ff60bcc40d401390aa005401580290026012c3da801f06c2203c3fa833d03a2053c42881b71066060c06b8bb504122ef219ec33d0d3e21843fa802b005200b402686a3060e212441c846d090632f45fc810b1a89104e06b8832867b1a7c19e801f0f6a00a40268861082607443518833090a050460a4413867a2184016804d0d46212441c846d0906369219ec7b505ca104c19e401f803e0b9422e833d867a203a22ec01f0f6a104e1378a28803f21542eb85bf002a004c016802f00960d84407801f0826214443085a1036e143c320862f0a26060c295860d0c2a0a94153865f0f920e9e73a8f1110710e0e12f8f64803f0d8440788550f6a06c42df86790b3a053c7d1845d0df61d04740903106ce0e0c3f4802b0052007c016869f06020c1c18288611b2234fc65a8bf50a720aac057810b1e810e0e1c18029005a00bc6c98bf70bea17b41d383cb104d1ed63da8029005a1f043fd47b58ff61ed434f88608f6b00a4016886d0f6a206a436c64105ca21547b2825f05ea203a42ac015101120fe016802f25451c56014802d03760bcc876454981ae49f22a2c5c30a9106de2d081b68a1700ac01680d105e23a720dbc02d005e151200ac1b7002a03e47a481b6802b06dc38a87fb2012203c2858851029e20cc00a802b005a1fd406b8cbf0f271a84256450b802a18dc3c98827036e1c543fd9009101e20cc01580290fea035c03b8bc507ef1a8425941b7906600540158029005a00bc025804d1efa0fdc40787f501ae20fc3fd81b71f0e17cc985932310b621442ad85ab0a16209c1948cec907f1fd4407802b005200b40e582f7196e2eec42880770c6e209c3c9c02d005e169c28946b18b6217722f9c02d005e1ac2285c52b0a5a17ca1fbc0151efa203c1728e8310360b9c1fb87fa882700bc428850b10b5005600a8793005200b441387fb036e4c9200ac8610f26209c00a84130fc221b2209c83310c21e4c4138361101e0054320862d005a00bc025804d0e821e3c41f825d2462215498188510826169c28786a3117120fe419886106c2203c3c988271282206c3c789c30fea035c172871103820054320862d00960134142814f04d22144436923109ea104c3ef88550b8e3b3493f883e938720cc4308793104e2504741881a92830d8440780150c8218b40e5867900520b140d982e704be21b43f087df1d0e0b5c07787f505ee43c43df843d107122e62958f5b109121b6014802f20e625ac42d92e710591e4e4308833128222e441988610c5a21b400a8641005a00bc7c3885b20e61e4c3f088510f1e16a49b8865c90db21b43fd48b9809a218441983a1005222e42428141135b12cc61648b990c220cc45c894188d220e245cc8b9005201342408c2c917300a426e84d5185d21b603b87f48fe3214429a885a8f4739fc3bfce8f12d51d161258f068ac315841e7473189da3dca395ccad17da0414686471585e60fda376cd4104fe356a00ac0150d2e219a362ccaf2582343a361cd79253632ba358c637200119c61828f068ac30e3c21b4015802a219a25ecbbb194a0404647448981d2334200ac4bd002a174400892ef01f9016e05091f1242d0056430869910b620cc4f18833009200a400a802f0096013426386710eee016c2af856124ee39b490d8ecb107e10fc73b8489104e0e0c961405b906619c43c2804d098e121423986b10a6a34e40148c3100b600ac67c8105005e39441028e4709964674362873105f51ac6016802f211e1ac42c9850f10a11ac6025804d10aa214432190d90826101c413467190661e3c33886430a663d6a338c62d0a2a14ac2f9d08f10a9145623b8838897b219c140927688bb13b435886f71f45104e016802f0b4e493c28786370abd0fde120927a86c3098c15a84bc867b034413192fa867302f49824135939604d2189c0a30032005c034806b1dc24abc1a8428b843a45f48b58521240507a685386ed22f5073e0f08ff0826312cc9cb84ac82332cc40558a8c80bf0f7c08c4041808202bc0548a4f024a29ba020c02900823b243d1404189f6017c27a904f0152002c30c861100fe3f1c5488a7909fa04c45438041039e2a2c145829f0cee29fc0f4865b135a0d0c4fb428b81523f1c0e78131150e002c02f807f152213ec27a904f14f2)) (q (ReplayFast.packedGroup 6 0x14c12d402b8056254c4b3402b80562544200894e8be317c47464aab81e249ca554c323005108fe0c7823e954f03c45274aa5a32203f24abc05308f9150e27e83670a85122e743877501e21234245857112ad2a762e290fa95330ba41c14a9781be2a42549cda11c0609ec66c47978f2e3362548d0911dba2a2a2fdcfd10a6617ec5e94771873a1dc2547c4bf10c12a2e13182b705312a26296903088b319143cc878f205e145c22c865c950b338413d8da69507329c0878bbc94fb19ec9234a7b81f22002538c1b10dfd17fe31a825f0bfd29be0d381ad05311e0e3c1858f072e05f490b4a6984be1cc2117c181045d0f7e1ef84c494cf074488a4a65819e3d3a52ec1a1017a1fd252dc0a722a914362cb87a10a1a15ca52cc0b70cc219742858ff48acf15a42b38eae94af13d431b8626949f3f8c3454a2d8b52481237dc263052914a605392a90df508be2e58529069a028411781c3037e0072345c7e50d161f949d18a2d0c9227f2516c69f0fca40d4516450381e2140a169c60905a528b63458649140128a626384ac941b066c95649e3884a44da4eec37f0871276e09c801293ab08cc928439187220c824e5c5150c6a10f494b41d98b3207621d6c021004e0eb24e1c7cf1e2e3eba1d6c4070759255e30482d683b3008401281d88023004460949418022340a48bc01125a91dc60088770920700448de48b98022245a29bc0110a6d21ce008900290db00449bf486780224c5a430c01121c9216e008930090ab0044759485180224caa424c0112541210e0089284907f004478f483980224302213c011084d20ce0088f20905b00447b5482780224782411c0111ce120860088ebc903f004488b481b802242b2124c0110491203e0088f7a90130044761425980220962400c0111ce50e5e00883968ff7004478e47f980223c523eec0110fb91fd60088ec6803b004400e42c380220b0a3f8c5bf0e251fa62de86490d0e3a3c74c45d18ba217240c147c580220df47ab462b898e276a208c369082117e606885f885171c7414540d58c5a0352163c62b058d1f062d893788e271924909459d8b3a1c4a0cfc0d1033d07e61fe81f88f6b1a0c7fd43cd86fe0f3217ec2fd1f15173e2df85ce8e8318b48064487871e121a07ac0f525e10a0e31a8282890b033c2424339843a0ce238ac4bf27151c3e2d889028df7029c9bb43318b460cc214ac0d105290a6e068829a852f034414b463d81a218f2123c24702f2089233ac67d21c117e613191528507097c14145f38c6a40fa2b6c67b0ad915ee2bd92fe8bc3168490a45c1804e3f522afc597253d14e60ca90f88a6b141c298c51f1f55141e0688506841f0ea410745158c6a412a288c5750af60fc2285c0eb01d21982060cf8d21c60e4c7ee8f5d06e20dcc76d83c509d616ac0604485820e452214cc0d10531117601180b51f9d115e0e981090ce9113e0089198886f00842984433815221ca15ec2bd20d5104e905808903e2462a1fdc34320c90d86028804f0abd0b2e05085d31f910a4e320864714190a168719192841f02bc53242018b661e843aa83fd246d07e61c285b307ad0156106820b1b9101366348c63041231d2025c599036208cc0eb404981e20b5a017c01901f900b605f90868057101c1fe89568053115c2fd844e802b357c62983d51ab9004e02a801186c20a1442d82010d2e21840158049009a004c14282010d3610dc34b8011002a00b4017804b005207e42958535041e200441088230802143c242881f0b52050412d87f9046637c2107c2010d361a5c015802903f214d4295883f10a100a6024804d00260a1421b8015005a166440488490ff610040148833090a05046d741f9901e18bc01582010d3621249b287b10f1e1452015c01310590046009882d10aa00ac100828500220ff41fd869b108500460088233052500462cf81b100920a1400a804b0022096c2e08385009a004c1d08433165a2ca43d287af0bbe216a015c7fb00230a1442d8049009a0a1400983a10866004400a80a3005a0ff40148aff1606316c6d48597041a083c79a82cb0f5900a60088049002a004c051880f005600a40168413188211740fc8cdb061609dc667445d860a33941068cc68827203c13f827b082638140148c0d060e1fd40858d5e882700a40168301061607e21d3c58f07950e96119921e8027004c8858866867b31b41058dc08527216c142c6990403004c43341b7821603fc5e7401f81a242ea009c361101e0a1400f8013002a0124016804b036e1fec12d82931452364a0dbc1b710c20a14009885b10aa16fc014802d005e0e941d38f3910a21f8c2d487a10a1e14ac2ee85e10b2e0fe4869882710360f2c4368200836f0a140098015009200a4016804b0826096c19e88550092004c00a804b0826096c1d2885b21a606dc40d433d85ca080419e4413850a007c015802d196a0a4c6c9827905763642149c029005a2fd40158cb5060e3e1469f4285803e004c42d88550b7e08c411987fb24f60b9417987f510360be40da825f0706180c2fc870f08260a1200fc01310b6215400a8049005600a4016802f0096007c118825b060a0c2c1008293101e0cf443086410c5e0e9c42885a90a1e454429581bb10360be41c1827724450e9e85583a585f2434c40d433d8026216c42a85bf005200bc35085f31092) (ReplayFast.packedGroup 6 0x216c96c4cab995602dc05a8df49957356405c8d82994f03fc5654ca59c6234ec0818d8a9837329460d8caf0206325a60dcca5021a306a652ccdf1ad203fc6934c9b9bc638d42ec8e2a992734ec67d80ff1b1511867538ff105c50e6e3248687073611825adcb5b02062b2a288c38f0a220f1a648d1f318bd068e0d190f71fbe3e3a620c66b0d492f2e82e919717952fae324838297532b145d485d9165a33cc0858c2882bf057c51648eb8b2a16644754bdfa2020382289c1590a252f5e4b482e9127d2ea65ef8d8c96fb2df45d44bb9a2e23ba2529ca53020203fc5dc4bc19782324c5eb8d0a97832fac5eb810117812fae5f58caa84ff09fc6204c01980235ba0dbc1b71a0131d61c791fc84ff09fc661827719692df605a8b7c976704140838c1697632ecc5d84c6987fa226260ec80f24a92fce5f98c691ad11f1e00c938e83df07bc92a443986fa10e2362c7c70d8901566998cf301fe3602026c055009a32446f34c01983a042c6724be397c630045db810f19892f8e6a58be302223282006ccc700460032600c10b021a30021d3c57d074d30d690c8c9c97e72fcc60b81011a4d2fce0818c7497bf33f40858c34958b32946ab4a5194a22fca409c81317be326a0dbcac5036e04045db4bdf82162f7a5ebc0ff02162f5a62dcc5b18853296602810b199532762bb8587078d0f3e2bb8587079d32461088dba991f098c14b4c8da1ee3f7c1524c8b837222e2643c1b90fb9306e0838d0e97f31a5c34d847e84ff310413f82791b212fde0cc8f7697cf014c240426784ce0a625e8c051090117460a185d097932f9c5fb8d910326377a596cbf91b011f1e7c98c9702022f1225ec7c7097a2cb496f8c86958b06dc6454a5397a2042c6464a51a4b6306c0858ce2902703fc0808bc8848b204c52a824514a203fc52941ab83562b1263ac10f17b531a65f781091a1d015602a804c98cf020c04291c883e303a477641e183c207c42c84c63a39202222bac5752661317e6318c5f195d0fa6317876f07d1318e937810f021a2f1262fd26d17dd2fce6b68cb302222fca1b9ccb317e6041468941f586e60d520f1c1e303e92fae0828bea98b7042c5d74c5584c60a62518c4ed09de28c2629c14502d526d62d889b498a30e5c1f84c419b26375c13d8cc4987724a4203893e97a7038c5e94c318cde48425e9c0e917a5305607180e9199d1bb63768c9d194609dc6524c09982a302466d827b1b453056604827904ee32ea609c59926b528be9c8925f145d30360748f3c9813366c667827f1c092fd601a80330062317a5dfc023004e00845df4147a206051c5fa4bad975a3022605c39707d92f9e5fb8be6975b02d45d64c09975a02e40588bea980717646c14bcf979e06440cc8db497ff017404a4bf99aae17646c64bb3816a2eca5d8cbb301722ec25fbc197031e06545f68d9e97cf2fb45f34bf589f6189a5f6c185220a2d2a5f3c1910332365a5eac7f90c4d2f4e66185d919ad03760c8827b01b92f3e6ce81931c392dde374815492ef067400946ed8dda09e413d8d42891313246fd440b83322dda204cb150911100e2058409080625da5d6cbad015e02dc6014bad97c602cc6a94ba9975231440538be2974b2eb45e780b3015a2e925e7cbeb014e31525d6c0af016e02a45d6400d9bee00346f640bb8176004a5d9d05f20b6319a045c37701152ea605780a91751022e062808a8ac3158421c40dd81ca0374159422983863eb41144bb1815631525c6c35d1cad0dbe1b78012971739842648e6496fb02ac0588ba4904f209c00e814305352dee16086a4812b02543638f6e811746440454b7989f615dc31190190531003601a800c89d32de465684e919e12de627384e519552dde1b6914c952340a45484b758412083461d4b73818a10e244ac5a326dd1cf62d4832b8c6e3a5a004c0e3213e225436a80090e7a0caa5b8c37309052dbe2638681095a2e6a5b2c5770b0e0f2a5b1cbf11a2204246b54b5196a2376c0c78d9c96a306440ca8d9496972cf45a58197031237125a5cb3d1b7206346ef4b3d831606640ca8dbe967709e413f8d98812704bc7b88092966b495475f85a7231524ee0c891b28e5b249449d82f911e90bbe08392a505921b5c39682ee965f377470985d91c3d18ae21f862a8f8f12f408787c692f7291c203840112f52cb60838109176512f65f384bc8a9f11b42a78f809657159c80b4b2986ee10e2593c11f0492089231cc0fd0c720072592c4411f863e02292d045069605fc0098525035a0a9258dc63520712c6606884f70caa421258bc4f50b521642143c0d1050d2c5607380eb01da328a2c5c5810b160fc2589c0c506ee467a390c37f0e410cb61b1832d08190c5e0a1821f06f6142476e93350ff60c5a52cc4cb14b2133a3bfc77f26712c2e1fe8e6e9613469480d860a95ff119c75691a48f772bfc3dd47ab81e20b5c7ac87aa96073244684810b17a92bfe3b2851495fb035c0a78cbe95e735cc67480ff1a592b8e6928c9904f6345237fc1b1080e1bfa570c4071cdd2b560828101194d2b1605e8012958714ac85b4abb8342004a541c29f0449254e24587df1e9914e6074853892a318c474d925c884704440878cb0883b108c20e80128f2f1e5c5f48d670222329a3cbc797021a2a0a27ecc1919c2042c6b541d583aa13f4475494f80a2))))) (q (q (q (ReplayFast.packedGroup 6 0x295c14e887f179e1bb420485d4812f208477840958152025468180e91c29011603784c507a60494049831100f2306c20f8d091a2e41645d885f1041a025c36686cf0d8e1c343ad86df05761a942eb80af047a0e840218045081e04bc6c040af815e41642eb85c5047a08ec0cb81cb03a60cc42f492d0883f01bc20f45f18fae32020f0c1e1230502be57580af171110b67f8908a815f13245c8409380de0484683842d023e024c1d080af01c201e406890e9062220849c486a4815f317c6198d8b19f617c46424093823e04847248c331a72341c6c58e63190a03ac0578059012a024c1e9820d085e17d46ff442d80c2474486980fc884b10b415c441f86220aec26286a5083e109415c47d798fa132462b46698832106c20a86690d4a0ae412485ea8ee305bc28d466988320c4416186a48c1f174c11545d59e8202bc0548bae8abb183c30b86768677107c670433385f23d1a037c33315ea01bc2ae86a51a120cec19988010aea22b43f48e950c4a171e06f8e928aeb220c43f82e710dd1576199806f093a171c251861b0c261a9433b837f115a443418843c187823afa19dc33300de0cec60d855d16f603822aec3330676306c5f980e103d61dc219dc06f0d4a0aec037855d0d4a0ccc456857507263a542d583c710121114854833b20fe280c8f482410ba915d61998d008abb0ccc037849d0b8e128c456842f0b56202435290a906fe443c84b85748587106c20a82c2893b0aec3524333893a0aec199449d893a1572331c59910dd127624e806f06221a9432785eb01ee048491388b910b64cb22f5c0cb23c6096c30e819d0579171e1c98399085d127624e855d8242341a24ec06f0d4a0c44128855d0726048424e88212151157621789dd073242a4090849c893719a4331862689334014462440b818a41ea199c06f0d49074e82c833303a630a45f7433581a24212199cc2d03a637cc6aa43319716363218ac9ed08ce281215fc0ed0815055e0ab847308ce24320abc90908da2412037ca7b0bd6126c1c985a300de055c57a8849057d0b1e98d90f4857f34246a0887082af126c0378e95088a18941c985a30bd64b6c34f82531a5a202404185c323d200740ac815701c2306c45d88c7114e226416388c080df126c1c985eb0b460f1c96d869f00de0afc12585c7037e1f5c2fb885500a2013c18a83331cda157215fc5eb0936168c96d8d0709321a7c68482bf23e6458c18882a71a86345c1988afb189618b42398d128663237c175895c857f17ac24d85a325b6341c0918393078e342404282bf04a60c4468682b906f60cd48fa91e9053a013215fc2530b463fbc15f88550662004a6a1c8cb1a8321d444182f91a2d126e24d8af50936340645687e8997b0ad42fc449b8bd6341c340849b1a02487465e4d3f856a0c42680c5eb1a0232f69198cbd1a73037c62f4d018bd61a7c6848d0704a612fc18882b51a1a345c6808f62997b1fa425f8d069093171c4244af581be306a2f5c5eb085210b469c45eb81be2bd42f58c1b0fd12bd645685eb997a037c34085eb0bca01b457a8c5f0fd3232c453889911461fa44464af595ea446269cc2b921d132f620f85c507321a0425f9227093a17ac2f78c5b0c4a186c036801d028a052408f8cbc8ee30a5485886250ee2128a699c5912316116a696c5c50732169440442b98572004a680c2f91a012bee57d88f29a03258c4b8846d1a01345e7218e3d099235ca68ac64121be197a689d3330c82401c3434d0d90ea4cdc47d42c788da0b1a5b5cb6b00c2455a534c67d14d1342e2d89272938f290c4ee42918522132a2cdc59b138e27ae236846713d5322e3408399097e322c62441bf837e4e72684ce2d1ad213247144d079a0e362a2a1c1930a8530a62648c289a0f397c2648e6287eb1a0479b415782ae0fd2681c0eb099234cc5ff8c7c9983289c13a89ce98b717946814c4b923e0be44b84c498b4a3c9a48bc5890c46245c17143f3a3060234905806507e52b2e7fc896a819b10b40664a6d95962bac0808a6c97f7037c5d5468f8c821a3a5eecc5b18ad2eae5ee8cb117e204146884ba798922eac104820d174d2eae5fd8baa98932dd40828c3f987e08241068c48987f312c1058d1696eb2dd4660820b187d2f765ee8c9902022f1a5eec10b01fe2f72595c43f1655340e2f5859097070e041be85f681632e0c6ab80b117dd2e0e05a80af180910c61be843086b7002c1b3835b170534064aa87a312b533f64b7894907062472679c62f0c5a24c2678cf5523b133b60bf801c99d310fc6b84ce38cf2191c7e58f4c99c310940094cdb8b464bca66cc15b1db9335e2a3873c999f25bc17c891c8c2b18541524cc781fe333a662c26f02d51e4648a8a2b12d224fc3c88a20998707f417b49e3947a2272208c4c9082114de29b908e8813038c204493b81ca24ea4eac5c513c515562cc89d48183129c0604153830e054a291c5c50a45057e2aa815e8ba3066c2e84ca789823ca221bc0af086d2126340884895632ac46538aea98f300d40188c7897db397c6ff85d91cd108de10680ab012e3dd411b4bc997da2f2265fc0b5032a30325fdc20b17f51e361c791c88a031e342804c159cbe30cc1d48e5297a72f4c60a4cbda38247c40a54cbb83e63b140278166996f3c2c78686b091ff464c47f91829807363c6018d589967) (q (ReplayFast.packedGroup 6 0x191c4f8402b8d3e00ac12c8809026612b48b89101122e038436286650cd611843128e9084b300ac12c84c522e2202409982c10eb6037c0998809095a212412c84c512ae45c43628c1b0cca460c75f801909b2240c2238c350b160a1c545484981c20bdc60d475b895a023c1c8c0df0d890b06256813308ca4d2406f8c1b05ea211420988490eb61a1c3248960805700ac12c880908ca12fc88088508057037c0998259101212fc01583911446216c1608bb912ae45c4337866510e2220474a86c5183618948c18305053208948e5847c91031a0424888810dae17a2440c3c316f217a2438c91504b621c468e823311d121c634084911521216e2328851909210cc32489f48723037c12c802b101219cc332866b07220bd46474391897e11941c88ecf109210cc7a6864913e121263f0876113ea273c49f843d1d3d0e4625f8915177204cc1c8845d05f225a21c8c08307261a044ab9171120611f41bc8c6709220e4442d8bd4805745c4404813300563a9c88084b3011e100e07086c48057096425f880902662ee48b884b31446037c3628c1b00aa00ac339866f03de023c2018b2d1a3a072c0f98bd3179e04d2015caf300aa0be401548458b6240da3adc75b104f03c4504475b8eb620044fa480982420962400c5b124e62822369d30f1d120cca12cc69704b113f65428e0888bb2c0c56a8be901fe2ef2227c6210c32200221ccca317ca0414682442381be12ac83d843917510f261e484fc8673255c19c43c988462fc40868bc6867345c423e890326f90966337869f231220240998259024e0f2475383390f650f260998259024e202405e82bb0c9e037c1828c8f0cd6104c45883c9095a306a12cc25922e2255c41342599012096415d844e84b30df412c910c889f113c4048133024e086c78980bd060a19ac36985f9095a1172369c64f0bf2104c1e4444f8d3e202418286d3026645c42278e8321a64c143d9444f81fa018418280df095a113a369c11f0cd620241828133103e03dc430864f0cae037c647841322e2255c23e890306b219a483d84b30da62e946b48e071c6631e45fb48098cde0aec40448339f2e2b141068bdc901345c48c488088eb722bc4f9875b14492026099869f101212b406f8e1b1cbe39a46ff8cfb1b160dac2ec8023108a14e2413c903023e0fba404c13306220b9434f8c410cca0f2440f80f701be21844ab80130cd212cc83d8ca9116119a61bc8681072647249b984971f2a216a1e4c13310c2255c09380df1206004c1bc866907920e649cd809f21961f74312906b02860a643c843c9814644fc00b806b117212942598625079241ac95d81828cd30274428876920d6111433448018c46207c3b44133a31204ca3f4c20d042236f23ebc17b23191f1e0ca82368f1b1a7c23f413388fe1a7c099475b92ce281c77d8912826730c408a81328e4317e42094133860e39e4187811d060e288c64d8413026612b45f64133906604ca386c24700251bb617182f68a2314443e3878c8daf002c1918b6487a31b5c23983d08daf4d8c4f446d3804600845dd46cf8dda13246044485890a25fc23989888d9b1b342398467126d1b36496846d125d1b2e30886190ced1b1e4f3846713fd16a606785a88cd305f400e45ed806a00c463d431b9fba0c6c8b645e98c9e0cd22f0c37b1575175600c91b88b5309e4365455d96de0eda289c57d0b0a17da24ed0fb27360fbc2e58445235642a2242c46d08ce260a216c93108ce24e2215c6810732321c62443e596d20ce48b585e11db9043e022862316b2043c48b84130267037c216410f808a043c5c78ae901d601048998b99098a0f941e98a8d02662b244e68bfe826701140908b98821f011427d84f910aa3d2a022c10f026601149948e3121a608ea087c1331c6201140878133194a220469d82c91c91043e0998e31085604cc02288b11b16043c9458c32885b0ad414b442b808a10b407b81331172489c242842b01be209a216c133085a38c2242c045026611762098e30886726a43434133808a048422e8e790266460c2424133885a35a4693843304de04cc06f8cde88bb0484753812508b912165f988b088bb01140908cbd086703842098c1b19be349c7168d6918e23894459888101ce0be4219445781be0a5a227cc5f116110b6458841f91d20bac4b4441397ae22c2207ceff13210f8e47489ab13221d4448a43df8b52144a198c5ed06210b9e24e8310847723a445882ed127d074e87e91db1ded02be49f88e905ce25a204bc46711490256450846d1135024e062842d241501e67de86cc80df08341048c60808b024c0228e311a0e01bc18585f50d4a195c03c8ee3012d01e660d8d3b1b16386c67d8409019e09e42428eeb0dae00fc8c0406f808a341c718809300de32946ff8d3b1b16398c05a80eb025e1b843728f6d08ae30cc0628b130e42394c734802706ca065c3fb8f3e80df341c1888079024e02fc1f0844f1cb237fc69d8d8b1cc633ec734803506be03ac0cb845c808b024c03784c5024a0f4c02280af0616037c2f88d09183602546878d811ac632bc02e80ad0da6121204ac0a9012a340c02e8d34815f01bc2628045015e10544078668815f01142fa86a5061601bc09283df098a0f8c63c80cb0126426459489dd01be0d6430e855d18363a4c2098bbf0aba42a430e864f054a) (ReplayFast.packedGroup 6 0x30610980c10476291c4db8a3f06863ebc3f0876b08862792060c21300561a84060895b12da104c4b840c18056084c35089b50182149c21a8faf13861f7c2998775093e285221aca0f1482127c21a90728a4f2aac4d340c18056084c35085270ade0d0c25c8faf13861f8c299875503f2266c25380c11cb115be52090730fc21dac80789de8a4f26e44d9853320e61f843c7852687d3097c1f445279dea268211dc6a10055084e0158213047628144f789a513fa258c3508a0120e610ce3ef877524d6271211dca0513fa258c3508a010c8219544d284b9027610cc4c5859707fa149c3b6890f0a564c2c9ae823b11c5149e17c81b5153241d449c849985ca32f2219d383094e210c06086251d6205fc1528427250e149a109c21300550f9649e8a991221085e22080f10a5a127a109c6a1027610cc0688213137625cc524865504c62da415a817f030224840da8217142e1a0425c88431632037c45c88510532125c479812704660a141f281b6842f16cc33e80f10712127c3bc877d0e6a3d5451d867521a223ca109c4990c9204ec10b82131f5e1f8c3f087df0e9e1c143b58775093e403c4f2865516d206040bf816f056a09bc09d856f108621444c28f0f11bd15be48882f9036a1a3c3ca823109d34d0c1884213936e19545b482b50b6205bc0c0890105f23c243f1870504261e541188ea511b1085e324813b148e26e42d88faf0caa2da415a87e30fbe05bc0c087050eea3a1c48f8c4b093e06d410b8213142a024411884b91dbe049a219c6a1086626ec4b98eb5129a29245258f5113da19142b68a1708d216cc12f856f0e4a1d343d884e926220b5c49081af0aca3d4a274c4b901de438c4ce80df070a165c1fe83af020213a22b7c76124f910ce3508433093325bc4ae897120e61f84235c76b201d11564a58a99123d10ce32486a10caa10cc7d787e10fbe1dd424f84550ade11ac24c8cfd13ca1734986456f8c9224f44e48a99261a1734488446b9f5e1f843b5846b201e24c2235c4b919e63ebc3ef8e870fc21d843f186550c9219e409d82e904be2a64235876f087610f49c1890b0cca2612235c56f16ba2bb416b82f701fe4c2c93e890a88ab192433c89e91296285421e82e904be18d454c84b90f7e247c5ae930b05ed10ce3248679134224ac4dc80d705d2097c1f1908f261614ac17b80e1153e1ea2207c73b0a810f8e4dd8f6512010cee15d8851152d0b4e1c38a7c85834b9c77b852284cb0b4c947402b99821a5c458802b145504fe2d281bb1d723a9c12982f3027e07fa11dd0b91e1d064e25692ea80570cec015413f895e42d40874049928207049ce402b809200ac09f89bd047628f209fca23009200ac7f9864904ca16c416e84ad108e212c83388e9139e28242cc816108f249cc7eb89910dee1d743d680ef0ae20e241609235122a08cc02585550bbe48f40c983f906d604fc039810524960f142358aa88477099417885c6805727d4511802b009219ac11d83e30d5a00ac024866b04760f8c2d88649081e0e8449f8a0920ce23a44e789150c6a035c7eb84790b3208cc0d8838907161bdc3ae87ad0bbe3e8c22a813f06590f8e49f89cf087a28f431a86490cf22a3c21987e30fc21bf43d0871107c64bd412e85f30e624a0c1538a1d1442151c30e43e391d224541f1804b0aaa0e940a6852b25722872356c0491e9203bc400440f908a103c504466ba1a60122332c5cd0403165c100462987fa267a2adc0f10f5615ac939452d84be18bc28cc67d26d5127e078878a883f110492c44138a66270a1f7c4bf02710126024833b939e1a7c51e41398496028466e8247067504ce1a1851a80931a94515896914460fbc099802b0b621a1c3f18689144201240688ef1212214ac94c404987de04e451089f5026616c434387e30f421a247bf802b082624fc3c8825f083e287431b87b90d0e1f7c74387e30d12270c28c89ab02de12fc90b8a09035e012220fc52d2742165454485dd135623a411880a1268d0fbe4b48a23027200ac1f792c516f64244295816f0302245417c870110a223a21f7c5b10cae104c4fa8847109624fc32483830d0e24543f18e6d23b608bc3aa8341143a13144d581f9039a264476788e882730aec332864f083e00ac09c92c516d214ac0b78a2b1446288409985b10d5a1f3209cc49f083e288c01589f5145625a449f8a210cf204cc12f84ef02723bc430e86290c6e3e3c4e78a1d02de10f429686bd0f9904e65108a2b0a56270c4d5934901420bdc12382490aa604e2124ca430ab61fd41bf83ee82730924009813905cd127e327841f0056127c9628b6904c62ae40a180df0531127e3c8841f883e127c8478e6d0a9615343fa81391071127e4fa82bb093e19961728720893f00ac15d88090cd6199424f466b8576214442d449f883e00ac15d90a90262127c4b488270cd5107e20f908f0a961d6a20fc871083d19962958a23122a25a44758a2b11d2192417c8233196d107e20f866490e30aec42884130cc9216e48a896914562fac49f485185ea17e2424d18d219605fc1a688548ccb245407786649013193431b90be8eb70604593466b922a19965158ea312d110e652984388c8f131464944d98ace49ca230cedd18a900ae015847e85833a9c880823a80571a5c458802b14550a1e5318ae884b3451c56e41338c92))) (q (ReplayFast.packedGroup 6 0x306322821681770ff4538406f8182442c03780c1005625cc05d822f12da16dc4ae925712aa258c324821302c2259205dc06f005603044b980bb0226258c09a896d12ba1a844b885330f8104d625d85cb042902ee351897311f602ec4b6895512ba258c324896f0b2e1a844b8862d08d214cc4298ef50fa21f243d08e75088502ee05d81138d4625ba05dc95d12aa258c35089710b2e04ec25d8385124e035c93e87630eba1e843c384271cee2592037c0c122160304037802b045e10ca059ceb519bd01be060802b00de105c11d81630056030403784bb09c222b48b1922701ee186c00e8eb1083901be015813b00561a8c01580c1047601bc12880b3017624845028a4b142e29244f684130c8a117c2b687d1129a1e8465e8555089902ee17c81de816708ec01580c100de058c12884bb0176044c26e80b31dee274c08f80df08b902ce1d083d325ca169c2ab81351c72308c7238d771c820d8c05980eb0eb21032089c8dd078a3bdc7d940bb82c6094425d807301760a148c1815b1f6616b40f08921140a292c50b89ed0c8a03c42b68113197a25320f0cf9b1e121f843c781e101e227bc50a8a0f13924ac450841e19f363c243ef8e870eea078465e83e524e61edc49c41e185ca0bd413283e482b70d040ad8921140a292c52284130c8a117c3c4847482b70a141f58341230601cc1c783d31f323e6c78487e10f1e056c295811f1f8e0b3465e841107ca07840788ac0859b3e647cd8f090fc21e3c0ad852b060a0bd425c80f107c90a169458126817712ec5e88be709ba0a141bc80bb23850a1647f851084a3172c25d8163042b49947d9848703d901be015813b00561a8c037415ba0aa27ec5208ef513bd01be060802b097608ec1da84eb094e10d40379071050a049c30986250c36111406f809f0136464c00e84bd1d620c14180801306c20a941bd855702b60f7c17b406f8056030425d823b076a13ac25384350d0219f440f849700de0854295825105aa248448788fd1216247448c891f1f32165c77a84ef0fa21f2c3d487a10ebe0b342ed934d0e810b5633e81b505f228145258a45133a29244f6845f09de16ec2cb87d10f961e842b9875f0bb60e8c3a0425181de094417282d51242243c485891d123e47ec77a42d5836a0b543928f550f1e1f9c202849f08bf281477a89ec880b28043cd8a4a842b41ec10a8405060a32f40708a510826333c17c8c4b0a662462209ca4b148a14cc524440586c20a9c18080df056a2f8c5288405123a2464299891e880b0be41048a4b148a292482b923e86c3101466782f91896243c405880711fa242c1b08918880b28144328869149629144ce8a4913da0d8623485331cba37f46c48e19080a14e210ad07b04a20c1410a890f1216247448c92dd123d094665e8412842b06d407782e506020b543928f550f1e1f9c10a82f7066a18fc8218a051496291452492b113d908560da80ef05ca0b543938705175a044c17a802101c23004675821514923e6c67e421586d616d42ec8de51bb2085458a89b080df00ac25d83d300a2013c0528361013648b406f8a3723860d041a9801b22f201bc9b08251060a4064528850f026b28bc931406f81be03bc0398c1d2466072c25c806f121e242c48e8919123e117c2998469054e2cf46c48dfd081204d2037c2f9140a292c5228a4913da11a4299806f1bf912e620882e505ea044c490890f121617fc47b4411997a0c44153841105d224c44a5845f127110466f08e231c42389c6b385d90821044e0da82e505ea0b543948f550dba1f9c0898eb5093f3e6c82144358732172c21a43b58976127c26e88ad244e4e3c08f83b4893f172c32a8fd8850b049c06f828508b9104e83d80e10f2d05de8b188b90c4a05da1a5c2e905d62342169c34b0a96432a15cc8550fb90a4e326854d0fad07b61a582b90825058e29281631242077e48789111f322aaa0b1c1b50a4a04ec24f86a3052603c40b18a49140a29144ce85b50b2e110427782d282c73e647cd82f901e206d428b8f09056a1f7c3ba8e870a060ccc16a860905ca496418886fb132e235c0b181df03da40cc4c94293942e28445078293131a12e417c85970a6609bc15a8cb7046208cc27445258a4a2484487891101e21a8c93985b11239149624f83850972145c20fc0f1140a26744a686450882107c7a8852c8a2f03c417c85bf0c822a6438989388973285c4f7893d0c922a62224c2f90891127e5008a4b123e2854625844981e21fc2221d26704123c2a213c5cb0caa0e6421388490a564d741fc843587da43ec1a5841301360ae202dc6430b5e14cc955851702de0d0402d4433842612ec877802f0f05109e83884450b96195483881270c4a027c04d85250039104e04d809f069a0d2c659817b00250e1632a84bb16d205fc0bd841d072e21ca109c4bb2732111429b8782818300ac351802b0d36030450280c1042600ac4d289fb070a258c7a6843313dd0e167cd89fb13fa269435083850b2616642cb859511c6262c4fc9383108605643098625037239f40a54385938a258c50083851086005c9c186210c36184c25c90e3094e04ec758842709d62f443348480870b18b429984ef0b7a19e44c5838507fa4d743d887af0f5a1e3c3a587a51cea19742af8f2508920b3481740c18426030452289bb149208ec52591cf13d9) (q (ReplayFast.packedGroup 6 0x19da026c0e10026026c026818326f62bcc68e820d1886315c07f8c4c81ef434c0ec8f63008a28a2017c1d9098e0b4c14989db005e021640782e6805f07648698f63008a0a4c16982bb098e0c14256802f13b6072c1e9808501c203f404f8061158a08ec7cb87c717b902164ed80e100260214362402fa69224840ec84c721a63d8c0228305095a0a4c16982bb039603dc01781b9066e335a0dcc1d90396434c7b180450c9e0aec1698293098e0c1425680f701c24dec07785cb21e606e450986c7042d06e60ec830505260b4c4ed83d3154a026c0dc840b106503de4ed84c707a611f407080130d8a09cc68e809b16e6065407b41b9898e12bc182830116a203dc3379171084503de2f88d17046e4162022ca050d3e434c0224083813e0e52022c4bf03b2131c07b8083008a18dc08a811f05ce0ce440785531de101160ec80f7010601140bbca3113da291421e82cc82b312fc26384b31c61011603384c70c9a0924424866f0d5604540224083897e0e64263935f094a22b4309843b088a03840bb8083068a06e40ac901e810712fc1cc84a5088a16ac04184bd061e07fc0de82b881070e6404187dc82ef16ac25f83990d023b5c0de81b9057103de25f81d9098e0c14183836103c603dc31b815f023e0ce477885530026106c042936081ef0c1c182836103c6193c12480f722c6184c0bb40f783b24d24183830506c2078c12480ef01ee09744b9892113da4c4421e82d50e4903de0ec84c7060a0c1c1b0849703c6193c12480e101ee1a040339373093631045248eb5062a28e467c42498b5603dc25f83990d02172c76b81b91172215424b834d0c720ee41f641e3860e0764263830506c2078c25f84b3075622e4309861b02ee05641ef9279145905de25f830103b2131c0bb811f04920ce477841e3897e0e64340806703b2172c0f186ab117206e49144361897e0e6434081d9098e4d7c25288ad024e16ac309843b0c4a111404f82b903723b5c7c7814303fa0f0c1ef834594622914166c64b12e625344f6867d04be0b3216ac94d0ec214544af89d913c2192c53442cd8c6a1eea155c31d06ad0a160288ebe84e7358c6918cd28477334c6b1810b181d085e4f3899912a228d20ecc075221602ea03ac06f265201d20ebc8e31dfe235a0d7c5c523063e441f940d580ee263a03ac02b017601bc41f8fa1050a1a8c869883f0d4209440d78f99042e01d4523894913fa3c443f087610a92279203ac0751272252c47b894511a2469429982cc80eb3e647cd83d301aa20ec41b8a01121e085447189fb0c5e16640d8823309de14cc35890c90f621ebc15482ab0f321e3c37c87a50f8619740ad838b06be0d1403a91b681ab3e6406a8919123e14cc3e0890a81ab11048d287df0eea3e7c3f087610fc61e8437e83d303ae08ec1768599046607642aa815b0bbe499c517836b0a7a01cc03a83f910ae26542d392e5249603544ef423b91da14cc3e088de83af23c44cd82ed0b3206c4119855503ae14ac517814d0b4e143c1918b1b13d1085e4f78a11142a24f44888a0f11ca18bc29982ed0aaa09cc3d8860908b106be12886a1035e291c4a4891d0c8208ec2df90de835f085c295825121a606bc49c88f711a24694166cf0d0aa906be12886a121a60b34500890f11c619040d742cd842e14ac12886a121a619248d287e30fc21e843c7823b123e1554478423b8c5e08ea0d7c62f035d09ce11985b50b3218bc32290c90bba1ec43d7827325050a164a686a1149618bc5028645107e285c2208fa10d46292412889210b6a434c0b188f30b3208cc0d78413148a177486484ef0f5e1eb435d82738df209cc02541af84761f4410b87a1035d099600d835284a33c1c1828e82847712ec2e582690caa085c295865f054e0a940bd817f0a3e107460542179e5a084e32a90cb231a0d3467640bb80561a6c05d41c7838e468a0f0c0df151502ee0379329017506be295855482c7253417688f2817700ac03786a30d42434c05d929302c606bc50289a5140227f483987df0eea077e74289c4835f1a8c0d78a4920d226da0d7c6a1035e26ec5258389129a18bc75a89ed08d233a20d7d1a50fc21f7c3ba8f810ec21a8449589b90a92268206ac32301a9058e0b188e505da24f20b1c9ef1422285c2d889a71f5e1f8c3f086fd0d121e843b088e5142a24f42cc933d141e058c48881c11ea5058e317804b0aaa0e940a6852b1416169c28789c920ce0c8c23480d708a502ee015806f21a61a8435180bb1dca402488082dd035e03bc7d0816313de28044fe8c130e1e2694502838912d61f8c3ef85730eea18144c5416382c611040ef8389091e1de43bd87a10fca3ebc52488f312421d444ce41df936e342c4dd4163934e058c7d78a1682c71f8c3d088e5122226343a88a10817700ac03790d30276078497c80bb17be12f205dd0d30d460b940b189fd1e9202ea0b1c30505ca20fc351816303be2924220821283bf077c4bc938d136d077e22085b11e221f7c3ba8f9f1f0225f20b1ca1103be409c0b1421592720bb447141e182420782109c8f3133a2c2c4dd41e180de00ac09d90d3246603e407084b1195102ee4d2890f131602ec47141df941e285c4d386291319058e4728911134e02ec4c6413581ae04d20b0c02f088d056e2cc82330362076a09acebb01c22ab2089c4ef19c5) (ReplayFast.packedGroup 6 0x1a1c2b4879d02ed01f603e8419097e2a7404f84c708fe068c3668b9307ea10ac12480e1022e0b0467b8d8703ce043471741a38c9212fc291834108322a7404f80c908da18bc32e8b930fa21f2c21586890ebe09243e185150476241a0b2c9171db105369a481d9098e068c0b281b501df03bc0a641b5836a252c493893d0a2e23da0dac6490cf203243178177036a11042df856704be23ea0b2cea705e62dac0b241a383b2131c9af881f0345020e0338073005e0764263825302ca3d8c0418cdb0a5606f4502894d1ec625cc525864508da18bc32e87cb0916285a0dec067098e12fc1fa847f0b3606f421582490582079c717408383b2131c03381650106019c26381a38966322a0b2c5c50d0606ec76c813f05e64c74116885c829b24d449288f50e5a03c42e78a4e81ef11cc21f9023256a439a077ca010c82258c54c890e81931924053c45512e1020e4b98a4b083e285a039c02f00b30f640ec402f8d3e01cc4fe8073005e01640418215014e27bc4b180f112a63a8c4fd822f121d029e1288073127200bc0ec84c700b201cc041821511c6243c11984ad138a035c98c80e1060a332a041c93921a64d240d1407380b201cc017808303b2192405380ef088211e43ae80c9129103be50880a783b2029c2d880f7127a342c55580ef124e3c1c1828f3081ef07648d287e10ec216c405385151392342c55580ef1e922572053c0a714222524324844108f21d7406440a78526029c26384ad127a342c07780f705ca042408380e105be306c0e38bc481ef46943f286af0fc61bf446888f7085a056c08084ce814f46943f087610a2a029c4e48f331a15035646f82ed0095029e8d287e10ec214543f187a10dfa0b94025c90b11be15541d2804b0a56029c4eb4083805e07649a490d305250166039802f00b2020c49c84bf10c20bdc4b180d50142174c38a929d048e121c1b8801281ab0764263890f01ee3e6c54c40a7829a4ae2041c05900e600bc9a48eb900fb16ac25f8681071e24e4487896315323e6c1248ed70106321a02cc2cb005e01cc25f81d910c20bdc0ac8b5f05261c540e985d3097e121c94e83c105860fe4050886105ee0e841e98c731c1230648cb80a700b21b247b6807d04fa059406a894884fb0ef47184165a70248940b28c531b4e053c13e827b14662c244eb42cb83b200bc75c934905270a4c686864919fa23dc48580d70c6a2c22149c6490b7e1a1c3f087df0fca1d8474386af04760a4c4988927085a133c081810d066617f430542938c9216fc34387e50d5e1f843b0823b1262249c216843d1d463d9426785fd256908ee32485bf0d0e1f843b08a99046f14544ae421780ee3bfc0ffc5bf119d078e4c6807711c901ce34f80728373244454c8964836b19240bb8eff155625520afc25f0ab50566042834b124d021617682e911a901ce039802f03b2057c04289fd036a4d240ac41b59272068e4f7890f12c60ba477c417787ca25920afc073005e434c04289fd03b2056660985b113de238c4c5838700ee2b8420383af0c021d22042c07303b200bc04289491422265c7d387770ec2032628a89e4810b16c4042893d1dfe24a2042c1d9234a1f7c3ba87e10ec2145483389c91f3e2612039c02f00e612fc0ec84c726be03bc07c923305ee021406489fd11c608544c586ff121d03260648949234a1f8c37e88d1125223dc49382eb25d1032632480c9234a4bf40ac40858e2a4a741b8808482b30bdc0ac834b07063064467807711f905664aa88d5260e23ea039c02f03b201cc49c84c7129230ec06acaff126101ce01781d9098e4d7c07c934900e6258c4c589fd121e0ba42d882f9153206d431f8f9b0c0621243d68ac280e74d240ec84c726be03e40778649019246943f087610a2a01cc174895c80e70764263935f01de03e49a4864900e603264b7891d04be1b4a039c1d9269219248d287e10ec214540398383121501ce263935f01f22572029c4651de100be34f802f03b2014c064807302c6131c059c4ad01c202ca039ca051492076417b838f00ce23cc03982cb0f6a43dc2d3894d098e28ec25680e115fa27b2039c94d03b2285c4798163098e12b449089ed062a14543b1875d0ec21bf43c3878502b60e948968073020228ec26685a707f249d2064c02f02c6076402984c7095e281406480d511e62674220815881ab284c4c780d5080e305c9058e2881ab035447340c9805e0bdc33880c882b32b8452440c983b200bc0298159098e12bc182830712420324091923301c220ca064c05303b2131c257802f0191056626384af060e056491980e11951056625780c9a5f2100a029c02f0d3e281425f886105ee076426380530142174c38a929d06e20214243870c810b032484c82e680a712fc4308f1905ee0764263808500a603840ac894f022a0b9a0acc1150576131c17381a308fa17ac8318e2f0d9e24ca029c4bf01ee0aec1cc8681094a184c3128f8f02b20144029894f082a0b9c08d886d093905663278fab08fa3bc455d841b245903de2e582d30526121c4ed825b05cd021625f88611e320bdc0ac404d8c6e154c7e6402f8d3e00bc50240458a3244b2017d0d303b23d8c02282bb0c9e00bc07b81b903b2131c026815f010901360ec934912420c14183804d02bf057c0bb408593b602120dcc17701fb18dc2a9873d06f2)))) (q (q (ReplayFast.packedGroup 6 0x18bc7d787e10f1e11b423b852b0fbe1dd47c087610a2a1f9435784cb07f2272407c8082809302ec32489b9105e20ac317846d019226dc02c83a10092269c220847902990126324804926662684343901b0a29016605d84c712fa016446c92f900ee11fc4d640598f1a04fa022c04b005e016452580bb1376191408b89ed008a0d041a18a450caa14ac8e34083a57e39e418285128097012c041808512c61a7c01789a5106e20ec05d865713fa10040598f9b13f61e9c3f187e10fca1a2438886af138a0a0c26584d11f6e11c477740b38b7a097c17480b313fa1004487876d2616476c29588e311d627e40a786330a0102ce17c8cf105a10216041804b005e02ec2638085098a02cc077825f0c9219e426384ad01aa2e5c4e540ef8b7a246c4b240b392b6269c174815e810b012c04180850d3e00bc05d80f5016603bc4f240b3817619240598a99123a39b41a0810d808a279207ac02f017646943f087610a2a03d407bd1a50fc61e843448755080216f44ef8293068642f431d83db0ac605bc04887730bbd03d605d80f5016502ae8d287e50d5e1f8c3d087550e9e16f41d690b70abe07e47ce8f351cfe3aa41b38035032e02ac2378fc081eb19348d287e10ec214543f18657052620c441a85cd0402261476788df23b607344eb40b381761924059896f01ee25b41a180f481ef15141a080f5808a2572059c0bb234a1f843b08236810b00bc05d808301921a7c4db407d9396268202cc02f00f9012e01780bb098e020c0258059098a131c04289c480b31a7c07c81c51d72238c41189a50b7a02ec4fe84010b3201647cd89fb0d0e1f8c7bf874f0f422a2475493650bbe27e44c5852b046618dc953928d07263a5448783c301ea007202cc9fd1d72238c41180f90d0619344e280d70f6609a40c08e7921ee038452b890f13f208cc0a783051969012e05d804b00b202cc34f80ef01ab16f448d89c8816702ec2638059098a131c04289a080b3012c05d8eb900b21a7c2de80ef016627944ef88df234a10041a189c30b321f8c3f2852b0dfa1d543d086af26720f6c06a85df08ca024497a823115061872077c6490c6a035c0228b09068628fa059c9e513be2614612899e80b302ec32490151341012e025805901763ebc3ef87750fc21d8428a8f811391016605d804b134e110432484790eba02ca025c0ef1d7202ec7d787e30fc21f943a786fd0f421d8435785150d3e16f405d80f90c9a13dc34189e511be10042cc936510460bb4754852b130a0e4c74a804b038217347f084d121660edc02c8ee081df1a7c05d89b7019346943f08761016714544d04085895a035c0708cfa81072814017869f00fb26ec05d8a49080227b418a80738522145202cc0e102520ef45e040458a2a404c75b402fa216011449c804500b200bc03e8a0511c6280432089ef0106258c0ec802f008a281402c8073140219044f7862f0e8a243c2df86870fc21f7c3b0877501ee271202cc02f00fa011450281d900e6021402c8938810b12fc0d7839913aa148c7c881ed0581016602c84bf10c20bdc10a84c7010a01dc4c54085835e12cc60b4059897e218447088d30c822a641f788cc808b0764059864900fa00bc042804500b2252c2368159127a110423c8781099e040c685927311de16fc3a288f680b30114017807d016602143248059124e24f4750895311ee08bc4a2405983b200bc059807d010a01144a5846d0c920f4c1ec85d70e8a23444068811127a23dc22085bf036211e4343866d1dfe3f5c93986f70f021f84096812b0ac60404265876b03ba076c832818f06ba1ef2022c02f00fa02cc04281d90c9219e4064846d0c5e011417688e5088211e43c087c9099e1984081827109b1011603e80ef05ee00bc05980c90c5e076423680850c920f4c02c85d7021a0e840918441008a11e440e8819029b1e043e48a58824710640dc80a1049631d411792f706821dc4507410d8c5e11b432484c7095e38b4116808f182e078c022895500ee2352077c683005e01f405980c90c5e076423680850c92131c1e980730bae1d1407783a10b46245c086844108f21f2432e852b19b60b1c0c9410d907a210448885bf0d0e1f843f2878f0d5e2962077c5d70c5e11b432492f901de110423c86f70f021f2426784cb0cba1984096812b06d60aa40868123104a20a43de4123842e3bfc2cf856b0b7e076c40588071f7d04360ff81d681df131c257862f03c624446198c17183e30b42df83050d0e30143f0820d0f1e2ebc32e8431024614ac2898f12819302140ec8649142a110423c875d0a2a27a2042c1d9097e218417b8085129611b40ac84bf03b2131c0774085897e218417b81d9098e021435280c908da03be23f8e2e8193021425f82f7035e306407792d3019103be4788077133502ce4a681d9005e01f4086816301de131c03980b3267614ac52581178c5e11dc3e5875f0a2a27b2022c44104be03c402240ef80fa00bc08681d9098e12bc0b1847f13d603bc17b86a5060e0c143a28d8525f2390c6fc8921185a08340808c811a6a048c731410d83b212fc43089eb098e11fc0b182f71c5d03be263847f096627ac716408385da06cc12f80f10e4501f604180730b8a00bc0ec82532692053466d852b02ca01f4077810d127a249c22488f6821b1924064862f08ee1f2c3e487751cea) (q (ReplayFast.packedGroup 6 0x3d7c0148263053203343238cdb0b8a22543ed907e819b098c14c839309463b3430d85c319b22da205dd1832466023c046920b002e1a94052804f00a200a41808f5f04e6175c68e826f04c600ac24182990176345c0b381af25da060c0af40c98d260eda02cc0a700b101e60de8a190d4a0c041828029037a01e42578057024a0334064861716d203d426240c9a3be131203cc0d5037a015c182849309221a042eb8029036e316c5d68125087206541378335054603245d381af01ca02cc0748b71187201e206ad1af0379015e06f81a300ae00a406a85850b1a15f434a82f10602098c8c181b90c3606d206ac1a300ae16142c6857d25a2024c8c5858f00520f1c06a86a50d220cd45b483190292007206ac58d0afa161402b86950346024c2c792d1078e462c289830101aa05142848cba81ab31540144057860a037c0e08a190602068c01482f1038246bc131812500520a640a281b70872065401586a50bae11742c2857d04de2df4077817701aa015c11282a30371015e0ca85d70392015c1818c4709922f042f78123057e196c40b880505f2218a0e0c0df0379008601082be837b048436241b98b1a03440c98626836b163c2c2858d0afa098c19a82a30532089469941b388b6099c0e441af832a08f438482ac83470bd40144193892212b20bbcb830905059689e8a5515ba044454a4163a2362ba20afcc3f16ea082410680ff189d055e0118b74829f11fc087414d83ca2c5c14e4135899204d209fc36b06d22e3209acd1b199104b676d8350825712b414341298c82431433040d581aa1caa091c81306e501e66238bcb041601e208bc65b144d043628f8ab881f3179404940f79ac2348407f8cd081eb168c20c92e50bc2336a077c023004200045de8ba306062eda064c0c917c1035e0f381f70b2101ce60b80731a4d029e2648cf501fe34d2043c0a7010e39741b38e4c81ab03545e181011929035608580ff17b103260648bb502023222064c10b01fe2f32053c369014d030668f8cc71abd02ce2048b15016502ee58a80aa81673584055c0e501d232b2053c36306d63942048cdfb032e399a043c36506da393a042c5470655020e5308adc80fb2cec65c8277199901de06181cf076d01ce0828cde80b3361462b820d02ad012e263842f1b023614236897a8093121403b88da808b01144ba8407134501162008986805f33d46c2810b185900a60228939008a00a401780bb125601244a2864b0686012c49e842d1649012e49589450686130434c86971292252c5fc846d0a66395484a8e668093426c34b86990982252c4a4893d0802153a022c02f005201244d280bb008a27bc34b8a010d3227f475589c4808b1a5c50084c1194e1a6484d896313fa27ec17484ef0a66190c93b890f07a2097c33e862f0cba0fa43e5843b1d0e0112024c029005e012405d804b0d2e01647c087790eee1d543b5807d0d3201cc4b790050182291a039cf810f0e1e043be8f550ef21e843aa83890b6610049a283d712e20d0417490610eae14ac2b2936480b31a5c02580bb00b201cc05d8699147e192c1a1810c80e702ec200808308ce01ca041c0bb13d218bc2368fd113bd0166263909b09823e944b28a1504be27242568134809702ec34b804b1f021de43bb87550ed61e3c02c807d80fa1a6451f83fb148d01f61c485b30802153c1eb83431481016634c8059148e18bc832832508ed01663d08755071216cc200854f07ae0d04830852b26ca166486988f08097329c50a862f08da012c5078fd109fd012e65385c90ca2426c34c8a110b661004869828111ca24442cc82330bbe1ec498689c8809300a401780bb0d2e26e423686450092269c4d085150eba1d9c79d40498982329c84d869712b626cc4dc867d04be13bc321807c808b1c0c2c14029805224e4014894d009200bc05d892b1f5e252c23687e50d5e1f843c78811101a2b2c265812d02560ffc4988ef5008a4922024c02900921a7c4a44049805e00a449580bb129a3ebc3f286af085a4ce2022c19922ed00a601780bb009601144d28a05140218bc320896b0fc21f943c786af00b200a44b18a99121e020c2d183d1099619741fc852b109d00a605d89a500b22814500896b0fca1abc3ef87750fc21e3c3b08641010600a40ef89ee8053280431780f907a22714265865d01ae0fe429580291e5a4afc73c832300920e9a041ca01140a26944fe83d10efd01665028a0112d61f8c34487550e9e19042de84c713161e8c7548f9d08ca238c048805912c62a64487824126163d8411289fb25c627f202cc13f0d4901260438512808b00bc05d80450096012402c8faf0fc21d843c78515010627a4317846d08ee14ac04285a301763ebc3f087610a2a1f9435784cb07f2213c11d890a810b3ebc3f087610a2a27a4317878f08ee14ac4f280f7211e0a4a041cfaf0fc21e3c3f187550e9e16f432480830c5e11b423b87a30a56255454c88fd211e26541a1839a810716f43248971014e266c54c8ea91f3a02ac47880911ec2291a02cc6490176256c4dc825f05d20f8c12f86490cf20164295908f136613bc03e4059819226dc125846d0c5e0ba412f864908ee1f2c3e487d31d0e39d43578f4d0d0e133c26589b30ad60fe4976930b05ae26bc46c80ff0b39012601780bb008a012c0248faf0fc21d8428a83d913d2) (ReplayFast.packedGroup 6 0x1e41fb80610ce61a8431180dd01ea038414a869f06fa162427a857709f642245b9804f1e0103d603c80610cde19cc31182970d3e03d2082cb59168609e455740f586fa13d48448b73009e327c0b680f516b103762bb857f00c219bc2fb83f700ae037207ac00b09ea2e7458381d514d501e6182806101ea462403c407f8532330a03cc07900160c8c7c180ff00fe13dc27c8061271e195c01384f509f62ba45bf8b3112862e7401a81970ce62d0c0748f3f0a86270438d8b070396331415940f580c201fc02b800b064619bc272869d193a03764a1800b09ea227c45b8329111101fe06f830500fd02ee59f8b210bb22d1203fc07f00f2188c057819b057902be00583230c32188430f84f509f61844797814680ff01fc03084dd103e12b203fc6230576162414c86ed00c213743108131024a255c30c857f0c4613dc27d902b1ecd01e6337806181be018415d86cb0d42002c19185890c4615dc0578079052e44c405d9135079a0eec1bf807f009e1f542b040bb857601e43658623052e44c459c852b00ae16242bb80dd07f20eec03f80bb03f6002c19184f509ee21e443d887710fa21ac3188a9b1a5623ac2d781d10a01037603080af227612543c94079815e018415d86cb0d42002c191857700f244d41e683bb06fe013c0d4856080f346bc25984ad22760efc03c406181be0aec36580f5079a069c03080570cae002c5c78b43160e2abc22580dc81eb0184350805700160c8c08240d981ea1c7446140c1852a0382030c0df00c102be35080571161018615d80930d961a8402b800b0646162431184f50aee13dc060829722622ce403083cd077601fc05d8185138e07ec1d0813510d621e443b87ed11f20c9c21b8d2a80c30aec3658623052e44c459c858905c21a8402b865701b202bc56f824f01ee2adc03082c9124503de02080f681b30aec3658623052e44c459c80930d42015c32b81cb127e036454a806115b2037456940d981de002c013804122722b1c09180cf01b21b5436886eb025606448a7412b89521aca07bd139273e2b1a057c5890c460b8405780f681830aec36585890aee03041e6807f0176069c0fe82bb0d96188c53785890c461bb2060c6a100160c8c2c3857701824c5207dc44b0011030615d86a10d9613d427d84b307420c140608057057604d402080ef010604ac07d41358c460a64030911c8257020c07780570cae002c89c8ac7024600242258b4122f6428c49d40fb8576024c35080570016009c07d87ef1ef1041664e91350209048e58284c9160103ee02b865701f6002a082c00b09ea221c44e40ff80822b9405c8ad681f72b9c54a847b156d03de0058add16aa2a844a38abe8107020c12b818f15ed024e049889115cd03d601a8031150d03be005836306ca2e12066d15b22b90186005832316d9015e02b867300c23eec0144061860e015c350918901be0334350800b0646161c2bb861100c2058c1e5844f095d018601480570c4613d427d806101a6033635080cd0052015c31184f509f603bc030c0610ce60a5c65d829881df015c01486190c4613d403b8673053207cc7d840d395de2b3455940cd80160c8c2c3857702c609141e591b4818307cc136405781be015a05dc3bf0765015e05d811501820334350800b064618642c386210c4615dc308876901a61b2c0148a6f079a0f2c255805681a70c3405d40cd823a02ea060c0bb0c4613d427d80cd0d9600a4537829901820a5a066c2ff1d2600a205dc0cd1732034c0b286190c2202ec07786a1095a3fdc03cc5890c4615dc27b807f1d820f3453781a700f2330a077c0d30d42035600583230611034e0d480ba819b03340b181a9050d033635091af0175032653a8a7701fe29ca05dc077048a188c27a84fb01761b2c0148a6f053203060f9816681770c0403b409381da03ac56c408384ae2c8203cc4fb09f203ec00e407784b2451c55b810715290166530808314aa042455b4057959229ac0828aae80970484000805700ee012c000812101be016460d40778242000406f84bc80b3179c02c4071944e09d429740578d0212b402b4059818601dc42e405796b62baa025c0011a7e00a2022c2b50df500061838000801b00340d480df050d00562bf857702ed003606f81628003000400a86a502421304006401580021a640148015098a048409282fd06020bd430c857f0c4615dc02285f71e360a92022cf4b0b0e162406980710ff1005600084bf0242003606f812a80030c1c06f8305000219fc03c81a30052130426182f100ae003400a80c9000219fc03c81a300520bc402b800d230600ac68e8693012608ac02a8bf900b2345a00ac02b095e023c9058055045a1a64053804b00890036260928a80030c1435280cd034601e402b8301017612cc014802b08fe12b4131918307860e842eb80d301a209bc3408491097e3b343138b190bc60a8c000835706aa00641424001810e2d2c0598bb117ea00340009177018203dc3de84c9002900365fa8087169602cc5d880d5001a03bc09a8ca11aa2353c6aa844b0b8103be0af830301de3efc0118c3c801b2d2c5d880c1055a1c6c006815f035d03565a580b317ea2ec406a813f01ea04d46a640f581de0cf43838c6c81df06bc0ab917681ab33946b780ff1a5103368d780bb8d4a0c140d1805700f202ec18081212306))) (q (q (ReplayFast.packedGroup 6 0x189a02fc05f094e01dc455869b00ee131c26a86a10d46232c3fb87f31146231c46288a70c5a190421f84690f8211e472d8d870a7a14ec3e480b70a163de203fc5b10b6e28fa02fc05f00ee468419186a10d46223445388c7114623143a087630eca1d3c3e9855f1dea226429585332196230203cc01900360e743ee40718ea605c202fc6a301be01dc462807700f21a84038805f118e131c0438061056a0c1405988a3114e1fdc3f984691956300c0488f7880bf12c4248805e80f301dc46280770d36232c25880710d4201dc463864119e616c433c883f1146229c43f8883087a11a403c88c1211e21d417c8383025201ee13c8ce680f313bc29983e880bf001c25b8681066a2c6431f88cb096e12d403c805f0a66230203cc88b1192229444b8629117d01de263869b00e901c635084b1107e131c037869b1196019c29588c50b6201c202fc5b1096a017c34340718d0e1f843c788c711463bd445340678c821ae2030c2b5191d017e44688c50b2e1f8c3d08c690bb50166975831a80af03b405540418c96118a006c3750a69002e6488c1a8013064453240078082003402b80df000e2e740058323079e32741d08b8f0b0e15dc27b84f9155e002422580e7112a04b45bf85f500ce3f1c08c405780160c8c0038c9d00ae01ea006c05901be001c5ce8b8f00162abc2258057001a0c3450d89e880b3001c02c8077000e017c5358057001601841d4807b170d01860038b8f0016112c02b84851301017e02b84f709ea155c0058007171e003406f90b5155e2b24225805f020e228a02fc00723262a340188b8f001a037c55780e70016411c0e583650bae009c5ac81ef03e62cc408c823f160d0036006804180b2015c23f400d8016001c00683a100b2015c27b84f500c201c489a8ae9171e01040758b9900be2dfc033844b00ef037c5574067800e002c03c85c10bea065c598400d80c2019c003805900ae13dc27a806100e22e3c005800d08ce050419489f6801b0184003805900ae13dc27a8071171e26fc236800d1141019e003805900ae13dc27a8071090a2e3a030c061000e2e72030c05700f6001c89a805900ae330202cc6a3000e015c27b84f50aae2e7434d84c700ea22d2004c05709ee13d42ab800700162e3c5ce8aaf089601e2003c009000e184422784ac8013047402c800900fe001c03b8067010602bc0ae80570472017c06c80af20de09bc049835b0016009c2fa88b504822bc45a287fd008201848bb40af8bea02ba02cc00900ee188c27a84fb0052020c14a904f0242016203fc07f00ee002400384f509f6020c05d904f01a902ee31180c0815f188c14a8057116a3f4c43f40838616002203fc00900ee01fc185901080ff01fc31180d280ff188c27a84fb00520594827829a80ef0c1400440678012015c7fe400981be002200ac02910fd0026003800900ae005402b8bf90d49002608e80090622001c03384b30afe15dc03b85f70852109203bc4ad00ae130435240678012019c311830d052e00a403f406780ae01ec00480070c4612cc8d786d700ee019c14b807fa2620322033c05700f601dc4f180bb049e033427b84f50aae14ac27d82a7231e0dd434c806715be01fc1368a1f039609bc17780f7156d01fe02b857f0b1213d42bb84f709f607ec45d88c72306488468a8c510b6e16f444940098012001c8d7808304aa18642c4862306020b8c05785890c4615dc03f408380ae00044f1857f0aee17dc45a830722822bc2004c007095a125425983070742015c00089e300f603bc00580ff01760c0409e8083026a2b1c07b8123001209ec2258b40817744e454a400789c21374003407980ae13d427b88bd00f1001e27180df09aa02ec003805702ca2d9c5d086a3116902ee06f80070c32188431184f509f618440d4807709aa1da425883a10176413c069c29b0616032659c887e817706a403b80ef00ae002c191857f0c4615dc30880ff01760a5c5b385f71792032205dc0ff035203bc02b800b0afe15dc14f80bb0bee0a24064c8b5172a2bc455a80fb15a102ee14f81a900ae15fc2c3858909ea13dc8c7837507da089c89f812680f3015c27a84f713a1001e00386d709aa184422784b0800f037c18284d5098e015c311830116ce1a8c0038feb053201e401488b522421fb203ccfeb0106188c14c80ff019a03bc263800b004e1adc371802900f1001e0d486190c46001c057c0af03360a92003c0ff0b12188c14c80830dda072c05d8031000e032453f8a7314f207a453a40bb819a03bc00580270d6e1b8c0698079826e04d202bc079110a015a03cc05709c612b402b8611023a113a02bc0df00ad01860308199031a2c32030cb4503162c7a02bc2bb00c2404403c8b390c460a6402b887e80c301e431180f508ae038405d8ae901760184005832301ea18443378bc900f2010434f810501b902ee03080bb0257136c8c440dd80ae002c27a812b10f20c9c43b40bb81ba02ec311807908ad037615b80bb81ba1b5c07f806100ae002c191857f0b0e187c27a857709f6184407a866f0bee3e0c5e4813102d60534070812b118a002c19180610cde3e0c03c80ff0cae009c78280bb162200cc7bb413180160c8c07a861100c219bc5e48f830aee15fc2fb807901fe038459c812b80ae195c0058027223e1fb45a281f115e103d6339806081bb) (ReplayFast.packedGroup 6 0x3d400340878aaa21d2042c4910fb901f66e58de9041631da013c2f5004d01ce07a819280e3041c2d4405d8cfa0fa2023c67b1655010e06180d2807f43dc07e829c807b01f454940318c1a1852011c0232306068c01191830052046c013c045056a07aa011c0df0045009626380011865008e3628023060e01cc5d981091789008e64b8bdb022201cc18386c4803746c487b400f834e14248f5400d807a003c5a9800d161e2d1c0128b49004e2a7c00d8185031a06245b08b231e86208406380bd01862d3c56d8a8114be132408582110a51006e0138a9f004600945a4801b001a2c3c019800f16a600f427984ef02e61bcc01881a5007e2c8c0238b4f06d2010c35a404786ee032c009403f803600c40d284f309de003458781730dde1b7c0138a9f004600945a48033001e2d4c01e920d169e0ddc416801315b603147468a5e806313cc277800d161e05cc37886e9004a2d2400d800f16a613b457c8153039600c41b4836d169e2d8441081ad1646022c0e88a5e806313cc277800d161e05cc37886e909da2be40a9801b004e1bd43cf86f3153e008c0128b49006600f435a80a50a3a2d8429f823501c5009e00d800d161e13cc27784ed01c242741378af9030e41e2012c16d001e2d4c1b28b47001a2c3c01e84f309e213bc22580250e7e1cdc39986f30e861b640b98175031a0624102821116c22c8c54081ab06ea047c5a68abd068e41f41e9913f14bd006e0068b0f001e2d4c27984ef166e062c0b986f10e72037c54f801b16920d94012401b966e0034587818b09e613bc0b986f1001e2d4c37a879f004e2d8406f8a9f191e1ba4018801b15f100c627984ed04f60552013c4ef09da196c0cc836d0a81003614f8b37001e2d4c01e84ef09da00345b0865b03320db438f402589e213b4225832e801b0a7c59b82a30542293427984ed001a00fc15182a1149a184c0238031164600340d0829f166e003c5a9803d006a0d7c02e8b4f0172009c5a4831920fe1bec57c80e1004a2a7c13d910880bb0dfc4168adb016a009c5a4927907722d5a018c00d053e2cdc15182a1149a13cc2768031007f020c06a850701c22be454f827b00e20552018c2a305422934309803f0062011e5a683750a6100fe01f8b4f008702dc056817115b500fe052813c8063003c5a9835f006a003414f8b37007a293427984ed004e2d2406486fb15f203840128a9f0d6609ec5bb4027801e2d4c1af8035007a13c427784ed004e45a4023871b0e8e1ccc1a4832f08d2112c1578151153d00360d0829f166e0a8c150800f16a6293401f80e50322065457c8b230286032410f8b49001a010c5a68c8d02ce141401880510aa2096c10c808707620c7a021c0c10af60c7a018c4f109da20840d58013169e2a0406380c307aa2b6c52f84c907520cb2007ca4d01be003c0188b0f053e2cdc64780e5033206440ca861316c22be4591838115760a7487b8143019212041218505010a3c8a018c00f0316063459b91a716c1003e06f8a9f004600f427984ef00622c3c01981730dde003c56d8043150202a43548359090201745a7836306ba0dac5a48b4d20ee2d8202ec12b16ad010e0928b5c801f13cc2778031161e05cc378803301be2a7c01184f1022a2af40678177001d00c606f8a9f053e0a8459b8c8f01d22b6c018837909ce11f2018c115157a033c01184f309e2010c3098029023600245408af90062017487b81430336440c35381cb04061afc52d8a5e8087010c01e8a4d09de13b423f847d0cae024c1ac82b116c2103c38d40e9853e2cdc0c78197027e2d241bc80e9090104fe0cb818f053e2cdc06f8a9f0046303409f8657006a43fc5a6413f832e00f409f8f4106ce2d820cbc0b7016a2d3c591819d0f89063e06f829f191e00a209fc3811576120405280e98cae3032072ca4d031606640c88b0f16c22be415082a3027d038e1858b228087137c5ab403d89e613bc021803d15b6038c0748a9f166e0a7c0708b0f0dce03920bbc05d02e3046c54040e589e613b4137828d02aa2be201ec03d008613cc277811502362af45a38a8100ba03945878173111e461a072c29f166e03940b6c0df153d044e58c908f1cda08bc18e9208812f110408940959982025c04a414d829a35d209bc1371c5d04d609a8d6482d711dc8298f4c82cb194c5b441638f424b220afc5bf0d19057606f895882b3135427084e309ba0412057c7fb015d055e2448df4826b04d4709414d9c8a132471f41498052051e84d865324ee081a0a2c64121aa3ce204bc141012d04fe283808281eb135c07a410d86ea043428f8264827b0dfc55d401ba0fe006c8bf41379c2e09e467b41358992385a078c0f1154e1a2c30086090ef612342b8856905b104c6078912c825b398c0008e2c82473ed4511411982b215d2082c05f09d503fe97784c124ee194c07dc5c9040d03e620090da81ef42440a181e080cf019c4548645119103d6269805e81df3fb452b406d8842429202fc4e100bd012e03681b2800f001c02540d7800e035a076c00701f103ae003855c81cf001c2f440dd800e06fa06cc00718b50356003833481a7001c59a40cd800e08a2064c007062d0306003933480db001c03640bb800e3b32059c007240102be0039024803f001c00f40ab800e0eda049c0070ccd0246003908a810f001c2c84083800e)) (q (ReplayFast.packedGroup 6 0x341c09a806116de0c4c02e86a50b4612ca02ec657258a00a465f405ba13605ec14f811b023e086c05e89771e26240c1b88105060a011c0878b6f05160cc412d85ab096500b6002913f0236047c0018037006a35fc6888bf1005a067405e8a5d053e028c4818d8f1aca00646c391f906de46e438b8d7b1b063db41d4830516c6466a016c11b1ab2001400180351afe35d489f8bf1053e0c447ee810d22e6014c290817b213605fc016880b1ab2016c3ff81d10466351c42f8edd0b42406202dc2f9103900b608d811f00063c4c2c780868007046c0198d490066001402d913f17fa00dc01c811f1a32040409786e11eda00cc002805b227e2ff401a8dcf00063f746e6919d1ba21754016405b806a00cc6e78b1d000a046c6a4805b02260ad484881f500e242546e18dd31ba204146ea84c9022d016e019811b1a92047c68c80290013016c036400580660014004811b1a91002601980050012371c01a8dcf07ce0fac08f8d1900ba003458e810101262ff2004c033000a372c08f8d190592046c6a4810300d90016050809b013e001404a8a0c800b0a7c059829f01c200a404f809b0142046c08f8035012a025c1f0810d1dee001448190ff0d42255a002c005006e00245718c991dd63442004c0090173001401b8d6519aa04d470b8e0f0896036a004c0b9001236cc6d58db71a8e36c4264865b128d02e601b803b196233dc67f80b78cb6303204bcd311c2233bc0048dac812b05ec0bf821300260e5c1bf887280bb046c02e40878d060bc4179809321ee03845f88d47175607443f5405d823e017404386830fee0f9c1f58bfb0127035c8c1406d806e00e40364087806a047c69882c5006e00e413482e30376046c6bf805f00db03cc36d812e80bf04048c18c2680bb047c73c405b858a0032029c2f30346003600688a6808f213440182f9102900f65b482b50bf2037c17a84608063131c8e6400d810e232c023800d1106017443f864f0576192402d906b006209ac070801500a621d417c838305ca0c4401e824d012a203a029c69f118a16c49a4930b113223044e183430a56014c1cd405b90fe097c34f88c50c9205bc02f82e51eca016c43a405f82de16c415d91a50fc61c1402f80150621017e1188241272621d202ec047001a434419d4047801a011c17a8cbc808f1924441804710ea0be42df8f090fc219f443f825f0706025c4634047801a011c9a0816f00b74d2444c930b02662302023c047010e1a92023c00d0d464c2c02d88c4801b011c350805d017202dc32488830cfa003443a85bf05f2410c3f187df1d0e231443788c70466223402f86070125003605c88c5016e003403e805b80b6231a006c0b7110621fc08c82f7001a231c12f867d1146016c95987a880bb02e405b864911062314451843d0182231c02d846900da21d403e908f10fe046417b852b001a0172036c4690c5a02dc2d8886f11060be47b4865902520b3c0a287e10fbe21fc45d853d1d0e03442d3806d1e050306350804681731a8c023c8b1010e232c02388c500cf46943f0876b0c923cac4514047914602dc45880870d3e019c44188c7008e22ac05c87e11f5e057c44c83ef10e902e63b58f2a816f232c043d10b0d36226445886970d32231c46280870802230484d84c10a9e22aa043c8c5068616e445888c708da17ea02fc05f093221fa02fc88304de046402f88c104be021c985887511963da43f082f90c8219f445380978f1e18bc13788a3087a49243df827901c22a8a043d31311561a6c458910b11323aac451405f9106097c441867d0a6613bc45187a9114d016e46080b7114e017c44185330b62270c0b5889911622a3c25d88ab1e22025c3f1825d0d121e8416d805b010e21ba05bc62d1145017e02f86570d0a475a02fc05f0cc6165445d90d110fe097c05b82e50a6616c433c80b910ea3da43f08459114d02e609d824106220a9c68a40b78a66190402f85950cc622ec868887f070621d49a488991386229a02fc13b270e14cc32085b10f321e3c32e846500be229c3e788990d0e12ec0b187e2816b12cc25040b381be3152056c65301f64bba052c637014902a623380f8814b2024791409581fa05a2049c1b10dfa14340ad407d856a098c32a928880f731fc2648c8280e30dc4841406182ae356200ac0df002a046c1878225023a01ec049887500520c1c0304015860e046c08a811d02760c3c15182a11cf20a7c052807102f2276c65e8014807f16049974015a20e0054070807d0fb200fc7b086a480fb4d2c03e4071861e047408a813b053e0a8c03d811b00e205ec4ed8cbd005200540708875015200fc23f8095026d02a613f84fd041a31bc13b8c5c80e30a7c50686fb00520054070887504fe083427e8ae318de01c462240a5853e39e493b909b0ab228348f486fb002a038403ec11909f901ee03d8029056a01ec01483070bf101ee183813b061a01f41518cbd002a0384052803d053a066c4ed80fd00f5029600a80e121ee00f203ec11b023a0c3c112807d10e901ee04a847f1c1601ec71140938fd231941048c6a808f10fc23c87c90eba18b40a0862b1eb6011c228819904be0984852408b83860334059822a801703bc19f4007861e094c003830501be002a003c09301be0c3c34f80070115024e129918323e60c3c34f8007024d022e18283c8800f) (ReplayFast.packedGroup 6 0x3801500ee000401482b5008a0c4400280030012475c33f801f02ca1a4c039812102862fcc827802700850026000815d0051000e15a8311000a0114001815d23ad000e2ac85d102c90006006806f00022dbc0078001001a01bc26380290006051c8eb4003860e0004180800d00de131c007847f0012341c005802904de0c1402982e5005a00e40388059016230cc0968e1b0006008473440098602003403784c7001e11fc000800b00520c141838053095a03fc8eb800923060efc5d88010801300d426384ad072609bc1828301060e005c009820500da044c02f808b00120ae4020835506420ee45d6813500c200c40d74013802e011c01a800d06020c1c02980130066017409380df0095004e1828301060e004a00bc30506020c1c01b8013975a004600d8060801f0004005800d00de131c014801101ce098c3278f8f01a20034180830700a6078401e819f01ee01342d387fb08fa4e24052800f1072206c24b816080232dbc03740018016003403784c700520c1c0008075024200440098681095a29b2009c0e7002612441c8401381ce13141c784470c9e0072008c02904c6003403784c700020484092864f1f1e01d40058305060e014c00884c5071e005c75f8051009e106c00c80e70026007618c84ad103600f200cc03f0b1604348bc821306a5005e26380190026037c03d4013888e039a008c64f04c61a04073803d033e03dc222804d003a0204009400b801a01bc263802904c60c141838053004a008c01586971f1e193c259802f024200ec905808f011a01440278019002e019403180490d02037c8b8800b00aa029c3618010809312cc262860f0306172c1f88447021a039c5cf8b330bb22e2201dc4b3072100be03784c7005212cc01780f7117100be03784c7005212cc0178b9b01cd00be0b081268057003403784c7004a00040a491d6804700a401180ff23ae03dc092802a804b003403784c70052098c183803b004a00048c98023005e047c05a80790b1e0e7c00e814b051e2eaa017c4c7023e0a8c05a839f00ad00ae25988b8804712bc08f8022804b0c1c000812700a600ac23f923301be12cc01780490049015e340826301a2020c222805b0079006e09a803100a6001c014826f035e006c8c1800701be047c5d5403181be015a008c02b080e2612006c2f10052001e00680070076231c453801100d21f82008c007000a0044465896b1e2222642df8f0710e900460188007801a4ca400880071196019c46390730fc2229c034c46b1145019e008800711961a844588067114d017603591e500d20172035c06b07ba479203ac69b00e901ee2568ab080eb1a5c000401180520032003c5d700210016002800680e303b4003406d8272001a02cc059000d017e06e800680bb0364003405ba59a001a023c0bb000d0106875800680771a7c00340398bde001a01bc5e5000d00d62d180068067106400340318d32001a016c429000d006e0a6820d00f63162008cca722161a6c003802b248200a444c88ab114e02a44514009892e0212001c0030bd9001e003801b0011001e4628007123a006c52489fd0c9200444b7930f0fc21dac79589e48023004450882dd00510046008801b1492001c462932912de333c078401b93fa1a6c00d8a110d2e291c3228123221626dc7c0838d0eed006e00380ad0021001e462802d002201f451f801b13fa01bc0188a492216059400f89b702de10ec003402d93fa004403e8a3f003625bc34b9091149205bc03f88c51e22146c3ef834106861dd44db81310e2a284200dd009002300a4462400980ea2312003c3430b720102002c6a3060a001c34c869f061e00340a78e7b0959000e004809900060874102811b006e00e401a829f02f206040028d7f1ab2359448187f500e2361c6c78c03006500160018009043a046c14f9277030205e404c809d0446088410280050022006c7ee89030fea39ac038802d00ea318c0758088805b00dc01c803b025e1b94385802d1bba37ec05b8e00805b00dc01d823d0bae2cbc082805d0d49006e008800300120a7c0be809d0446088408f8035170234c48c980ab015e0244433805f1dba037c04b40118006002410e829f040a047c01b8039007600d40088d31184e38446f78101025e3f6c37181cb03a21c6400d8dac8023047c004809900060a7c0bc821d002206041518205000a240c3fa80710556011c692802d1821011e01b803b008e00b45678d3d1a6e035432d80291819011e01b8039185e30ac61b8c070bb200ce32d8858805b00e4019803502023b9c36f872f05f6146c42b4011806e00ec01a8e3b1a5e308470689030fea04046068e450cb6392a004c02d000a44fc08f8003007200d40049173141a45ac6988c271b5a37bc0808ee70d82299a004c003053e00b4002913f023e00dc01c803b006a05ec0048e3b1a5e30847068fdd021a04047738c0d1c6e392c370865b1eda391410780111c7d00260168005227e047c01a80471a62309c0808008808f000c0168005227e046c7ee810d0a42016c0238051017e0d3c18e806d02b230541e2882880db014423e829f213600dc01d806d0d4a195c962802901be303405c406d85460a8434f85f725da15e431e8082808f046c001829f000a016c086909b02f600b4051890300263cb41b88105008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26327 : (runProg 6 (evenMask 217) (s26327,get4 s26327 0) p26327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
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
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h62 h64 h75 h78 h79 h91 h96 h106 h126 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u11 := (R u75 Z493 75)
  have u76 := (R u91 (R u79 (R u75 Z525 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z531 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z538 75) 79) 91)
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have good : Claims4 f s26327 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4206,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1127,(R (R (R Z5814 u62 62) u107 107) u126 126),Z1127,Z1127⟩,⟨Z2038,Z6819,Z2038,Z2038⟩,⟨(R u57 Z2921 57),(R Z7685 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z258,(R Z4819 u78 78),Z258,Z258⟩,⟨Z1310,Z6061,Z1310,Z1310⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z7027 u46 46),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z654,(R (R Z5266 u62 62) u126 126),Z654,Z654⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6378,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2582,Z7294,Z2582,Z2582⟩,Z3536⟩,⟨⟨(R u91 Z961 91),(R Z5665 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1864 68),(R Z6644 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),(R Z7475 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4486,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1167,(R (R Z5845 u62 62) u126 126),Z1167,Z1167⟩,⟨Z2064,(R (R Z6853 u47 47) u95 95),Z2064,Z2064⟩,⟨(R u121 Z2942 121),(R Z7735 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4865 u78 78) u106 106),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u91 (R u75 Z1381 75) 91),Z6130,(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨Z2345,Z7070,Z2345,Z2345⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u79 (R u75 Z744 75) 79),(R (R Z5312 u62 62) u126 126),(R u79 (R u75 Z744 75) 79),(R u79 (R u75 Z744 75) 79)⟩,⟨Z1706,Z6450,Z1706,Z1706⟩,⟨Z2658,Z7348,Z2658,Z2658⟩,Z3589⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5715 u62 62) u106 106) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R Z6702 u47 47),Z1924,Z1924⟩,⟨(R u117 Z2780 117),(R Z7522 u95 95),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4643 u62 62) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 Z1210 96),(R (R Z5866 u62 62) u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2095 57),Z6895,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3000 57),(R Z7785 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4896 u62 62) u78 78) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1433 96),(R Z6260 u95 95),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u79 Z2443 79),(R Z7098 u95 95),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3373⟩,⟨⟨(R u1 Z819 1),Z5405,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1765,Z6514,Z1765,Z1765⟩,⟨Z2690,Z7400,Z2690,Z2690⟩,Z3641⟩,⟨⟨(R u117 Z1064 117),(R (R Z5756 u106 106) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,Z6742,Z1966,Z1966⟩,⟨(R u53 Z2822 53),(R Z7579 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4722 u62 62) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1254 57),Z5990,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2214 u11 11) u47 47),Z6966,(R (R Z2214 u11 11) u47 47),(R (R Z2214 u11 11) u47 47)⟩,⟨(R Z3075 u64 64),(R Z7838 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R Z5162 u107 107),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨Z1498,Z6318,Z1498,Z1498⟩,⟨(R u128 Z2494 128),(R Z7134 u47 47),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3470⟩,⟨⟨Z905,(R Z5552 u107 107),Z905,Z905⟩,⟨(R u4 Z1828 4),Z6561,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2718,Z7439,Z2718,Z2718⟩,Z3710⟩,⟨⟨Z1105,(R Z5782 u106 106),Z1105,Z1105⟩,⟨Z2010,Z6780,Z2010,Z2010⟩,⟨(R Z2884 u64 64),(R Z7643 u95 95),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4246 u62 62) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1134,(R (R Z5821 u62 62) u126 126),Z1134,Z1134⟩,⟨Z2046,Z6829,Z2046,Z2046⟩,⟨(R u57 Z2928 57),(R Z7694 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4845 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1325,Z6078,Z1325,Z1325⟩,⟨(R (R Z2316 u46 46) u47 47),Z7055,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R Z3233 u64 64)⟩,⟨⟨Z660,(R Z5274 u106 106),Z660,Z660⟩,⟨(R u96 Z1649 96),Z6394,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2602,(R Z7298 u95 95),Z2602,Z2602⟩,Z3547⟩,⟨⟨(R u4 Z976 4),(R Z5677 u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),(R Z6660 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),Z7481,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4507 u62 62) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1178,Z5851,Z1178,Z1178⟩,⟨Z2068,(R Z6870 u46 46),Z2068,Z2068⟩,⟨Z2946,(R Z7755 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4875 u78 78) u107 107),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1409,Z6146,Z1409,Z1409⟩,⟨(R (R Z2395 u106 106) u126 126),Z7075,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3319⟩,⟨⟨Z758,(R (R Z5361 u62 62) u126 126),Z758,Z758⟩,⟨Z1729,Z6469,Z1729,Z1729⟩,⟨Z2665,(R Z7364 u95 95),Z2665,Z2665⟩,Z3595⟩,⟨⟨(R u68 Z1013 68),Z5734,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,Z6719,Z1937,Z1937⟩,⟨(R u117 Z2786 117),(R Z7533 u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4666 u62 62) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1216 96),(R (R Z5871 u62 62) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2138,Z6919,Z2138,Z2138⟩,⟨(R u57 Z3011 57),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4902 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1450,(R Z6278 u46 46),Z1450,Z1450⟩,⟨Z2472,Z7113,Z2472,Z2472⟩,Z3384⟩,⟨⟨(R u65 Z849 65),(R (R Z5413 u62 62) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z6537,Z1789,Z1789⟩,⟨Z2697,(R Z7420 u47 47),Z2697,Z2697⟩,Z3671⟩,⟨⟨Z1070,(R (R (R Z5766 u62 62) u106 106) u126 126),Z1070,Z1070⟩,⟨Z1972,Z6746,Z1972,Z1972⟩,⟨(R u117 Z2843 117),(R (R Z7601 u46 46) u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4731 u62 62) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6010,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2245,(R Z6978 u46 46),Z2245,Z2245⟩,⟨(R u128 Z3089 128),(R (R Z7849 u46 46) u47 47),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5176 u62 62) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1506,(R Z6334 u46 46),Z1506,Z1506⟩,⟨(R u128 Z2500 128),(R (R Z7141 u46 46) u95 95),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3489⟩,⟨⟨Z914,(R (R Z5570 u62 62) u126 126),Z914,Z914⟩,⟨(R u4 Z1836 4),(R Z6581 u95 95),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),(R Z7449 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3718⟩,⟨⟨Z1113,(R (R (R Z5786 u62 62) u106 106) u126 126),Z1113,Z1113⟩,⟨Z2021,(R Z6784 u95 95),Z2021,Z2021⟩,⟨(R u128 Z2896 128),(R (R Z7657 u47 47) u95 95),(R u128 Z2896 128),(R u128 Z2896 128)⟩,(R (R Z3967 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4307 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,(R (R Z5833 u62 62) u126 126),Z1146,Z1146⟩,⟨Z2055,(R Z6836 u47 47),Z2055,Z2055⟩,⟨(R u121 Z2932 121),(R Z7715 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z281,(R Z4853 u78 78),Z281,Z281⟩,⟨Z1332,Z6094,Z1332,Z1332⟩,⟨Z2322,(R Z7059 u95 95),Z2322,Z2322⟩,(R u128 Z3243 128)⟩,⟨⟨Z669,(R (R Z5290 u62 62) u126 126),Z669,Z669⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6410,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2610,(R Z7304 u47 47),Z2610,Z2610⟩,Z3566⟩,⟨⟨(R u4 Z984 4),(R (R Z5691 u62 62) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),(R Z6676 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z7501,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4581 u62 62) u106 106) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1182,Z5856,Z1182,Z1182⟩,⟨Z2078,Z6876,Z2078,Z2078⟩,⟨(R u57 Z2954 57),(R (R Z7763 u46 46) u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4887 u62 62) u78 78) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z6156 u46 46),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z7079 u47 47),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3341⟩,⟨⟨(R Z780 u15 15),(R (R (R Z5380 u62 62) u106 106) u126 126),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1739,(R Z6478 u46 46),Z1739,Z1739⟩,⟨Z2670,(R Z7380 u47 47),Z2670,Z2670⟩,Z3611⟩,⟨⟨(R u53 Z1027 53),Z5744,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1949 u46 46),Z6732,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2808 53),(R Z7554 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4686 u62 62) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1222 96),Z5958,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2159 u46 46),Z6934,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3036 121),Z7810,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5086 u62 62) u126 126),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1469,Z6286,Z1469,Z1469⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7123,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3413⟩,⟨⟨Z885,Z5525,Z885,Z885⟩,⟨(R Z1814 u67 67),Z6546,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2704,Z7427,Z2704,Z2704⟩,Z3677⟩,⟨⟨Z1088,(R Z5774 u106 106),Z1088,Z1088⟩,⟨Z1976,Z6768,Z1976,Z1976⟩,⟨(R u117 Z2847 117),(R Z7620 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3862⟩⟩,⟨⟨⟨Z225,(R Z4767 u78 78),Z225,Z225⟩,⟨Z1289,Z6022,Z1289,Z1289⟩,⟨Z2253,(R Z6997 u46 46),Z2253,Z2253⟩,(R u128 Z3096 128)⟩,⟨⟨Z609,(R (R Z5190 u62 62) u126 126),Z609,Z609⟩,⟨(R u96 Z1527 96),Z6342,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7158,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3500⟩,⟨⟨(R Z938 u27 27),(R (R Z5584 u62 62) u126 126),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1851 68),Z6606,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),(R Z7456 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3729⟩,⟨⟨Z1118,(R Z5797 u107 107),Z1118,Z1118⟩,⟨Z2026,(R Z6790 u47 47),Z2026,Z2026⟩,⟨(R u128 Z2903 128),Z7673,(R u128 Z2903 128),(R u128 Z2903 128)⟩,(R Z4039 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4413 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1156,Z5838,Z1156,Z1156⟩,⟨Z2059,(R Z6845 u47 47),Z2059,Z2059⟩,⟨(R u121 Z2936 121),Z7725,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z315 79),(R (R (R Z4857 u62 62) u78 78) u126 126),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1338,Z6118,Z1338,Z1338⟩,⟨Z2334,(R Z7065 u47 47),Z2334,Z2334⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u79 Z735 79),(R (R Z5305 u62 62) u126 126),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u65 Z1694 65),Z6430,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z7329 u47 47),Z2635,Z2635⟩,Z3583⟩,⟨⟨(R u4 Z990 4),Z5704,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1911 117),(R (R Z6690 u46 46) u47 47),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2757 53),(R Z7513 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4614 u62 62) u107 107) u126 126),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1205,Z5861,Z1205,Z1205⟩,⟨Z2082,Z6886,Z2082,Z2082⟩,⟨(R u121 Z2976 121),(R Z7774 u95 95),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4891 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6238,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u79 Z2431 79),(R Z7086 u95 95),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3355⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z5388 u62 62) u107 107) u126 126),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1761,Z6494,Z1761,Z1761⟩,⟨Z2681,Z7390,Z2681,Z2681⟩,Z3633⟩,⟨⟨(R u117 Z1056 117),(R (R Z5750 u62 62) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,Z6737,Z1961,Z1961⟩,⟨(R u53 Z2818 53),Z7567,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4713 u62 62) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1228 96),Z5978,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2191,(R Z6943 u47 47),Z2191,Z2191⟩,⟨Z3062,(R (R Z7827 u46 46) u47 47),Z3062,Z3062⟩⟩,⟨⟨Z461,(R (R Z5146 u62 62) u126 126),Z461,Z461⟩,⟨Z1473,Z6306,Z1473,Z1473⟩,⟨Z2485,(R Z7128 u95 95),Z2485,Z2485⟩,Z3420⟩,⟨⟨Z897,Z5538,Z897,Z897⟩,⟨Z1818,(R Z6554 u46 46),Z1818,Z1818⟩,⟨Z2714,(R Z7431 u47 47),Z2714,Z2714⟩,Z3692⟩,⟨⟨Z1099,(R Z5778 u106 106),Z1099,Z1099⟩,⟨(R Z2001 u47 47),Z6774,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2878,(R Z7634 u95 95),Z2878,Z2878⟩,Z3875⟩⟩,⟨⟨⟨Z249,(R Z4793 u78 78),Z249,Z249⟩,⟨Z1300,Z6046,Z1300,Z1300⟩,⟨Z2264,(R Z7018 u46 46),Z2264,Z2264⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u79 Z641 79),Z5207,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1568,Z6361,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7165,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3528⟩,⟨⟨(R u91 Z948 91),Z5659,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1859 68),Z6622,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),(R Z7464 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3738⟩,⟨⟨Z1123,(R (R (R Z5805 u62 62) u107 107) u126 126),Z1123,Z1123⟩,⟨Z2030,Z6801,Z2030,Z2030⟩,⟨(R u57 Z2914 57),(R Z7678 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4227,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1128,(R Z5815 u107 107),Z1128,Z1128⟩,⟨Z2040,Z6823,Z2040,Z2040⟩,⟨(R u57 Z2922 57),(R Z7688 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z264,(R (R (R Z4824 u62 62) u78 78) u126 126),Z264,Z264⟩,⟨Z1311,Z6062,Z1311,Z1311⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7028 u47 47),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z655,Z5267,Z655,Z655⟩,⟨(R u96 Z1646 96),Z6379,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2585,Z7295,Z2585,Z2585⟩,Z3539⟩,⟨⟨(R Z966 u67 67),(R Z5669 u106 106),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1871,Z6646,Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z7476 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4490,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1174,(R (R Z5848 u62 62) u126 126),Z1174,Z1174⟩,⟨Z2065,(R Z6854 u95 95),Z2065,Z2065⟩,⟨(R u121 Z2943 121),(R Z7736 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z330 u67 67),(R (R (R (R Z4866 u62 62) u78 78) u106 106) u126 126),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R u91 (R u75 Z1387 75) 91),(R Z6133 u95 95),(R u91 (R u75 Z1387 75) 91),(R u91 (R u75 Z1387 75) 91)⟩,⟨Z2346,Z7071,Z2346,Z2346⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u79 Z746 79),(R Z5330 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,Z6453,Z1712,Z1712⟩,⟨Z2660,(R Z7349 u46 46),Z2660,Z2660⟩,Z3591⟩,⟨⟨(R u68 Z1008 68),(R Z5721 u107 107),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1925,Z6713,Z1925,Z1925⟩,⟨(R u117 Z2782 117),Z7525,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4658,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1211,Z5867,Z1211,Z1211⟩,⟨(R u57 Z2100 57),(R Z6897 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3001 57),(R (R Z7787 u46 46) u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4898 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1438 96),Z6262,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u79 Z2447 79),Z7107,(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3375⟩,⟨⟨(R u65 Z840 65),Z5409,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R Z6518 u46 46),Z1782,Z1782⟩,⟨Z2692,Z7401,Z2692,Z2692⟩,Z3642⟩,⟨⟨(R u117 Z1065 117),(R (R Z5758 u106 106) u107 107),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,Z6743,Z1968,Z1968⟩,⟨(R u117 Z2833 117),(R Z7585 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4727,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5998,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2215 u11 11) u47 47),(R Z6967 u46 46),(R (R Z2215 u11 11) u47 47),(R (R Z2215 u11 11) u47 47)⟩,⟨(R u128 Z3083 128),(R (R Z7843 u46 46) u47 47),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5163 u62 62) u107 107) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1499 u95 95),Z6322,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u128 Z2496 128),Z7135,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3471⟩,⟨⟨Z908,(R (R (R Z5557 u62 62) u107 107) u126 126),Z908,Z908⟩,⟨(R u4 Z1831 4),Z6562,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R Z7440 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3712⟩,⟨⟨Z1107,(R Z5783 u106 106),Z1107,Z1107⟩,⟨Z2011,Z6781,Z2011,Z2011⟩,⟨(R u128 Z2890 128),(R Z7649 u47 47),(R u128 Z2890 128),(R u128 Z2890 128)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4247 u62 62) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1135,(R (R Z5826 u62 62) u126 126),Z1135,Z1135⟩,⟨Z2050,(R Z6830 u95 95),Z2050,Z2050⟩,⟨(R u57 Z2929 57),(R Z7700 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z277,(R Z4846 u78 78),Z277,Z277⟩,⟨Z1326,Z6082,Z1326,Z1326⟩,⟨(R (R Z2318 u46 46) u47 47),Z7056,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z663,(R (R (R Z5275 u62 62) u106 106) u126 126),Z663,Z663⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6402,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2607,Z7301,Z2607,Z2607⟩,Z3548⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5678 u62 62) u107 107) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1888 53),(R Z6662 u47 47),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2749 117),(R (R Z7483 u46 46) u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4545 u62 62) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1179 u95 95),(R (R Z5852 u62 62) u126 126),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2071,(R Z6871 u47 47),Z2071,Z2071⟩,⟨(R u57 Z2948 57),(R Z7756 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4881 u62 62) u78 78) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1410,Z6150,Z1410,Z1410⟩,⟨(R (R Z2396 u78 78) u106 106),Z7076,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3331⟩,⟨⟨Z771,(R (R Z5371 u62 62) u126 126),Z771,Z771⟩,⟨Z1734,Z6470,Z1734,Z1734⟩,⟨Z2666,(R Z7365 u95 95),Z2666,Z2666⟩,Z3596⟩,⟨⟨(R u68 Z1015 68),(R (R Z5736 u62 62) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1945 u46 46),(R Z6722 u95 95),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2789 117),(R Z7543 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4667 u62 62) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1217 96),(R (R Z5872 u62 62) u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2151,(R Z6923 u95 95),Z2151,Z2151⟩,⟨(R u57 Z3013 57),(R (R Z7794 u47 47) u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4903 u62 62) u78 78) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1453,(R Z6280 u46 46),Z1453,Z1453⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7114 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3385⟩,⟨⟨Z859,(R (R Z5415 u62 62) u126 126),Z859,Z859⟩,⟨Z1797,Z6538,Z1797,Z1797⟩,⟨Z2700,Z7424,Z2700,Z2700⟩,Z3672⟩,⟨⟨Z1076,(R Z5768 u106 106),Z1076,Z1076⟩,⟨Z1973,Z6764,Z1973,Z1973⟩,⟨(R u117 Z2844 117),(R (R Z7602 u47 47) u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4752 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6014 u46 46),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2246,(R Z6979 u47 47),Z2246,Z2246⟩,(R u128 Z3090 128)⟩,⟨⟨(R u4 Z564 4),(R (R Z5181 u62 62) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1508,(R Z6336 u46 46),Z1508,Z1508⟩,⟨Z2502,(R Z7143 u95 95),Z2502,Z2502⟩,Z3493⟩,⟨⟨Z915,(R (R Z5575 u62 62) u126 126),Z915,Z915⟩,⟨(R u4 Z1837 4),(R Z6582 u95 95),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),(R Z7450 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3719⟩,⟨⟨Z1114,(R Z5787 u106 106),Z1114,Z1114⟩,⟨Z2022,Z6787,Z2022,Z2022⟩,⟨(R u128 Z2899 128),Z7662,(R u128 Z2899 128),(R u128 Z2899 128)⟩,(R Z3979 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4310,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1151,Z5834,Z1151,Z1151⟩,⟨Z2056,(R Z6839 u95 95),Z2056,Z2056⟩,⟨(R u121 Z2933 121),(R Z7720 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4854 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1335,Z6106,Z1335,Z1335⟩,⟨Z2323,Z7062,Z2323,Z2323⟩,(R u128 Z3245 128)⟩,⟨⟨(R Z677 u46 46),Z5294,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u1 Z1663 1),Z6418,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,Z7305,Z2611,Z2611⟩,Z3568⟩,⟨⟨(R u4 Z986 4),(R (R Z5696 u62 62) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1905 117),(R Z6678 u47 47),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,Z7502,Z2753,Z2753⟩,Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1186,(R (R Z5858 u62 62) u126 126),Z1186,Z1186⟩,⟨Z2079,(R (R Z6878 u46 46) u47 47),Z2079,Z2079⟩,⟨(R u57 Z2955 57),(R Z7764 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4888 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1420 u32 32),(R Z6158 u47 47),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z7080,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3351⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z5381 u106 106),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1744,(R Z6480 u46 46),Z1744,Z1744⟩,⟨Z2671,(R Z7384 u46 46),Z2671,Z2671⟩,Z3613⟩,⟨⟨(R u53 Z1032 53),(R (R Z5745 u62 62) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1950 u46 46),Z6733,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2809 53),(R Z7558 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4687 u62 62) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1223 96),Z5966,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2160,Z6935,Z2160,Z2160⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7812 u46 46) u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z440,(R Z5106 u107 107),Z440,Z440⟩,⟨Z1470,Z6294,Z1470,Z1470⟩,⟨Z2481,(R Z7124 u46 46),Z2481,Z2481⟩,Z3415⟩,⟨⟨Z887,Z5528,Z887,Z887⟩,⟨(R (R Z1815 u67 67) u107 107),Z6549,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2706,Z7428,Z2706,Z2706⟩,Z3680⟩,⟨⟨Z1090,(R Z5775 u106 106),Z1090,Z1090⟩,⟨Z1977,Z6769,Z1977,Z1977⟩,⟨(R u117 Z2848 117),(R Z7624 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3863⟩⟩,⟨⟨⟨Z228,(R Z4780 u78 78),Z228,Z228⟩,⟨Z1290,Z6030,Z1290,Z1290⟩,⟨Z2254,(R Z6998 u47 47),Z2254,Z2254⟩,(R u128 Z3097 128)⟩,⟨⟨(R Z620 u15 15),(R (R Z5192 u62 62) u126 126),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 Z1528 96),Z6350,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7159 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3505⟩,⟨⟨(R Z941 u27 27),(R (R Z5586 u62 62) u126 126),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1853 68),Z6610,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),(R (R Z7457 u46 46) u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3733⟩,⟨⟨Z1119,(R Z5798 u107 107),Z1119,Z1119⟩,⟨Z2027,Z6791,Z2027,Z2027⟩,⟨Z2904,(R Z7674 u46 46),Z2904,Z2904⟩,(R (R (R Z4041 u62 62) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4414 u62 62) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1158,Z5839,Z1158,Z1158⟩,⟨Z2060,Z6846,Z2060,Z2060⟩,⟨(R u121 Z2937 121),(R (R Z7727 u46 46) u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z316 79),(R (R (R Z4859 u78 78) u106 106) u107 107),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1339,Z6122,Z1339,Z1339⟩,⟨Z2336,Z7066,Z2336,Z2336⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u79 (R u75 Z736 75) 79),Z5307,(R u79 (R u75 Z736 75) 79),(R u79 (R u75 Z736 75) 79)⟩,⟨(R u65 Z1698 65),(R Z6434 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z7338,Z2639,Z2639⟩,Z3585⟩,⟨⟨(R u68 Z999 68),(R (R Z5705 u62 62) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),(R (R Z6692 u46 46) u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),Z7516,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z4615 u62 62) u107 107) u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1206 u32 32),(R (R Z5862 u62 62) u126 126),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2083,Z6888,Z2083,Z2083⟩,⟨(R u121 Z2981 121),(R (R Z7779 u47 47) u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4892 u62 62) u78 78) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6246,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u79 Z2436 79),Z7089,(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3357⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5389 u107 107),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1762 u106 106),Z6502,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2683,(R (R Z7392 u46 46) u47 47),Z2683,Z2683⟩,Z3635⟩,⟨⟨(R u117 Z1058 117),(R (R Z5752 u62 62) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,Z6738,Z1963,Z1963⟩,⟨(R u53 Z2819 53),(R Z7574 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4714 u62 62) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1231,Z5982,Z1231,Z1231⟩,⟨(R Z2210 u47 47),Z6953,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3072,(R Z7834 u47 47),Z3072,Z3072⟩⟩,⟨⟨Z462,(R (R Z5148 u106 106) u107 107),Z462,Z462⟩,⟨(R Z1495 u95 95),Z6309,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2491,Z7131,Z2491,Z2491⟩,Z3441⟩,⟨⟨Z899,(R (R Z5540 u62 62) u126 126),Z899,Z899⟩,⟨(R u4 Z1822 4),(R Z6556 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2715,Z7434,Z2715,Z2715⟩,Z3696⟩,⟨⟨Z1100,(R Z5779 u106 106),Z1100,Z1100⟩,⟨(R Z2002 u47 47),(R Z6775 u46 46),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2880 u64 64),(R Z7639 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3880⟩⟩,⟨⟨⟨Z250,(R Z4794 u78 78),Z250,Z250⟩,⟨Z1302,Z6050,Z1302,Z1302⟩,⟨Z2268,(R Z7019 u47 47),Z2268,Z2268⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z645,(R (R Z5233 u62 62) u126 126),Z645,Z645⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z6362,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7167 u46 46) u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3530⟩,⟨⟨(R u91 Z952 91),Z5660,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1860 68),Z6630,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R Z7465 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3739⟩,⟨⟨Z1124,(R (R (R Z5809 u62 62) u107 107) u126 126),Z1124,Z1124⟩,⟨Z2032,(R Z6809 u95 95),Z2032,Z2032⟩,⟨(R u57 Z2917 57),(R Z7679 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4182 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4243,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,(R (R (R Z5816 u62 62) u107 107) u126 126),Z1129,Z1129⟩,⟨Z2042,(R Z6825 u46 46),Z2042,Z2042⟩,⟨(R u57 Z2926 57),Z7691,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z270,(R Z4838 u78 78),Z270,Z270⟩,⟨Z1313,Z6070,Z1313,Z1313⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7031 u46 46) u47 47),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3211⟩,⟨⟨Z657,(R (R Z5268 u106 106) u107 107),Z657,Z657⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6382,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2599,Z7296,Z2599,Z2599⟩,Z3540⟩,⟨⟨Z970,(R (R (R Z5670 u62 62) u106 106) u126 126),Z970,Z970⟩,⟨(R u53 Z1874 53),Z6654,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),(R Z7479 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4505 u62 62) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1176 u95 95),Z5849,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2066,(R Z6860 u47 47),Z2066,Z2066⟩,⟨(R u121 Z2944 121),(R (R Z7737 u46 46) u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z334,(R (R Z4873 u78 78) u107 107),Z334,Z334⟩,⟨(R (R u91 Z1389 91) u95 95),Z6138,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2347,Z7072,Z2347,Z2347⟩,(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨(R u79 (R u75 Z749 75) 79),(R Z5331 u107 107),(R u79 (R u75 Z749 75) 79),(R u79 (R u75 Z749 75) 79)⟩,⟨Z1720,Z6461,Z1720,Z1720⟩,⟨Z2661,(R Z7350 u47 47),Z2661,Z2661⟩,Z3593⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5723 u62 62) u107 107) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1928,Z6716,Z1928,Z1928⟩,⟨(R u117 Z2783 117),Z7526,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4659,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1212,(R (R Z5868 u62 62) u126 126),Z1212,Z1212⟩,⟨(R u121 Z2126 121),(R Z6898 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3002 57),(R (R Z7788 u47 47) u95 95),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4899 u62 62) u78 78) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1447,Z6270,Z1447,Z1447⟩,⟨(R Z2448 u107 107),Z7108,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3378⟩,⟨⟨(R u65 Z843 65),(R (R Z5410 u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z6526,Z1787,Z1787⟩,⟨Z2693,Z7406,Z2693,Z2693⟩,Z3644⟩,⟨⟨(R u117 Z1067 117),(R (R (R (R Z5759 u62 62) u106 106) u107 107) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,(R Z6744 u46 46),Z1970,Z1970⟩,⟨(R u117 Z2835 117),Z7586,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4729 u62 62) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1268 121),Z6002,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,(R Z6968 u47 47),Z2242,Z2242⟩,⟨(R u128 Z3084 128),(R Z7844 u46 46),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5170 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,Z6326,Z1500,Z1500⟩,⟨(R u128 Z2497 128),(R Z7139 u95 95),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3472⟩,⟨⟨Z911,(R (R Z5564 u62 62) u126 126),Z911,Z911⟩,⟨(R u4 Z1833 4),(R Z6570 u95 95),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),(R Z7441 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3713⟩,⟨⟨Z1108,(R (R (R Z5784 u62 62) u106 106) u126 126),Z1108,Z1108⟩,⟨Z2012,Z6782,Z2012,Z2012⟩,⟨(R u128 Z2893 128),(R Z7655 u95 95),(R u128 Z2893 128),(R u128 Z2893 128)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4305 u62 62) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1137,Z5829,Z1137,Z1137⟩,⟨Z2052,Z6833,Z2052,Z2052⟩,⟨(R u121 Z2930 121),(R (R Z7702 u47 47) u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4847 u62 62) u78 78) u126 126),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1328,(R Z6086 u46 46),Z1328,Z1328⟩,⟨(R (R Z2319 u46 46) u47 47),Z7057,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z664,(R Z5282 u107 107),Z664,Z664⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6406,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2608,Z7302,Z2608,Z2608⟩,Z3550⟩,⟨⟨(R u4 Z980 4),(R (R Z5685 u62 62) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1891 53),Z6666,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2750 117),(R Z7484 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4546 u62 62) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1180 u95 95),Z5854,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2072,(R Z6874 u46 46),Z2072,Z2072⟩,⟨(R u57 Z2949 57),(R Z7759 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4883 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6153 u46 46),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z7077,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,Z3333⟩,⟨⟨Z773,(R (R Z5373 u106 106) u107 107),Z773,Z773⟩,⟨Z1735,Z6471,Z1735,Z1735⟩,⟨Z2667,(R (R Z7366 u46 46) u95 95),Z2667,Z2667⟩,Z3603⟩,⟨⟨(R u68 Z1016 68),Z5740,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1946 u46 46),Z6725,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2806,(R Z7549 u47 47),Z2806,Z2806⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4671,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1219 96),Z5914,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2157 u46 46),(R Z6928 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3027 121),Z7803,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z384,(R Z5064 u107 107),Z384,Z384⟩,⟨Z1458,(R Z6282 u47 47),Z1458,Z1458⟩,⟨(R (R Z2476 u46 46) u47 47),(R Z7119 u95 95),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,Z3388⟩,⟨⟨Z864,(R (R Z5417 u62 62) u126 126),Z864,Z864⟩,⟨Z1803,Z6541,Z1803,Z1803⟩,⟨Z2701,(R Z7425 u95 95),Z2701,Z2701⟩,Z3674⟩,⟨⟨Z1077,(R Z5769 u106 106),Z1077,Z1077⟩,⟨Z1974,Z6766,Z1974,Z1974⟩,⟨(R u117 Z2845 117),(R Z7609 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4764 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R Z6016 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,(R Z6983 u95 95),Z2248,Z2248⟩,Z3092⟩,⟨⟨(R u4 Z566 4),(R (R Z5185 u62 62) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1517,(R Z6337 u47 47),Z1517,Z1517⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7150,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3495⟩,⟨⟨Z916,(R (R Z5579 u62 62) u126 126),Z916,Z916⟩,⟨(R u4 Z1838 4),(R Z6594 u95 95),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),Z7451,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3721⟩,⟨⟨Z1115,(R (R (R Z5788 u62 62) u106 106) u126 126),Z1115,Z1115⟩,⟨Z2024,Z6788,Z2024,Z2024⟩,⟨(R u128 Z2900 128),Z7667,(R u128 Z2900 128),(R u128 Z2900 128)⟩,(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4395,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1154,(R (R Z5835 u62 62) u126 126),Z1154,Z1154⟩,⟨Z2057,Z6843,Z2057,Z2057⟩,⟨(R u121 Z2934 121),(R Z7723 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4855 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1336,Z6110,Z1336,Z1336⟩,⟨Z2325,Z7063,Z2325,Z2325⟩,(R Z3263 u95 95)⟩,⟨⟨(R u79 (R u75 Z732 75) 79),(R (R Z5296 u62 62) u126 126),(R u79 (R u75 Z732 75) 79),(R u79 (R u75 Z732 75) 79)⟩,⟨(R u65 Z1689 65),Z6422,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R Z7317 u47 47),Z2623,Z2623⟩,Z3581⟩,⟨⟨(R u4 Z987 4),(R (R Z5700 u62 62) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),Z6682,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),(R Z7508 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4583 u62 62) u106 106) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1198,Z5859,Z1198,Z1198⟩,⟨Z2080,(R Z6879 u46 46),Z2080,Z2080⟩,⟨(R u57 Z2956 57),(R Z7766 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4889 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6162,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2429,Z7083,Z2429,Z2429⟩,Z3352⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5382 u107 107),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1750,Z6486,Z1750,Z1750⟩,⟨Z2677,(R Z7388 u46 46),Z2677,Z2677⟩,Z3620⟩,⟨⟨(R u53 Z1038 53),Z5746,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,Z6735,Z1954,Z1954⟩,⟨(R u53 Z2810 53),(R Z7562 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3830⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u67 67) 68) u76 76),(R (R Z4702 u62 62) u126 126),(R (R u68 (R Z174 u67 67) 68) u76 76),(R (R u68 (R Z174 u67 67) 68) u76 76)⟩,⟨Z1224,Z5970,Z1224,Z1224⟩,⟨(R Z2161 u46 46),Z6940,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7824 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z453,(R (R Z5113 u62 62) u126 126),Z453,Z453⟩,⟨Z1471,Z6298,Z1471,Z1471⟩,⟨(R u128 Z2483 128),(R Z7125 u47 47),(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3417⟩,⟨⟨Z888,(R (R Z5530 u62 62) u126 126),Z888,Z888⟩,⟨(R (R Z1816 u67 67) u107 107),Z6550,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2707,Z7429,Z2707,Z2707⟩,Z3684⟩,⟨⟨Z1093,(R Z5776 u106 106),Z1093,Z1093⟩,⟨Z1984,(R Z6770 u95 95),Z1984,Z1984⟩,⟨Z2857,(R Z7630 u47 47),Z2857,Z2857⟩,Z3866⟩⟩,⟨⟨⟨Z242,(R (R (R Z4782 u62 62) u78 78) u126 126),Z242,Z242⟩,⟨Z1291,Z6038,Z1291,Z1291⟩,⟨Z2256,(R (R Z7005 u46 46) u95 95),Z2256,Z2256⟩,Z3098⟩,⟨⟨(R u79 Z639 79),(R Z5199 u107 107),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1537 96),Z6354,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7163 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3506⟩,⟨⟨(R Z943 u27 27),(R Z5654 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1854 68),(R Z6614 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),(R (R Z7458 u47 47) u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3735⟩,⟨⟨Z1120,(R (R (R Z5800 u62 62) u107 107) u126 126),Z1120,Z1120⟩,⟨Z2028,Z6794,Z2028,Z2028⟩,⟨(R u128 Z2905 128),(R Z7675 u47 47),(R u128 Z2905 128),(R u128 Z2905 128)⟩,(R (R (R Z4042 u62 62) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R (R Z4415 u62 62) u126 126),(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1161,(R (R Z5841 u62 62) u126 126),Z1161,Z1161⟩,⟨Z2061,(R Z6850 u95 95),Z2061,Z2061⟩,⟨(R u121 Z2938 121),(R Z7728 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4861 u78 78) u106 106),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1340,Z6126,Z1340,Z1340⟩,⟨Z2342,Z7068,Z2342,Z2342⟩,(R u128 Z3307 128)⟩,⟨⟨(R u79 (R u75 Z738 75) 79),(R (R Z5308 u62 62) u126 126),(R u79 (R u75 Z738 75) 79),(R u79 (R u75 Z738 75) 79)⟩,⟨(R u65 Z1700 65),(R Z6440 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,(R Z7339 u46 46),Z2646,Z2646⟩,Z3586⟩,⟨⟨(R u68 Z1002 68),(R (R Z5707 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),(R Z6694 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),(R Z7518 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4641 u62 62) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1207 u32 32),Z5863,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2086 57),Z6890,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7783 u46 46) u95 95),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4894 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1429 91),Z6253,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2441,Z7090,Z2441,Z2441⟩,Z3359⟩,⟨⟨(R u1 Z814 1),(R (R Z5395 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u106 106),Z6506,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2684,(R Z7395 u47 47),Z2684,Z2684⟩,Z3637⟩,⟨⟨(R u117 Z1059 117),(R (R Z5754 u106 106) u107 107),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1964,(R Z6739 u95 95),Z1964,Z1964⟩,⟨(R u53 Z2820 53),(R Z7575 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4715 u62 62) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1235,Z5986,Z1235,Z1235⟩,⟨(R (R Z2212 u11 11) u47 47),(R Z6956 u47 47),(R (R Z2212 u11 11) u47 47),(R (R Z2212 u11 11) u47 47)⟩,⟨(R Z3073 u64 64),Z7835,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z466,(R Z5154 u106 106),Z466,Z466⟩,⟨(R Z1496 u95 95),Z6310,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u128 Z2492 128),Z7132,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3456⟩,⟨⟨Z901,(R (R (R Z5549 u62 62) u106 106) u126 126),Z901,Z901⟩,⟨(R u4 Z1825 4),(R Z6557 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2716,Z7437,Z2716,Z2716⟩,Z3707⟩,⟨⟨Z1101,(R Z5780 u106 106),Z1101,Z1101⟩,⟨Z2007,(R Z6776 u47 47),Z2007,Z2007⟩,⟨(R Z2881 u64 64),(R Z7640 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3881⟩⟩,⟨⟨⟨Z251,(R Z4795 u78 78),Z251,Z251⟩,⟨Z1303,Z6054,Z1303,Z1303⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z7023 u46 46),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R (R Z5256 u62 62) u126 126),(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,⟨(R u96 Z1643 96),Z6370,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2576,(R Z7168 u46 46),Z2576,Z2576⟩,Z3531⟩,⟨⟨(R u91 Z954 91),(R (R Z5661 u62 62) u126 126),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1862 68),Z6634,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),Z7468,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3741⟩,⟨⟨Z1125,(R (R (R Z5812 u62 62) u107 107) u126 126),Z1125,Z1125⟩,⟨Z2033,(R Z6815 u47 47),Z2033,Z2033⟩,⟨(R u57 Z2918 57),Z7680,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4245 u62 62) u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1132,Z5819,Z1132,Z1132⟩,⟨Z2044,(R Z6826 u47 47),Z2044,Z2044⟩,⟨(R u57 Z2927 57),(R Z7693 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4842 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1319,Z6074,Z1319,Z1319⟩,⟨Z2295,Z7053,Z2295,Z2295⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z658,(R Z5272 u106 106),Z658,Z658⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z6386 u46 46),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2601,Z7297,Z2601,Z2601⟩,Z3545⟩,⟨⟨(R u4 Z973 4),(R Z5676 u107 107),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),(R Z6658 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),(R Z7480 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4506 u62 62) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1177 u95 95),(R (R Z5850 u62 62) u126 126),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2067,(R Z6866 u47 47),Z2067,Z2067⟩,⟨(R u121 Z2945 121),(R Z7739 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R (R Z4874 u62 62) u78 78) u107 107) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1394,Z6142,Z1394,Z1394⟩,⟨Z2376,(R Z7073 u95 95),Z2376,Z2376⟩,Z3317⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R (R Z5338 u62 62) u126 126),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1726,Z6462,Z1726,Z1726⟩,⟨Z2663,(R Z7358 u46 46),Z2663,Z2663⟩,Z3594⟩,⟨⟨(R u68 Z1012 68),(R (R Z5730 u62 62) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1931,Z6718,Z1931,Z1931⟩,⟨(R u117 Z2785 117),(R Z7528 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4665 u62 62) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1213 96),(R (R Z5869 u62 62) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R (R Z2131 u73 73) u106 106) u107 107),Z6917,(R (R (R Z2131 u73 73) u106 106) u107 107),(R (R (R Z2131 u73 73) u106 106) u107 107)⟩,⟨(R u57 Z3010 57),(R Z7789 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4901 u62 62) u78 78) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1448,Z6274,Z1448,Z1448⟩,⟨Z2454,Z7112,Z2454,Z2454⟩,Z3382⟩,⟨⟨(R u65 Z845 65),Z5412,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z6533 u95 95),Z1788,Z1788⟩,⟨Z2694,(R Z7408 u47 47),Z2694,Z2694⟩,Z3651⟩,⟨⟨(R u117 Z1069 117),(R (R Z5760 u106 106) u107 107),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,(R Z6745 u47 47),Z1971,Z1971⟩,⟨(R u117 Z2836 117),(R Z7594 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4730 u62 62) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),Z6006,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,Z6976,Z2243,Z2243⟩,⟨Z3086,(R Z7846 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z561 4),Z5171,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1505,Z6330,Z1505,Z1505⟩,⟨(R u128 Z2499 128),(R Z7140 u95 95),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3488⟩,⟨⟨Z913,Z5568,Z913,Z913⟩,⟨(R u4 Z1834 4),(R Z6578 u95 95),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),(R Z7444 u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3716⟩,⟨⟨Z1110,(R Z5785 u106 106),Z1110,Z1110⟩,⟨Z2016,Z6783,Z2016,Z2016⟩,⟨(R u128 Z2894 128),(R (R Z7656 u46 46) u95 95),(R u128 Z2894 128),(R u128 Z2894 128)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4306 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1143,(R (R Z5830 u62 62) u126 126),Z1143,Z1143⟩,⟨Z2053,(R Z6835 u46 46),Z2053,Z2053⟩,⟨(R u121 Z2931 121),(R Z7709 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4852 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1331,(R Z6090 u47 47),Z1331,Z1331⟩,⟨(R Z2320 u46 46),Z7058,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R Z3237 u47 47)⟩,⟨⟨Z666,(R (R (R Z5283 u62 62) u107 107) u126 126),Z666,Z666⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6409,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2609,(R Z7303 u46 46),Z2609,Z2609⟩,Z3563⟩,⟨⟨(R u4 Z982 4),Z5686,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),(R Z6674 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),(R Z7486 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4547 u62 62) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1181 u95 95),(R (R Z5855 u62 62) u126 126),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2077,(R Z6875 u47 47),Z2077,Z2077⟩,⟨(R u57 Z2950 57),(R Z7760 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4885 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1418 u27 27),(R Z6154 u46 46),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z7078 u46 46),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,Z3337⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5379 u106 106),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1736,Z6474,Z1736,Z1736⟩,⟨Z2668,(R (R Z7367 u47 47) u95 95),Z2668,Z2668⟩,Z3606⟩,⟨⟨Z1023,(R (R Z5741 u62 62) u126 126),Z1023,Z1023⟩,⟨(R Z1948 u46 46),(R Z6727 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2807 53),Z7552,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4685 u62 62) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1221,Z5954,Z1221,Z1221⟩,⟨(R Z2158 u46 46),Z6933,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7806,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5071 u62 62) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1459,(R Z6284 u47 47),Z1459,Z1459⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7122,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3390⟩,⟨⟨Z882,Z5521,Z882,Z882⟩,⟨(R (R Z1813 u67 67) u107 107),Z6545,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2703,Z7426,Z2703,Z2703⟩,Z3675⟩,⟨⟨Z1087,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1087,Z1087⟩,⟨Z1975,Z6767,Z1975,Z1975⟩,⟨(R u117 Z2846 117),(R Z7615 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1288,(R Z6018 u47 47),Z1288,Z1288⟩,⟨Z2249,(R Z6989 u47 47),Z2249,Z2249⟩,(R u128 Z3095 128)⟩,⟨⟨Z599,(R (R Z5188 u62 62) u126 126),Z599,Z599⟩,⟨(R Z1521 u32 32),(R Z6338 u47 47),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7155 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3498⟩,⟨⟨Z917,(R (R Z5582 u62 62) u126 126),Z917,Z917⟩,⟨(R u68 Z1848 68),Z6602,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),(R Z7455 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3726⟩,⟨⟨Z1116,(R (R (R Z5794 u62 62) u107 107) u126 126),Z1116,Z1116⟩,⟨Z2025,(R Z6789 u46 46),Z2025,Z2025⟩,⟨(R u128 Z2902 128),(R Z7670 u47 47),(R u128 Z2902 128),(R u128 Z2902 128)⟩,(R Z4023 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4411,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1155,(R (R Z5837 u62 62) u126 126),Z1155,Z1155⟩,⟨Z2058,(R Z6844 u46 46),Z2058,Z2058⟩,⟨(R u121 Z2935 121),(R Z7724 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4856 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1337,Z6114,Z1337,Z1337⟩,⟨Z2328,(R Z7064 u46 46),Z2328,Z2328⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u79 Z733 79),(R (R Z5301 u62 62) u126 126),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1692 65),Z6426,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z7323 u95 95),Z2634,Z2634⟩,Z3582⟩,⟨⟨(R u4 Z989 4),(R (R Z5703 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),(R (R Z6689 u46 46) u47 47),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),Z7510,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4613 u62 62) u107 107) u126 126),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1203 u32 32),(R (R Z5860 u62 62) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2081,(R Z6881 u47 47),Z2081,Z2081⟩,⟨(R u121 Z2974 121),(R (R Z7773 u47 47) u95 95),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4890 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1424 91),Z6234,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,Z7085,Z2430,Z2430⟩,Z3353⟩,⟨⟨(R Z784 u32 32),(R Z5387 u107 107),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1760 u106 106),Z6493,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2680,(R Z7389 u47 47),Z2680,Z2680⟩,Z3632⟩,⟨⟨(R u117 Z1053 117),(R (R Z5748 u62 62) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1959,Z6736,Z1959,Z1959⟩,⟨(R u53 Z2817 53),(R Z7564 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3831⟩⟩,⟨⟨⟨Z175,(R (R Z4703 u62 62) u126 126),Z175,Z175⟩,⟨(R u96 Z1226 96),Z5974,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2162 u46 46),(R Z6942 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3052,Z7825,Z3052,Z3052⟩⟩,⟨⟨Z459,(R (R Z5136 u62 62) u126 126),Z459,Z459⟩,⟨Z1472,Z6302,Z1472,Z1472⟩,⟨Z2484,Z7126,Z2484,Z2484⟩,Z3418⟩,⟨⟨Z895,Z5535,Z895,Z895⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z6553 u46 46),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2713,(R Z7430 u46 46),Z2713,Z2713⟩,Z3691⟩,⟨⟨Z1098,(R (R (R Z5777 u62 62) u106 106) u126 126),Z1098,Z1098⟩,⟨(R Z1998 u47 47),Z6773,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2859,Z7633,Z2859,Z2859⟩,Z3868⟩⟩,⟨⟨⟨Z248,(R (R Z4789 u78 78) u106 106),Z248,Z248⟩,⟨Z1299,Z6042,Z1299,Z1299⟩,⟨Z2258,(R (R Z7006 u47 47) u95 95),Z2258,Z2258⟩,Z3102⟩,⟨⟨(R u79 Z640 79),(R (R Z5206 u62 62) u126 126),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R Z1551 u78 78) u126 126),Z6358,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7164 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3527⟩,⟨⟨(R u91 Z945 91),Z5656,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1857 68),(R Z6618 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),(R Z7459 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3737⟩,⟨⟨Z1122,(R Z5804 u107 107),Z1122,Z1122⟩,⟨Z2029,Z6796,Z2029,Z2029⟩,⟨Z2908,Z7676,Z2908,Z2908⟩,(R (R (R Z4043 u62 62) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4474 u106 106),Z35,Z35⟩,⟨Z1162,Z5843,Z1162,Z1162⟩,⟨Z2062,(R (R Z6852 u46 46) u95 95),Z2062,Z2062⟩,⟨(R u121 Z2939 121),(R Z7730 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4864 u78 78) u106 106),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u91 (R u75 Z1375 75) 91),Z6129,(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨Z2344,Z7069,Z2344,Z2344⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u79 (R u75 Z742 75) 79),(R (R Z5310 u62 62) u126 126),(R u79 (R u75 Z742 75) 79),(R u79 (R u75 Z742 75) 79)⟩,⟨(R u65 Z1703 65),Z6442,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z7347,Z2649,Z2649⟩,Z3587⟩,⟨⟨(R u68 Z1004 68),(R Z5712 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),(R Z6696 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2763 53),Z7520,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4642 u62 62) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1208 u32 32),(R (R Z5864 u62 62) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2089 57),(R Z6892 u95 95),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2999,(R (R Z7784 u47 47) u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z367 68),(R Z4895 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1431 96),Z6254,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u79 Z2442 79),(R Z7091 u46 46),(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3372⟩,⟨⟨(R u1 Z817 1),(R (R Z5401 u62 62) u126 126),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u106 106),Z6510,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2689,Z7399,Z2689,Z2689⟩,Z3639⟩,⟨⟨(R u117 Z1062 117),(R (R Z5755 u106 106) u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,Z6740,Z1965,Z1965⟩,⟨(R u53 Z2821 53),Z7576,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4719,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),Z5989,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u11 11),Z6964,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R Z3074 u64 64),(R (R Z7837 u46 46) u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R (R Z488 u73 73) u76 76) u78 78) u106 106),(R (R (R Z5155 u62 62) u106 106) u126 126),(R (R (R (R Z488 u73 73) u76 76) u78 78) u106 106),(R (R (R (R Z488 u73 73) u76 76) u78 78) u106 106)⟩,⟨(R Z1497 u95 95),(R Z6314 u95 95),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2493,(R Z7133 u46 46),Z2493,Z2493⟩,Z3469⟩,⟨⟨Z903,(R Z5550 u106 106),Z903,Z903⟩,⟨(R u4 Z1827 4),(R Z6558 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2717,Z7438,Z2717,Z2717⟩,Z3708⟩,⟨⟨Z1103,(R (R (R Z5781 u62 62) u106 106) u126 126),Z1103,Z1103⟩,⟨Z2008,Z6777,Z2008,Z2008⟩,⟨(R Z2883 u64 64),Z7641,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3882⟩⟩,⟨⟨⟨Z254,(R (R (R Z4797 u62 62) u78 78) u126 126),Z254,Z254⟩,⟨Z1305,Z6058,Z1305,Z1305⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z7024 u47 47),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z653,(R Z5258 u106 106),Z653,Z653⟩,⟨(R u96 Z1644 96),Z6377,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2581,(R Z7170 u47 47),Z2581,Z2581⟩,Z3534⟩,⟨⟨(R u91 Z958 91),(R (R Z5663 u106 106) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1863 68),(R Z6638 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),(R Z7471 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3756⟩,⟨⟨Z1126,(R Z5813 u107 107),Z1126,Z1126⟩,⟨Z2035,Z6818,Z2035,Z2035⟩,⟨(R u57 Z2920 57),(R (R Z7682 u46 46) u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4187⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26327 ok26327)
