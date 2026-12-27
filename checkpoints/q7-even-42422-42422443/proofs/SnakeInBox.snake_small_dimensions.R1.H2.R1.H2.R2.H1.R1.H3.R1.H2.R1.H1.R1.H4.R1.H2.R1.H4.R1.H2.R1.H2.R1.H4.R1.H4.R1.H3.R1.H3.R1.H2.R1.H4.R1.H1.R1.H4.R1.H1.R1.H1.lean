import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s29313 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 140748494667812) (lf 90117)) (node (lf 8412490009117514285188) (lf 1144040757645852679) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 1035951066443415636) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 7674485122781442850828) (lf 1892455) (lf 1892455))) (node (node (lf 1384593) (lf 3162463) (lf 972886377069330488) (lf 1384593)) (node (lf 130304812916909) (lf 16912449620) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323533) (lf 1022413881966198798) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177933) (lf 7231916388498450808846) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 14362386518) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 8486511174787770613804) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1022420480244023328) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 990910675210141716) (lf 8389566517) (lf 8389566517))) (node (node (lf 981886983751221386) (lf 1026919680013271092) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107381) (lf 9298140896832749518900) (lf 12685107381) (lf 12685107381)) (node (lf 1135030266232520908) (lf 1022424880169648188) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3195139) (lf 120956614672410) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204359) (lf 3522875) (lf 1153018272770555942) (lf 1204359)) (node (lf 2751782949) (lf 131952938975276) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 9372081014206750490710) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 1153009474932572172) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476770955) (lf 3178857) (lf 1153030368875036732) (lf 11476770955)) (node (lf 61027123585063) (lf 126458870415456) (lf 61027123585063) (lf 61027123585063)) (node (lf 16040730767) (lf 846758100450377748) (lf 16040730767) (lf 16040730767)) (node (lf 16175194343) (lf 891790798524825614) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 16107217008) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 9371756733043346669614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 1022408385884373028) (lf 119311441649815) (lf 119311441649815)) (node (lf 1999064) (lf 1153011674626949142) (lf 1999064) (lf 1999064))) (node (node (lf 12684796045) (lf 112159112200268) (lf 12684796045) (lf 12684796045)) (node (lf 174826577149998) (lf 8412634134196832010298) (lf 174826577149998) (lf 174826577149998)) (node (lf 53332689952801) (lf 1130517868430622782) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293453) (lf 7231916398394055458848) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1351813) (lf 3260743) (lf 999895880608186416) (lf 1351813)) (node (lf 3959791659) (lf 112162266251316) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 9372081023002843512934) (lf 14564335817) (lf 14564335817)) (node (lf 811083) (lf 1153025967607234572) (lf 811083) (lf 811083))) (node (node (lf 112711552835723) (lf 3252619) (lf 1153030369411907652) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 8486285994806401679404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418129) (lf 846759199962005526) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057660081) (lf 6936696429023057936404) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963853893275631750) (lf 918828890909671468) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11946737814) (lf 8486529190285791756334) (lf 11946737814) (lf 11946737814)) (node (lf 12691792317210438467608) (lf 1022431475763118118) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304224522429) (lf 8191210135125922136086) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1297089471455625232) (lf 125353251864660) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685025441) (lf 9298140900131284402234) (lf 12685025441) (lf 12685025441)) (node (lf 123709890961569) (lf 124809335324742) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293463) (lf 7305793446681575456800) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204817) (lf 3359063) (lf 990910677089189936) (lf 204817)) (node (lf 33538393350181) (lf 126456320278586) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 1022424876948422668) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 6493947546356924235790) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 3506559) (lf 140752254009424) (lf 2214731789)) (node (lf 132503030849709) (lf 9298077842039919706156) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 1130506870898262042) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 1153018271562596372) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 918829990421299246) (lf 14563877013) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 7896125296833490157620) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 140752723509296) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061709118554334) (lf 990879889286758426) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 29140078338083) (lf 1080983766262743130) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161600707) (lf 8412724216084984234060) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 1130525566756962392) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 120957017325600) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286727) (lf 3522869) (lf 1153024869706203172) (lf 286727)) (node (lf 1368103) (lf 1144046255808168048) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 1144040757645852756) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 65427989127207) (lf 6936642381429482881036) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1646761) (lf 3473761) (lf 114356189265976) (lf 1646761)) (node (lf 130304812884109) (lf 125358687682646) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132676) (lf 1022431474152505358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 8191147080333092323342) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 14630838362) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 8855464070661142249516) (lf 1466515) (lf 1466515)) (node (lf 65426915254343) (lf 1022431475360464928) (lf 65426915254343) (lf 65426915254343)) (node (lf 2072821) (lf 140747421319188) (lf 2072821) (lf 2072821))) (node (node (lf 14832378011) (lf 1135006070465789957) (lf 14832378011) (lf 14832378011)) (node (lf 12685107381) (lf 9298167918430513791028) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701911) (lf 1130517868296405052) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 738678303577374752) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3547567) (lf 140748628885542) (lf 1597579)) (node (lf 3288670245) (lf 102266258800686) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 9298185953719744233562) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227497) (lf 1153011673955860492) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624270987) (lf 3359083) (lf 1153040264479834172) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 126459138850916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966907023) (lf 1022425976996937748) (lf 14966907023) (lf 14966907023)) (node (lf 1958119) (lf 120955809366030) (lf 1958119) (lf 1958119))) (node (node (lf 10182981044251920580612) (lf 16912523388) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 846776247694688404) (lf 9297996778346138517550) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 999917878962176198) (lf 1022420480512458788) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1007707) (lf 8191147084731138834454) (lf 1007707) (lf 1007707))) (node (node (lf 846764701211852940) (lf 1026932874152804428) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 17114325179) (lf 1008908577555513402) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457315872) (lf 1130525565012131902) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260687) (lf 990888685782564896) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3440973) (lf 1153024870511509552) (lf 319495)) (node (lf 11745468587) (lf 123157382692916) (lf 11745468587) (lf 11745468587)) (node (lf 6107521035) (lf 1022395190134030348) (lf 6107521035) (lf 6107521035)) (node (lf 1958125) (lf 990910674673270796) (lf 1958125) (lf 1958125))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 999920076709412932) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 810742496564248620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226405969936) (lf 1022431474689376278) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1085498367919390896) (lf 720657311219318804) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825410071) (lf 981879285827190828) (lf 3825410071) (lf 3825410071)) (node (lf 171527639564328) (lf 9298194936729743179822) (lf 171527639564328) (lf 171527639564328)) (node (lf 15101272265) (lf 124806381371440) (lf 15101272265) (lf 15101272265)) (node (lf 9445872513899808129212) (lf 8191246163922941165590) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15100813465) (lf 131950455947348) (lf 15100813465) (lf 15100813465)) (node (lf 104466222547104) (lf 9298167921729048674362) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709622460577) (lf 140752723689542) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277083) (lf 882793494874718240) (lf 3277083) (lf 3277083)))) (node (node (node (lf 598057) (lf 3178841) (lf 1153043562209460272) (lf 598057)) (node (lf 90673421238059478307651620) (lf 13690896460) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124496039062568972) (lf 1022435872064864268) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194661) (lf 7674566188674247294990) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 11543814188) (lf 120960775422040) (lf 5436088337)) (node (lf 11879686313) (lf 1008900880974118956) (lf 11879686313) (lf 11879686313)) (node (lf 14698602707) (lf 1130517866014703642) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 81370840236052) (lf 2007251) (lf 2007251))) (node (node (lf 50031738707987) (lf 1080959577006932014) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029098) (lf 9298077846437966217268) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 124807186710584) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105599) (lf 990888685379911706) (lf 2105599) (lf 2105599))) (node (node (lf 55528894308389) (lf 1135030260460388448) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042021443) (lf 9298185946023162839116) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930430971941) (lf 16846127208) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326247) (lf 1153012775078117412) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3277113) (lf 1153030367264423972) (lf 548875)) (node (lf 10847144907794660253702) (lf 98967589650476) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12027736550504384708614) (lf 8412697199984778100822) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108202919607636519910162470) (lf 8191029985643268849676) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 1812045835) (lf 3391845) (lf 122060555403320) (lf 1812045835)) (node (lf 8707709976289488486540) (lf 139652339056726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 1022439170734014478) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 140747018272782) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013707411) (lf 15033491552) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286643) (lf 9298239971626505338924) (lf 33538930286643) (lf 33538930286643)) (node (lf 52232641372183) (lf 124809335013408) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 720658407509721110) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832328845) (lf 102260219002885) (lf 14832328845) (lf 14832328845)) (node (lf 1548469) (lf 8855473082258443518004) (lf 1548469) (lf 1548469)) (node (lf 15101321431) (lf 124809335242812) (lf 15101321431) (lf 15101321431)) (node (lf 3227913) (lf 8191093047033168429088) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7969876236634862157862) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 119858445107246) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 8486529217773582450784) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 7674638245168773726220) (lf 909421) (lf 909421))) (node (node (lf 42334217707533) (lf 3408241) (lf 1153043563014766652) (lf 42334217707533)) (node (lf 97318524477583) (lf 131956831289446) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480043151502) (lf 1130525562193559572) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1958063) (lf 675621311724306452) (lf 1958063) (lf 1958063))) (node (node (lf 810731505810817156) (lf 17046741118) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 9371864819434403758126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 124809335046180) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056411) (lf 936831191234314262) (lf 2056411) (lf 2056411))) (node (node (lf 990895282450497676) (lf 1080976068271767559) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12819325103) (lf 1144016568389894202) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212113) (lf 1022435875822960708) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227925) (lf 936836688792453152) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3211601) (lf 7969876242132420296752) (lf 1368199)) (node (lf 11745452195) (lf 138550545711156) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 1022405085738827788) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 140752253452300) (lf 1941675) (lf 1941675))) (node (node (lf 11745239183) (lf 3473789) (lf 1153035867104346182) (lf 11745239183)) (node (lf 62125695672361) (lf 9371756731943835041836) (lf 62125695672361) (lf 62125695672361)) (node (lf 16174948557) (lf 1022439171270885398) (lf 16174948557) (lf 16174948557)) (node (lf 974965) (lf 7010501419716539875348) (lf 974965) (lf 974965))) (node (node (lf 5972893717) (lf 1080958477495304236) (lf 5972893717) (lf 5972893717)) (node (lf 1405154423310975000) (lf 9372080992216517935150) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 52232909905995) (lf 1022425978875985968) (lf 52232909905995) (lf 52232909905995)) (node (lf 69826975096895) (lf 990910675344359446) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 11208532131) (lf 139646433132551) (lf 11208532131) (lf 11208532131)) (node (lf 140750240481440) (lf 9298239979323086733370) (lf 140750240481440) (lf 140750240481440)) (node (lf 9445746397716005126304) (lf 138003474939984) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277089) (lf 1153030366995988512) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253511) (lf 3293529) (lf 120958896013368) (lf 1253511)) (node (lf 97318390292645) (lf 131955086458956) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1130525561656688652) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 1153009475066789902) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456911) (lf 12080685108) (lf 140752388325470) (lf 11879456911)) (node (lf 16174686353) (lf 8043744281021662281772) (lf 16174686353) (lf 16174686353)) (node (lf 14698569875) (lf 140752723329050) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 990895282047123476) (lf 2056371) (lf 2056371))) (node (node (lf 1270064576834265106) (lf 837768495663366196) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224227823600260169882) (lf 1026919677798547508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 138002668585016) (lf 15101305051) (lf 15101305051)) (node (lf 2105597) (lf 990895282449776666) (lf 2105597) (lf 2105597))) (node (node (lf 88255274414894044227608580) (lf 1080989263820882020) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55531042086981) (lf 9372081008709192351820) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 124809468772446) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 792723701350400036) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 140752253648932) (lf 1204357)) (node (lf 15503515811) (lf 119858310889516) (lf 15503515811) (lf 15503515811)) (node (lf 14430036163) (lf 8486529212276024311894) (lf 14430036163) (lf 14430036163)) (node (lf 130857387704486) (lf 6051252709085342334988) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 2885902347) (lf 3539301) (lf 140752387293240) (lf 2885902347)) (node (lf 34637904994343) (lf 131956025983066) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966988999) (lf 1130491477332590612) (lf 14966988999) (lf 14966988999)) (node (lf 7584210991) (lf 7305793436785970806798) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 15436128358) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 8043591159733843034158) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110882003) (lf 124805308022816) (lf 122610110882003) (lf 122610110882003)) (node (lf 17248985305) (lf 1153009475603660822) (lf 17248985305) (lf 17248985305))) (node (node (lf 14832378005) (lf 1080966174076698682) (lf 14832378005) (lf 14832378005)) (node (lf 12685058221) (lf 9372026952319524274228) (lf 12685058221) (lf 12685058221)) (node (lf 1144037465621479638) (lf 124807187071036) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178765) (lf 7674593220167616217120) (lf 3178765) (lf 3178765)))) (node (node (node (lf 303109) (lf 3342661) (lf 140748629278758) (lf 303109)) (node (lf 11879653541) (lf 131953073193006) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 9298194966416557129828) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 120955674755084) (lf 909411) (lf 909411))) (node (node (lf 9887797121270128132100) (lf 3391859) (lf 999920076306759742) (lf 9887797121270128132100)) (node (lf 96218744414351) (lf 139654083887216) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770662473870) (lf 1130491477466808342) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510992464) (lf 1153006176934510612) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1252047977019793414) (lf 810742494416699397) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12013854871) (lf 8855401021365870575662) (lf 12013854871) (lf 12013854871)) (node (lf 53332287332425) (lf 124805710282790) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050675347516) (lf 140747555143702) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297089471455625232) (lf 1144026464464650316) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17248542909) (lf 9298122885732774887482) (lf 17248542909) (lf 17248542909)) (node (lf 123710025179297) (lf 1130525565414785092) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162391) (lf 140748226232352) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204807) (lf 3375445) (lf 891809490222497840) (lf 204807)) (node (lf 12550758539) (lf 117660227125306) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 1022413881831981068) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 7305586271203111387150) (lf 1958059) (lf 1958059))) (node (node (lf 1140973581) (lf 3383707) (lf 990910679236673616) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 8855274919476792344620) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579089) (lf 140754333909014) (lf 132505178579089) (lf 132505178579089)) (node (lf 974931) (lf 1153012774004375572) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 1144008872278605868) (lf 10268893333) (lf 10268893333)) (node (lf 34638576115739) (lf 8855274923874838855732) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696389844703002650) (lf 138003474677808) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902398014) (lf 999881587628425238) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013854883) (lf 1080981567239487574) (lf 12013854883) (lf 12013854883)) (node (lf 97322144410151951708749891) (lf 1008918473160163404) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 843875) (lf 140752723771472) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 1153035864554209312) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253509) (lf 3440987) (lf 120959432949816) (lf 1253509)) (node (lf 103915728511141) (lf 14630469716) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 1022399588314824718) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389500973) (lf 7305658328797149446158) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940557) (lf 13691297868) (lf 14026940557) (lf 14026940557)) (node (lf 3557187619) (lf 8265123224305089069100) (lf 3557187619) (lf 3557187619)) (node (lf 12544308436063486623812) (lf 1130500274231050272) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1126034062429536434) (lf 1153029266679037972) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 12550627467) (lf 981883683739484212) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 8265105214304626065460) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218701) (lf 138003608223800) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105585) (lf 990906277566218266) (lf 2105585) (lf 2105585))) (node (node (lf 125905692598437) (lf 1135033558256893959) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840311491) (lf 1080981565829988436) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099008066820260004) (lf 5903597691702104670220) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178801) (lf 936838887815708708) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 7010609514903689986084) (lf 548869)) (node (lf 8412526037914533249156) (lf 1135039055815114757) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 1080987063388209236) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 65428391796839) (lf 990869992742436876) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1646737) (lf 3318163) (lf 108858631045176) (lf 1646737)) (node (lf 130304007577741) (lf 17046683732) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 846754801915494414) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177901) (lf 7674638246268285353998) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 14362001415) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 8855446056262632734764) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1130506871300915232) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564565) (lf 999920073488187412) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805797013) (lf 1026919677798285319) (lf 10805797013) (lf 10805797013)) (node (lf 12685107373) (lf 9371927873127721943092) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 891816086956720188) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 140752253567002) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335431) (lf 3244349) (lf 972868784883171366) (lf 1335431)) (node (lf 3288670247) (lf 138550008840236) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 8412724223781565628506) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243913) (lf 6493992581253686394892) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624254603) (lf 3260777) (lf 990906279847919676) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 131956428636256) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13624729743) (lf 1022420479438716948) (lf 13624729743) (lf 13624729743)) (node (lf 17114734831) (lf 1153030365788028942) (lf 17114734831) (lf 17114734831))) (node (node (lf 46732801122323) (lf 16107044871) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025196665124454420) (lf 837765193840148526) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631447) (lf 1022413883442593828) (lf 122609976631447) (lf 122609976631447)) (node (lf 2097368) (lf 8191102048734865047574) (lf 2097368) (lf 2097368))) (node (node (lf 14832279693) (lf 963882479369502796) (lf 14832279693) (lf 14832279693)) (node (lf 174830805049390) (lf 9298077849736501100602) (lf 174830805049390) (lf 174830805049390)) (node (lf 53332287299617) (lf 1130522266477199422) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 7305703374689027883040) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3293511) (lf 96764003024944) (lf 1613957)) (node (lf 3959808043) (lf 12080283700) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 9372081028500401651824) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 1153030365653811212) (lf 811051) (lf 811051))) (node (node (lf 11611021453) (lf 3449251) (lf 990906280384790596) (lf 11611021453)) (node (lf 8781442908838841073806) (lf 9297942734051098345516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192777) (lf 1130507970141470742) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419117745) (lf 7674566191972782178324) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1253401) (lf 94566926155820) (lf 1253401) (lf 1253401)) (node (lf 12752044182) (lf 9298185929530488422446) (lf 12752044182) (lf 12752044182)) (node (lf 15101272279) (lf 124809335062566) (lf 15101272279) (lf 15101272279)) (node (lf 9445872513900345131228) (lf 8191237156723686408214) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319065) (lf 125353386082388) (lf 1319065) (lf 1319065)) (node (lf 17248526513) (lf 9371927876426256826426) (lf 17248526513) (lf 17248526513)) (node (lf 141302345474257) (lf 138003474858054) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326231) (lf 7674728328156437577760) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335889) (lf 3408215) (lf 1153040263674527792) (lf 335889)) (node (lf 26941055082509) (lf 131953878499386) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386436) (lf 1022425976460066828) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1663147) (lf 6051252710184853962766) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 3539327) (lf 1153043564356943952) (lf 3288473613)) (node (lf 11879702697) (lf 9371864818334892130348) (lf 11879702697) (lf 11879702697)) (node (lf 6107619411) (lf 1022424877887946778) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 855765297222058004) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942553) (lf 95666437783598) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124557991190806554) (lf 8265060178308352278580) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245001371) (lf 140749300523056) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061709118554302) (lf 720660609754202138) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 55528894275619) (lf 1135026961925505114) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 8486511192379956658252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 124809469722718) (lf 1859779) (lf 1859779)) (node (lf 3211559) (lf 140752253616160) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548871) (lf 3178809) (lf 1153025969217847332) (lf 548871)) (node (lf 56628003266595) (lf 1144052852743716988) (lf 56628003266595) (lf 56628003266595)) (node (lf 12027736542807803314182) (lf 1135039055815114836) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273252903) (lf 7231790286609372577804) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7379454317793767374980) (lf 3490145) (lf 120960775290936) (lf 7379454317793767374980)) (node (lf 6936768500368374268044) (lf 126458199326806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 1022435872199081998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484301) (lf 792711606722494478) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422773267) (lf 15033171973) (lf 3422773267) (lf 3422773267)) (node (lf 12550824099) (lf 9371972904725949218860) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1130517866417356832) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007269) (lf 7674539171474529533974) (lf 2007269) (lf 2007269))) (node (node (lf 10403094669) (lf 1135006070465789959) (lf 10403094669) (lf 10403094669)) (node (lf 12685107373) (lf 9371954894725486215220) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 972880880249536572) (lf 69825364451415) (lf 69825364451415)) (node (lf 3383707) (lf 6936714450018637217824) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3359043) (lf 990895283255083046) (lf 1335443)) (node (lf 3825541157) (lf 112161863598126) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 9371972930014716657754) (lf 5436416069) (lf 5436416069)) (node (lf 13282128667113555558440) (lf 6936768482219049484300) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476885643) (lf 3391851) (lf 999920076172542012) (lf 11476885643)) (node (lf 97318524510375) (lf 131956697071716) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040648847) (lf 1022431474555158548) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 140752253468686) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981059645284720644) (lf 16912449543) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1098981675319574692) (lf 9371783754641110941742) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 999917878962176150) (lf 1022424878559035428) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1007675) (lf 792716004769005590) (lf 1007675) (lf 1007675))) (node (node (lf 990879889287708812) (lf 1026932871938015239) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1564847) (lf 1026922976333430842) (lf 1564847) (lf 1564847)) (node (lf 1585320401457250336) (lf 124807321288766) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326223) (lf 792721502327144480) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3457357) (lf 990896383437815856) (lf 581639)) (node (lf 11611234467) (lf 125356405981236) (lf 11611234467) (lf 11611234467)) (node (lf 1679563) (lf 1022398488668962828) (lf 1679563) (lf 1679563)) (node (lf 1941731) (lf 1153040261258608652) (lf 1941731) (lf 1941731))) (node (node (lf 1215980696489771014) (lf 3391869) (lf 140752253911108) (lf 1215980696489771014)) (node (lf 1450033) (lf 8264952087519248678956) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078722576) (lf 1130517865746268182) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9445818464107209818288) (lf 1153009475469443092) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5972893719) (lf 1026915281966759980) (lf 5972893719) (lf 5972893719)) (node (lf 171527639564312) (lf 9371981913024715604014) (lf 171527639564312) (lf 171527639564312)) (node (lf 15101272217) (lf 846773493613166640) (lf 15101272217) (lf 15101272217)) (node (lf 9335178535360133824700) (lf 990906277297782806) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1335331) (lf 138546787287045) (lf 1335331) (lf 1335331)) (node (lf 140750240579760) (lf 9371954898024021098554) (lf 140750240579760) (lf 140750240579760)) (node (lf 141302345441441) (lf 1022435876628267088) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178785) (lf 1153029267484344352) (lf 3178785) (lf 3178785)))) (node (node (node (lf 79791760605869320014184452) (lf 3211609) (lf 140749300367408) (lf 79791760605869320014184452)) (node (lf 90673421184014633310388236) (lf 117661435084876) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124497688531337228) (lf 124809334849548) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389533805) (lf 7969714093854136991758) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436219409) (lf 11543830572) (lf 140752254074968) (lf 5436219409)) (node (lf 11879686289) (lf 1080958476085788716) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 1130522264061280282) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 140747420925972) (lf 2007219) (lf 2007219))) (node (node (lf 50031738707979) (lf 1080959575597105159) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029082) (lf 9371864822732938641460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224362949183415074970) (lf 124807723647032) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249067233) (lf 1153018271965249562) (lf 17249067233) (lf 17249067233))) (node (node (lf 55528894341157) (lf 1144037459580928096) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 9298194953222417596492) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 17181671523) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 792723698129174564) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286739) (lf 3309881) (lf 990906278237306916) (lf 286739)) (node (lf 11745435815) (lf 102266124582956) (lf 11745435815) (lf 11745435815)) (node (lf 14430052551) (lf 9298140915524447191126) (lf 14430052551) (lf 14430052551)) (node (lf 108203214782563297027211302) (lf 1153003977374351372) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2885787659) (lf 3424613) (lf 14764802104) (lf 2885787659)) (node (lf 8707709974640019669132) (lf 123159932829786) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 124804100063246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 990895281644470286) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 15301910628) (lf 14161191059) (lf 14161191059)) (node (lf 33538661834773) (lf 9372026947921477763116) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215151174) (lf 138003474546720) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 990879889018322966) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832607387) (lf 102263507550266) (lf 14832607387) (lf 14832607387)) (node (lf 1548461) (lf 9298194940028278063156) (lf 1548461) (lf 1548461)) (node (lf 17114603743) (lf 999902478013808700) (lf 17114603743) (lf 17114603743)) (node (lf 3260681) (lf 738678306798600224) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3227973) (lf 1153030367398641702) (lf 1089541)) (node (lf 7046897705) (lf 123156980039726) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 9371972933313251541088) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 990888684440387596) (lf 893027) (lf 893027))) (node (node (lf 9887652990688889487364) (lf 3457393) (lf 140750105673788) (lf 9887652990688889487364)) (node (lf 105015240155279) (lf 138553901154406) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074081079438) (lf 124804502716436) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1974385) (lf 8191029990041315360788) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 17046683655) (lf 1237015) (lf 1237015)) (node (lf 1098981675319459988) (lf 1026916379263664174) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777753) (lf 1022439172210409508) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 120956345843734) (lf 2056379) (lf 2056379))) (node (node (lf 990895282853150860) (lf 1135019264605519877) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 17114325167) (lf 8043744288718243676218) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212065) (lf 124809335308356) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277077) (lf 120957016932384) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3244369) (lf 8191237171017337569328) (lf 1630343)) (node (lf 12550791339) (lf 139650057355316) (lf 12550791339) (lf 12550791339)) (node (lf 1663171) (lf 1130491476795719692) (lf 1663171) (lf 1663171)) (node (lf 1958115) (lf 140746884448268) (lf 1958115) (lf 1958115))) (node (node (lf 11745222795) (lf 3506557) (lf 120959567462470) (lf 11745222795)) (node (lf 62125695672337) (lf 837764094328520748) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027432081) (lf 1130525562327777302) (lf 14027432081) (lf 14027432081)) (node (lf 958547) (lf 7231862348601457147924) (lf 958547) (lf 958547))) (node (node (lf 3825475609) (lf 1080958476085460999) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 837768492375031860) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 1022431476434206768) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826438225983) (lf 999920073622405142) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11476967587) (lf 981902375437156438) (lf 11476967587) (lf 11476967587)) (node (lf 140750106263712) (lf 9372026955618059157562) (lf 140750106263712) (lf 140750106263712)) (node (lf 9445746397715736690848) (lf 1022439175163199568) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3326241) (lf 7969930276531855818784) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384583) (lf 3342681) (lf 140750105313336) (lf 1384583)) (node (lf 103915728511147) (lf 138552156323916) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 124803965845516) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 6493992582353198022670) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940559) (lf 12080701492) (lf 17181671528) (lf 14026940559)) (node (lf 8855234388183685070992) (lf 8265105209906579554348) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48933972369429) (lf 1022407286104293408) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859795) (lf 1153024868632461332) (lf 1859795) (lf 1859795))) (node (node (lf 1270064576834265098) (lf 918833288956182580) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1548349) (lf 1080962874132299828) (lf 1548349) (lf 1548349)) (node (lf 139103053766861) (lf 15235514424) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050865) (lf 1153024869035114522) (lf 17249050865) (lf 17249050865))) (node (node (lf 99517413499043) (lf 1080989262411497479) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926090784102505085681668) (lf 1008923970718318676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598382910851810972958756) (lf 138003608305758) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3359023) (lf 1153018272636338212) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 792724797640802342) (lf 1335429)) (node (lf 15503581351) (lf 123156845821996) (lf 15503581351) (lf 15503581351)) (node (lf 15503777987) (lf 9371972927815693402198) (lf 15503777987) (lf 15503777987)) (node (lf 1071983720075411622) (lf 6493974566855176880140) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5033385995) (lf 3408231) (lf 990899682778054716) (lf 5033385995)) (node (lf 26941189316623) (lf 138553095848026) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027382927) (lf 1022407285298987028) (lf 14027382927) (lf 14027382927)) (node (lf 8523735143) (lf 882783599270068238) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 15435874311) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864341) (lf 8412526041208705155118) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748119) (lf 137999447556128) (lf 119311441748119) (lf 119311441748119)) (node (lf 17181868248) (lf 738672806019235862) (lf 17181868248) (lf 17181868248))) (node (node (lf 12684894349) (lf 1080966172666970119) (lf 12684894349) (lf 12684894349)) (node (lf 16980091053) (lf 9372080995515052818484) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 140750105632828) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 1153012774809681952) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3162439) (lf 846773490995888176) (lf 565253)) (node (lf 96768366002340) (lf 138550143057966) (lf 96768366002340) (lf 96768366002340)) (node (lf 14564270279) (lf 9298240002412830916708) (lf 14564270279) (lf 14564270279)) (node (lf 1007727) (lf 140746884055052) (lf 1007727) (lf 1007727))) (node (node (lf 9887797121270329483268) (lf 3424627) (lf 140752253861950) (lf 9887797121270329483268)) (node (lf 105015105904783) (lf 139654889193596) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 1022408384944848918) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 6051252713483388846100) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118207768879251) (lf 810742499852582956) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819161239) (lf 9298122879135705120814) (lf 12819161239) (lf 12819161239)) (node (lf 53332287332377) (lf 846767996055027750) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711436586065756220) (lf 990895282181341206) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 158336117121048) (lf 1144026463994478599) (lf 158336117121048) (lf 158336117121048)) (node (lf 12819243169) (lf 9371909862027747311674) (lf 12819243169) (lf 12819243169)) (node (lf 123710025113761) (lf 124807723941956) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211543) (lf 990895282852429856) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335879) (lf 3424597) (lf 1153030368069730352) (lf 335879)) (node (lf 6862972516324592599178) (lf 119859250413626) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504331) (lf 124803965452300) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 990874390923231246) (lf 1859787) (lf 1859787))) (node (node (lf 2214731791) (lf 3408255) (lf 1153040265822011472) (lf 2214731791)) (node (lf 11216124826914660876304) (lf 9297996777246626889772) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609772716176) (lf 1130491477735243802) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974899) (lf 792714902036152340) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 1144008871808172039) (lf 10805780631) (lf 10805780631)) (node (lf 34638576050203) (lf 9297996781644673400884) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844702937114) (lf 1130525564072607792) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544365527102) (lf 140747555536918) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013887651) (lf 1080981565829988359) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 8486466156383682871372) (lf 13356277955) (lf 13356277955)) (node (lf 811075) (lf 140754334384208) (lf 811075) (lf 811075)) (node (lf 3227941) (lf 990910676015448096) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384581) (lf 3473755) (lf 107759119401016) (lf 1384581)) (node (lf 97318390243469) (lf 15033172052) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1022405085873045518) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 990883187016384526) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 13691314252) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 8855419034664868462636) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623764) (lf 124805307629600) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007157) (lf 1153030366190682132) (lf 2007157) (lf 2007157))) (node (node (lf 14698111115) (lf 1008905281503756340) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810925) (lf 9371909858729212428340) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101305037) (lf 15234564152) (lf 15101305037) (lf 15101305037)) (node (lf 2105569) (lf 1153035864151556122) (lf 2105569) (lf 2105569))) (node (node (lf 125906229469349) (lf 1135033558995271782) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 1026940568519524436) (lf 125907840344261) (lf 125907840344261)) (node (lf 1062975421309026468) (lf 6051171644292049518604) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211569) (lf 972867685371543588) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 7674692301558441803812) (lf 90119)) (node (lf 8412526040113556504708) (lf 1144046255673950320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878649892996) (lf 1135030259721961556) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 61029942616103) (lf 1152999579327774732) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1384601) (lf 3375457) (lf 120960238354488) (lf 1384601)) (node (lf 103915460010125) (lf 119861129461846) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 1022424877082640398) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484325) (lf 7969786151448175050766) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (node (lf 1532083) (lf 9298167914032467279916) (lf 1532083) (lf 1532083)) (node (lf 65427317923927) (lf 1022424878290599968) (lf 65427317923927) (lf 65427317923927)) (node (lf 7852564533) (lf 120956212019220) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805797005) (lf 1035926877187244039) (lf 10805797005) (lf 10805797005)) (node (lf 1548475) (lf 8412724202890844700724) (lf 1548475) (lf 1548475)) (node (lf 53332690034775) (lf 936852083230507068) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260675) (lf 140747823972378) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3309887) (lf 120957419585574) (lf 1204363)) (node (lf 3825541159) (lf 139649520484396) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 8855446081551400173658) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243881) (lf 7231862344203410636812) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403045515) (lf 3309929) (lf 1153035866433257532) (lf 10403045515)) (node (lf 91277957880799342247591950) (lf 138553498501216) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14966939791) (lf 1130507970007253012) (lf 14966939791) (lf 14966939791)) (node (lf 1974511) (lf 990906276760911886) (lf 1974511) (lf 1974511))) (node (node (lf 46732801155093) (lf 16107233392) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 7896044228741662457902) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211661586583) (lf 124805576065060) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024123) (lf 792716001547780118) (lf 1024123) (lf 1024123))) (node (node (lf 14832607381) (lf 981896877879017548) (lf 14832607381) (lf 14832607381)) (node (lf 1564859) (lf 9371864826031473524794) (lf 1564859) (lf 1564859)) (node (lf 1585320401457315920) (lf 124809335259198) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211535) (lf 7674638256163890004000) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122887) (lf 3342663) (lf 140749299974192) (lf 122887)) (node (lf 3959775267) (lf 117659824472116) (lf 3959775267) (lf 3959775267)) (node (lf 6107537483) (lf 138001326563388) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 990906276626694156) (lf 614443) (lf 614443))) (node (node (lf 13758505101) (lf 3187075) (lf 1153035866970128452) (lf 13758505101)) (node (lf 8781505959783715651726) (lf 9371729710346070769708) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192721) (lf 1022424877619511318) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837136) (lf 990879888884105236) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1677910037) (lf 94567060373548) (lf 1677910037) (lf 1677910037)) (node (lf 104465551376534) (lf 9371972905825460846638) (lf 104465551376534) (lf 104465551376534)) (node (lf 14564384969) (lf 1022439172344627238) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131196) (lf 882787997316579350) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319057) (lf 126452897726548) (lf 1319057) (lf 1319057)) (node (lf 17248526497) (lf 8412724206189379584058) (lf 17248526497) (lf 17248526497)) (node (lf 123709890896033) (lf 1022439174492110918) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162395) (lf 7969876233336327274528) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598033) (lf 3424599) (lf 999920075367235632) (lf 598033)) (node (lf 33538393350157) (lf 138550948364346) (lf 33538393350157) (lf 33538393350157)) (node (lf 12248998395249496195084) (lf 1022431474018287628) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224444023323630321834) (lf 6493974567954688507918) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 95666437472263) (lf 140751447851088) (lf 5435957261)) (node (lf 11879702673) (lf 963864884029325356) (lf 11879702673) (lf 11879702673)) (node (lf 6107586627) (lf 1022425977399590938) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 936830091722686484) (lf 2056437) (lf 2056437))) (node (node (lf 972865490711134356) (lf 95663149137927) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 103916399648923) (lf 8412634130898297126964) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 140754334122032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1148555359906676926) (lf 1153009475872096282) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 29140078370853) (lf 1035951068523839584) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 8855446073854818779212) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 138003609256030) (lf 1859747) (lf 1859747)) (node (lf 3227943) (lf 1153043561135718432) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155659) (lf 3211577) (lf 7674728330355460833316) (lf 155659)) (node (lf 10846892702916925472774) (lf 1144052852273938439) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821732469624815622) (lf 1144046255204073556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 1153002877862707212) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1138699) (lf 3514795) (lf 118754235842616) (lf 1138699)) (node (lf 8707709976289488486564) (lf 131955757547606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 124809334865934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484269) (lf 1153018271159943182) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 15033475168) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 9298194935630231552044) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470535) (lf 1022435873407041568) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007221) (lf 1153006177068728342) (lf 2007221) (lf 2007221))) (node (node (lf 14832328853) (lf 1144013270325116980) (lf 14832328853) (lf 14832328853)) (node (lf 16980091067) (lf 9298185932829023305780) (lf 16980091067) (lf 16980091067)) (node (lf 1576329145255452758) (lf 1130522266342981692) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3178761) (lf 7674584212968361459744) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3490115) (lf 1153024869840420902) (lf 1597587)) (node (lf 7046766629) (lf 11677630510) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 9371981937213971415130) (lf 5973286981) (lf 5973286981)) (node (lf 13282160193960348811304) (lf 7231916387398939181068) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7453250302387237781643) (lf 3457387) (lf 120958896373820) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 138553766936676) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040845455) (lf 1130517865612050452) (lf 16040845455) (lf 16040845455)) (node (lf 2089199) (lf 140747018665998) (lf 2089199) (lf 2089199))) (node (node (lf 12147925139) (lf 16912539772) (lf 12147925139) (lf 12147925139)) (node (lf 1098981675319574676) (lf 8043699246124900122670) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 972895731106496662) (lf 1022425978070679588) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2072827) (lf 1153018271696814102) (lf 2072827) (lf 2072827))) (node (node (lf 990895282853200020) (lf 1035940073407561804) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 2089151) (lf 1080966172667183162) (lf 2089151) (lf 2089151)) (node (lf 1585320401054597152) (lf 1022425980218163268) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178773) (lf 1153018272367902752) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171591) (lf 3490125) (lf 1153025970023153712) (lf 1171591)) (node (lf 12550774955) (lf 126455917625396) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 1022399588180606988) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 999920072951316492) (lf 2056429) (lf 2056429))) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 999906876395864132) (lf 9961448974183116652550)) (node (lf 62125695688749) (lf 8486313016404165951532) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027432137) (lf 124809334931478) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011731607728) (lf 6493992585651732906004) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 2214797333) (lf 1026915279751708679) (lf 2214797333) (lf 2214797333)) (node (lf 1405154423310975000) (lf 9298239972726016966702) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1008925627905540248) (lf 1022420481317765168) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089087) (lf 8191291199919214952470) (lf 2089087) (lf 2089087))) (node (node (lf 2617548835) (lf 139646433132549) (lf 2617548835) (lf 2617548835)) (node (lf 140750240579744) (lf 9298185936127558189114) (lf 140750240579744) (lf 140750240579744)) (node (lf 141302345375905) (lf 1130522267685158992) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211553) (lf 7674737335355692335136) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1106053) (lf 3227993) (lf 855787287454646328) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 123158993305676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082885) (lf 138003474382860) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194637) (lf 990879888481452046) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956877) (lf 11678031918) (lf 1153043564893814872) (lf 9731956877)) (node (lf 16174686381) (lf 1135001672419541036) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 1130525562596212762) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 7010609506107596963860) (lf 2056419) (lf 2056419))) (node (node (lf 1270046982567772170) (lf 1144009971319816199) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227824150619963546) (lf 981883680853753908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 124807857881144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050865) (lf 120956614279194) (lf 17249050865) (lf 17249050865))) (node (node (lf 88253503491431971867082756) (lf 1144037459110920199) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 9371981929517390020684) (lf 55530505183301) (lf 55530505183301)) (node (lf 64328208785445) (lf 17181728988) (lf 64328208785445) (lf 64328208785445)) (node (lf 3440941) (lf 6936768495413189017636) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326265) (lf 1153040262869221412) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 11543412780) (lf 15503532199) (lf 15503532199)) (node (lf 15503794375) (lf 8412724221582542372950) (lf 15503794375) (lf 15503794375)) (node (lf 131407143297191) (lf 6493947545257412608012) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5033271307) (lf 3457381) (lf 17181671480) (lf 5033271307)) (node (lf 8707709976289488437388) (lf 125358956118106) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966989003) (lf 140752723230734) (lf 14966989003) (lf 14966989003)) (node (lf 7584211047) (lf 1153024868229808142) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286629) (lf 9372080991117006307372) (lf 33538930286629) (lf 33538930286629)) (node (lf 103366625961301253300994070) (lf 1022439171941974048) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8523800663) (lf 8191075027137100775446) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805747853) (lf 102263641767994) (lf 10805747853) (lf 10805747853)) (node (lf 16980091053) (lf 9371981916323250487348) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 1130525564877914172) (lf 14967070935) (lf 14967070935)) (node (lf 3293449) (lf 1153011675298037792) (lf 3293449) (lf 3293449)))) (node (node (node (lf 106501) (lf 3260741) (lf 972868785957175334) (lf 106501)) (node (lf 11342766245) (lf 125356003328046) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 9298194964217533874272) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 1153018271025725452) (lf 893003) (lf 893003))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 990906279982137406) (lf 9887797105876965343236)) (node (lf 131403519221903) (lf 139653412798566) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065159822) (lf 140752723279892) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856913489) (lf 1153003977911222292) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1252013892092182534) (lf 17046757502) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819259559) (lf 1080959575597416494) (lf 12819259559) (lf 12819259559)) (node (lf 53332287348821) (lf 124805576458276) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 999881586957025302) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 1135019264605519879) (lf 1318945) (lf 1318945)) (node (lf 12819341489) (lf 8265105217603160948794) (lf 12819341489) (lf 12819341489)) (node (lf 123710025179345) (lf 138003474841668) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293461) (lf 999887084515164192) (lf 3293461) (lf 3293461)))) (node (node (node (lf 57349) (lf 3260753) (lf 882802290967740464) (lf 57349)) (node (lf 11745452171) (lf 112162668904506) (lf 11745452171) (lf 11745452171)) (node (lf 1794251) (lf 1022407284762116108) (lf 1794251) (lf 1794251)) (node (lf 2056431) (lf 5903624714399380570126) (lf 2056431) (lf 2056431))) (node (node (lf 783705509597364358) (lf 3539325) (lf 140752253927494) (lf 783705509597364358)) (node (lf 11215841098488869093392) (lf 7896044227642150830124) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16175079633) (lf 124804636934166) (lf 16175079633) (lf 16175079633)) (node (lf 958515) (lf 7674584206371291693076) (lf 958515) (lf 958515))) (node (node (lf 5972959257) (lf 1135001672419213317) (lf 5972959257) (lf 5972959257)) (node (lf 34638710399027) (lf 7896044232040197341236) (lf 34638710399027) (lf 34638710399027)) (node (lf 52232909840411) (lf 1022435874480783408) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529118) (lf 120956346236950) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013838499) (lf 1008923973201428566) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 9372080998813587701818) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1130525566220091472) (lf 1859683) (lf 1859683)) (node (lf 3359011) (lf 990906277968871456) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1646727) (lf 3359067) (lf 140750239547448) (lf 1646727)) (node (lf 97318390292621) (lf 139651667968076) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 140754333827084) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 6936714440123032567822) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715085) (lf 12483338298) (lf 140752387375198) (lf 10805715085)) (node (lf 1466419) (lf 8412679162496524402732) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1022408385615937568) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 1153025968144105492) (lf 1859763) (lf 1859763))) (node (node (lf 12550627475) (lf 98964972666932) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 1144013269855010868) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853197) (lf 16846127160) (lf 14832853197) (lf 14832853197)) (node (lf 17249050849) (lf 1153025968546758682) (lf 17249050849) (lf 17249050849))) (node (node (lf 125906229436579) (lf 1144039658134208517) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 1026938369496236116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 140754334498910) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440943) (lf 846766893926121508) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 990888686185218086) (lf 1597573)) (node (lf 8486285992611741450374) (lf 125355869110316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 9298194958719975735382) (lf 15503909063) (lf 15503909063)) (node (lf 127008761233574) (lf 7674566187574735667212) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 9597722763) (lf 3424615) (lf 882808888037507132) (lf 9597722763)) (node (lf 34637904994319) (lf 139652607492186) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040845521) (lf 1022413882368851988) (lf 16040845521) (lf 16040845521)) (node (lf 7449927727) (lf 1153029266276384782) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 8486313017503677579310) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881991) (lf 140752723378208) (lf 122610110881991) (lf 122610110881991)) (node (lf 2097396) (lf 7674584207470803320854) (lf 2097396) (lf 2097396))) (node (node (lf 14832377997) (lf 1135009369000722437) (lf 14832377997) (lf 14832377997)) (node (lf 1564735) (lf 918836584202731578) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 140752723607612) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244301) (lf 792721499105919008) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3211591) (lf 882802288551723056) (lf 1155205)) (node (lf 1400875) (lf 139649654702126) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 9372026978707803340900) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 990895281510252556) (lf 909387) (lf 909387))) (node (node (lf 11610988683) (lf 3473779) (lf 7674737355146901635140) (lf 11610988683)) (node (lf 131404458745999) (lf 783720898799976492) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843418185) (lf 1022413882503069718) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 6493974571253223391252) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14429659287) (lf 837764092583575557) (lf 14429659287) (lf 14429659287)) (node (lf 12752142502) (lf 8412697177994545545262) (lf 12752142502) (lf 12752142502)) (node (lf 103971162662587912732344344) (lf 1022424878693253158) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1711436586065690684) (lf 8191201127926667378710) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 158336117121040) (lf 119852807913479) (lf 158336117121040) (lf 158336117121040)) (node (lf 17248542897) (lf 8265123232001670463546) (lf 17248542897) (lf 17248542897)) (node (lf 123709890961617) (lf 140752723673156) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227927) (lf 1153024869437767712) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598023) (lf 3473749) (lf 990906279042613296) (lf 598023)) (node (lf 1417261) (lf 123157785346106) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 846753702403866636) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 8191029986742780477454) (lf 1859755) (lf 1859755))) (node (node (lf 3288473615) (lf 3441023) (lf 999920077514719312) (lf 3288473615)) (node (lf 97318524526761) (lf 9371783753541599313964) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 1022413882771505178) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 6936768486617095995412) (lf 811091) (lf 811091))) (node (node (lf 14563877015) (lf 810743599364210734) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 9371783757939645825076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 124806381764656) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 115457101795695841518534718) (lf 6493974574551758274586) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8338730055520019054755) (lf 1008926172224684122) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 8265123241897275113548) (lf 13624713411) (lf 13624713411)) (node (lf 811043) (lf 124809335472216) (lf 811043) (lf 811043)) (node (lf 3260709) (lf 1153040262600785952) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646725) (lf 3490139) (lf 140750642249784) (lf 1646725)) (node (lf 130304007577765) (lf 15301640276) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960662733) (lf 1022407284896333838) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175177957) (lf 1153012773601722382) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027071633) (lf 1089620) (lf 14027071633) (lf 14027071633)) (node (lf 1482931) (lf 9298140892434703007788) (lf 1482931) (lf 1482931)) (node (lf 12544308434414017740820) (lf 137999447162912) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566565) (lf 990906277163565076) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698373275) (lf 1008905279020367879) (lf 14698373275) (lf 14698373275)) (node (lf 1423205656064114732) (lf 8265123228703135580212) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 16980386013) (lf 17181925432) (lf 16980386013) (lf 16980386013)) (node (lf 17248952545) (lf 1153040262198132762) (lf 17248952545) (lf 17248952545))) (node (node (lf 125906229502117) (lf 1144040757645852677) (lf 125906229502117) (lf 125906229502117)) (node (lf 918844288368394372) (lf 1080983764853276756) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1099004218327990436) (lf 6493893502061884063756) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244337) (lf 120957285367844) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155655) (lf 3473717) (lf 990895283120865316) (lf 155655)) (node (lf 8412526040113757855876) (lf 1144046255204073479) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 1144039658134208596) (lf 1630279) (lf 1630279)) (node (lf 65427989127239) (lf 5903624713299868942348) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1646745) (lf 3408225) (lf 999913472794427448) (lf 1646745)) (node (lf 130303739076749) (lf 123159664394326) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 1022425976594284558) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676941) (lf 990888684574605326) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570207763) (lf 14630821978) (lf 5570207763) (lf 5570207763)) (node (lf 1466531) (lf 9371954890327439704108) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 1022425977802244128) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852433461) (lf 140752253517844) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684894363) (lf 1080962875541815348) (lf 12684894363) (lf 12684894363)) (node (lf 16980091067) (lf 8855446060660679245876) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701915) (lf 1022431477239513148) (lf 69825498701915) (lf 69825498701915)) (node (lf 3416479) (lf 6493992592248802672672) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3350935) (lf 91266444886054) (lf 1335435)) (node (lf 7046766631) (lf 98967723868206) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 9298167939321234718810) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 7674584201973245181964) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476787339) (lf 3342697) (lf 990910677894496316) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 139653010145376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040845511) (lf 1022424877485293588) (lf 16040845511) (lf 16040845511)) (node (lf 16175194287) (lf 999920073085534222) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182836929063844724740) (lf 16912449541) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 8855274920576303972398) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 846766896543399972) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040507) (lf 990888685111476246) (lf 1040507) (lf 1040507))) (node (node (lf 14832607373) (lf 1008918475643289676) (lf 14832607373) (lf 14832607373)) (node (lf 12819325103) (lf 981886979388637242) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738332016672) (lf 138003474792510) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244303) (lf 7969786161343779700768) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3375437) (lf 990895283926171696) (lf 188423)) (node (lf 3959775243) (lf 119858847760436) (lf 3959775243) (lf 3959775243)) (node (lf 6107521091) (lf 15234719848) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 1153035863212032012) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758734477) (lf 3219847) (lf 990910678431367236) (lf 13758734477)) (node (lf 8781505959783715618958) (lf 7527082324569524437036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396644407632368042000) (lf 1022425977131155478) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1153054011731837104) (lf 8191075026037589147668) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214797335) (lf 981879285692973100) (lf 2214797335) (lf 2214797335)) (node (lf 1405154423310975000) (lf 8855473078959908634670) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14564384921) (lf 124805710676006) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345000124) (lf 990900779739562006) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1843361) (lf 131950321729620) (lf 1843361) (lf 1843361)) (node (lf 17248428193) (lf 8855446063959214129210) (lf 17248428193) (lf 17248428193)) (node (lf 141302345441489) (lf 124807858159686) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244315) (lf 990899680899006496) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598041) (lf 3490135) (lf 140752253747248) (lf 598041)) (node (lf 33538124849165) (lf 139650460008506) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688531386380) (lf 1130517865075179532) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 7231844330904412749838) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 131950321729543) (lf 999920078051590232) (lf 3288604689)) (node (lf 16174686383) (lf 981879282807242796) (lf 16174686383) (lf 16174686383)) (node (lf 6107586579) (lf 1022431474957811738) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 120956211626004) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 1026916381478387758) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 8486421107193269551156) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 103360737280056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249067249) (lf 1153011674895384602) (lf 17249067249) (lf 17249067249))) (node (node (lf 55528357437477) (lf 1080987064931844192) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530505150531) (lf 9298167931624653324364) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876069) (lf 15235514472) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 140748226625568) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3227961) (lf 1153029267752779812) (lf 286731)) (node (lf 10847144904496058220550) (lf 95669054717996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12027736550504451858438) (lf 1144052852273938516) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108203214782563847118798886) (lf 7674521151578461880332) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1006739467) (lf 3375461) (lf 140751984590904) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 138552827412566) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 138003474399246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 120955808972814) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 15033171975) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 9371981911925203976236) (lf 1482805) (lf 1482805)) (node (lf 65427317907527) (lf 1130522264463933472) (lf 65427317907527) (lf 65427317907527)) (node (lf 16980549861) (lf 6493974572352735019030) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684845197) (lf 918836587491065914) (lf 12684845197) (lf 12684845197)) (node (lf 12685058221) (lf 9371972909123995729972) (lf 12685058221) (lf 12685058221)) (node (lf 15101321435) (lf 120958896332860) (lf 15101321435) (lf 15101321435)) (node (lf 3211529) (lf 990882088712699936) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3178821) (lf 990896382766727206) (lf 1597603)) (node (lf 3825606697) (lf 117659421818926) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 9372081016405773746266) (lf 7047028805) (lf 7047028805)) (node (lf 13282160193960214593576) (lf 7305703363693911605260) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1155085) (lf 3285391) (lf 140752253845564) (lf 1155085)) (node (lf 105015240155303) (lf 139653278580836) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065159878) (lf 138003474448404) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114718383) (lf 5903633724897170210836) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147957909) (lf 17046683653) (lf 12147957909) (lf 12147957909)) (node (lf 1098977826827436180) (lf 9298077843139431333934) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 999917878962077846) (lf 1022431475628900388) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2089211) (lf 891795194289520662) (lf 2089211) (lf 2089211))) (node (node (lf 990895282853200012) (lf 1080976069681348684) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 17114325167) (lf 1135009369000935482) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212121) (lf 1022431477776384068) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195157) (lf 846764694902865952) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3178833) (lf 7305793455477668479024) (lf 1237127)) (node (lf 11611234443) (lf 131953475846196) (lf 11611234443) (lf 11611234443)) (node (lf 14698520779) (lf 1022401787203895308) (lf 14698520779) (lf 14698520779)) (node (lf 1941707) (lf 120955675148300) (lf 1941707) (lf 1941707))) (node (node (lf 1215997189231337478) (lf 3441021) (lf 140750642544708) (lf 1215997189231337478)) (node (lf 62125695688745) (lf 9297969755648862617644) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101206733) (lf 138003474464790) (lf 15101206733) (lf 15101206733)) (node (lf 1153054011597390000) (lf 6936714443421567451156) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 3825410069) (lf 1035922479140667399) (lf 3825410069) (lf 3825410069)) (node (lf 171527639466008) (lf 9372026949020989390894) (lf 171527639466008) (lf 171527639466008)) (node (lf 1794139) (lf 1022424879364341808) (lf 1794139) (lf 1794139)) (node (lf 69826975227967) (lf 1153035863883120662) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 87650737709102135901454371) (lf 139646903238740) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1153025970829394080) (lf 9371972912422530613306) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 9445746397716005191888) (lf 124809335406672) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244321) (lf 891800694129475616) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187975) (lf 3277145) (lf 936852081955274808) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 126457528238156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301387) (lf 1022439170599796748) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194605) (lf 720654012684435470) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715087) (lf 11678048302) (lf 122060555485278) (lf 10805715087)) (node (lf 16174686377) (lf 1144008871808499756) (lf 16174686377) (lf 16174686377)) (node (lf 14698569923) (lf 124804905369626) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 7674692292762348781588) (lf 2056403) (lf 2056403))) (node (node (lf 1270064574753816586) (lf 837768490630152197) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224218816401005428890) (lf 1008905279020630068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709890977997) (lf 124808529051704) (lf 123709890977997) (lf 123709890977997)) (node (lf 17249050849) (lf 140747823579162) (lf 17249050849) (lf 17249050849))) (node (node (lf 88255274414891845003001860) (lf 1035953267547095140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 9298239989218691383372) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280644) (lf 17181925596) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 990888686051000356) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 120957285761060) (lf 1138821)) (node (lf 11745419427) (lf 117659287601196) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 9298167937122211463254) (lf 127008023060679) (lf 127008023060679)) (node (lf 130857387704518) (lf 1153006176397639692) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1812062219) (lf 3506533) (lf 122052770775096) (lf 1812062219)) (node (lf 1433647) (lf 126458467762266) (lf 1433647) (lf 1433647)) (node (lf 14027415695) (lf 1022405086275698708) (lf 14027415695) (lf 14027415695)) (node (lf 8523751535) (lf 990896381156114446) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013723795) (lf 15435874309) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 7527082325669036064814) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151126) (lf 1130525562998865952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 720658410730946582) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684894357) (lf 1026922978548154426) (lf 12684894357) (lf 12684894357)) (node (lf 2072765) (lf 9298239976024551850036) (lf 2072765) (lf 2072765)) (node (lf 17114587351) (lf 103361073143868) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 7305658338692754096160) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3293509) (lf 140752253665318) (lf 172037)) (node (lf 11879653543) (lf 126455514972206) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 9372081019704308629600) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 846753699786588172) (lf 892971) (lf 892971))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 990910678028714046) (lf 81000834017446539126980612)) (node (lf 105015105904807) (lf 138554572243056) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071978771065127054) (lf 1022405086409916438) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129454063665) (lf 990876590349172756) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777027746147745798) (lf 783720902088310828) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819259543) (lf 1135002771931168814) (lf 12819259543) (lf 12819259543)) (node (lf 53332287348809) (lf 1022413883576811558) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436586065756268) (lf 82470351863830) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 158331889188880) (lf 1144026463994478597) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819341473) (lf 8855401027962940342330) (lf 12819341473) (lf 12819341473)) (node (lf 141302345490649) (lf 1022439174357893188) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326229) (lf 87967910002720) (lf 3326229) (lf 3326229)))) (node (node (node (lf 139271) (lf 3342673) (lf 1153029268558086192) (lf 139271)) (node (lf 12550758563) (lf 12482936890) (lf 12550758563) (lf 12550758563)) (node (lf 1663115) (lf 1022408384273760268) (lf 1663115) (lf 1663115)) (node (lf 1958091) (lf 1153002877996924942) (lf 1958091) (lf 1958091))) (node (node (lf 1187857) (lf 3359103) (lf 140750776762438) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 8264979109117012951084) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178579145) (lf 140752723296278) (lf 132505178579145) (lf 132505178579145)) (node (lf 974947) (lf 1153011674492731412) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 1144008871808172037) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399003) (lf 8264979113515059462196) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844703002698) (lf 124809335144496) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902529086) (lf 140752253534230) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476983971) (lf 1035945570965700694) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 981896874993287244) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 124808529248336) (lf 827491) (lf 827491)) (node (lf 3457315) (lf 936836690403262496) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1187973) (lf 3391835) (lf 972885277557686328) (lf 1187973)) (node (lf 95119232770189) (lf 14362001492) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 1022398488803180558) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501005) (lf 1153011674090078222) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456909) (lf 12483354682) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 9371909854331165917228) (lf 3959857203) (lf 3959857203)) (node (lf 64327403610133) (lf 1022413883174158368) (lf 64327403610133) (lf 64327403610133)) (node (lf 1728691) (lf 7674728321559367811092) (lf 1728691) (lf 1728691))) (node (node (lf 14698111123) (lf 98965106884660) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 8043744285419708792884) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 124809468690488) (lf 16980353243) (lf 16980353243)) (node (lf 17248952545) (lf 1153030366593335322) (lf 17248952545) (lf 17248952545))) (node (node (lf 99517413531813) (lf 1144039658604183652) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 1035945568885194836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820260036) (lf 17181728872) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3457327) (lf 855774093315080228) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 792724800862027814) (lf 1138823)) (node (lf 1384489) (lf 126455380754476) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 9298239994716249522262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071983720075411622) (lf 990879888347234316) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403029131) (lf 3457383) (lf 1153029269363392572) (lf 10403029131)) (node (lf 34637770711055) (lf 125359358771296) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966988943) (lf 124804502323220) (lf 14966988943) (lf 14966988943)) (node (lf 8523735087) (lf 990900779202691086) (lf 8523735087) (lf 8523735087))) (node (node (lf 7748434236364146507923) (lf 16107044869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 9297969756748374245422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 140754333990944) (lf 122610110881943) (lf 122610110881943)) (node (lf 17181868248) (lf 8191093041535610290198) (lf 17181868248) (lf 17181868248))) (node (node (lf 14832607393) (lf 1144016568389681159) (lf 14832607393) (lf 14832607393)) (node (lf 69823216705583) (lf 8265060181606887161914) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018337) (lf 140754334220348) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260685) (lf 6936768493214165762080) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1220741) (lf 3227975) (lf 120958090674224) (lf 1220741)) (node (lf 3154485291) (lf 102266661453876) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 9372081021903331885156) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 1153024868095590412) (lf 909355) (lf 909355))) (node (node (lf 13758472331) (lf 3539315) (lf 891820485338775620) (lf 13758472331)) (node (lf 7010555477762724118670) (lf 8043564137036567134252) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192781) (lf 124804636540950) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347153) (lf 720657307998093332) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14429642899) (lf 837764097616855084) (lf 14429642899) (lf 14429642899)) (node (lf 12752142486) (lf 8855446057362144362542) (lf 12752142486) (lf 12752142486)) (node (lf 12691760790363645214744) (lf 1022425978204897318) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14020088513050675347516) (lf 1153024868766679062) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297089471455625232) (lf 119855827861588) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17248542881) (lf 8855419042361449857082) (lf 17248542881) (lf 17248542881)) (node (lf 141302345474265) (lf 1022431477910601798) (lf 141302345474265) (lf 141302345474265)) (node (lf 3277079) (lf 990896382364074016) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335877) (lf 3490133) (lf 1153035865627951152) (lf 335877)) (node (lf 26941055131661) (lf 125356808634426) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1022420478901846028) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056395) (lf 1153003977508569102) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 3473791) (lf 120960238551120) (lf 5435957263)) (node (lf 11879702701) (lf 8855355984270085161004) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 846761398985261082) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 990888684977258516) (lf 811059) (lf 811059))) (node (node (lf 10805780629) (lf 837765197128482862) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550600218) (lf 918833285667848244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610379350171) (lf 140749300326448) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304358756543) (lf 7674566195271317061658) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1351717) (lf 1035947769988956250) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 9298140910026889052236) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 138003475005528) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 999920074293493792) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253521) (lf 3539291) (lf 936857579513495608) (lf 1253521)) (node (lf 103915728511117) (lf 16107044948) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301325) (lf 1022408384407977998) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980517101) (lf 6936768483318561112078) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027202705) (lf 1106004) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 9371927868729675431980) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486509076) (lf 846764697520144416) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566549) (lf 1153035863748902932) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073868939) (lf 1008905281637974068) (lf 120409073868939) (lf 120409073868939)) (node (lf 1423205656064065580) (lf 8855419039062914973748) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 16980353229) (lf 882808887701962812) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 999920073890840602) (lf 3162371) (lf 3162371))) (node (node (lf 6641602578041397330052) (lf 1144040758115811430) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 1026943867054456916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 6936615359831718608908) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260721) (lf 90166933258276) (lf 3260721) (lf 3260721)))))))
set_option maxRecDepth 524288 in
private def p29313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba428d871ea43b01b403d801b00fa01e490e518f8dfa19c4392918ea4431bf433887398e4a1ce290fc5e123f1487618283a523fa0cfc8bf821d0d421b1439186170a4213542a6521b900e1fbe45a87eea43300fc0209217a0123bcc18c90728e771c9439d51098486442290ac6a509aa1b2a8adc6a10d8d1d5e39c915b0ead484e2c587548f171e2c40b520585da4812908c3ab07a1483e01f804105fe0e24198520d863e225644a88b5100d482e01e804105c20924147520987220ca2903c89311861fb28ffc70d23fd48161c98294a40719643655133a2661b8a900c5910ba547fe01f804105fa0cba8f2d1e500d547f61d2833ca01f0fc480751fb824a454a351c6a30ec547e63508618a3ef1a9c17386c6a3eb177c38585f6a3e722d444a48578b0e46023d1c045118a1e8c065460d8d3618323c8c8c10f2201aa3e9c8570372209c3e951bba37601aa8dec06b237a07b28f8c8931186233a157c2af043947be43487b9918a1ee245cc8cd11721b8a3c9c79300d547b60dc91d3a3a61ef28f5c86b0f5f231c3d751e986ee2b5a568cad106ee2b728f3c06b016647968e7878ea3c71f3c0e051e1820604da60bcc37184e162c60b479b836e05ce0b9879aa3bf013c0288340a3bb013c0288344a3b71c1445dc8c311761b8a436c8c110d947663e591d7918a1e8a8eac1b910da474e46087cea3a31c4c34d84b50966160c203875d113a18328e7c8c70f3547360b180fb0115472e1bc83771275472607e808aa38f06d41e951c58dca1c728e1c39d07a147063cd88c70f7530462c38c10a37f0f9427c51bd8fb21e3a3c9c793025222bc3d951bb8f22230442947db91821f6a8dcc0f3011546de17882ef01150d7e120837906bd46d688186ff0c6a1cda8d9d19f0ad6199427884ef049e46c6125803090432084414887e90cb230c43251af81fe022a8d6c8291041227e45a889e91af107430b475791ae205c39387570db60d728d5c8870b5146a689588c8a34f138c2c28556a34b2334443436d870a05f41b651a3870a0db28d0c7130d361d528cfc65b0de615aa8cec4550cc945ce43b9172a3371ac433251798cfe1dcc3a250fd8e660c141d28370a1f71ccc87d836f21fa0c2c18691788f8b23143e251998fa2453e8a7806aa1f71ccc331825704b243ea8cbc7cf101f23044075161860a4582438c8711027220c409451789c6145a8cac6810d89464e34b8874915b1a5c3aa4647915a191a8c8c68308aa461a8bbc7330dee0c2c18691770ad91e1e3c388caa2d31ca4222867722d11e2e3c5918f91921ce21b6c73304a60e9c1b648758e5221dc43a9172a3171a3c8c5518d849a0e2c8c5c0c7052121d643a87550f161b444648736a313236443a51738e52156c2ac863d22e51d6e393875a9117107487b48778e4a235c46d878b0f0e232443b91888f131e24445515180d645441a851898ab6156431a86d30e6d460633c91810ea91fce8ad87f2a30f1a94332445788ae114c01851858e4e1cdc8b191838e4e1c4c34d87568c271764309461f8bc21aa420e861ea303458c39e517f8bc2179410e48ab91561d52454c78b1152191a8bec64711922364454487d8f1221f28bdc8cd10ed45e622d917788b200c2226c451089a00c2894c755225221da8bac6210c1d227644e88dca2e71b643aa51718bc61794018484b916a212a2bcc5790d161d228b7c6bb22db232c46688b0a2d71a3c89f516991b61e1c43b88d70f16232439b86d30aad459e34b91658e4e1d5a8b1d15b11ad2276461889ca2af1d748ab82a2a2c3196432a83a506d1457e06382928eab1c9c3aa515d90ea456e46c88c88fef22d43fb51598e4e090c1cf82a90eba455e3fb88b511bd45560868130a2a70d3c03591519022453e45787928667010411a81d104050ca619486eb066545363d78173918e1f320b8c173001a05c28a5c0e1036d044608981110df1017e031805f012202ca8a4c2ff06d1451e17e833e8a33146437c5145a28a3e741198faaa28b08bc1188fb6a28707441004fc980a20924125821c9f8308dc11a828c86cf0d9c7e784231f910d9e214842f1f810ade15b83672283075c12d513f8e660934332513d8896199289dc22f068d44e67f386b71fb11f6646387d88003003c00081ed0cea07ba75bc19d030a065475b513780220014000806b08121e3441dc8c510750ebe39786af075e1d8a89ac72d0d0a1c3c3a2473f8dfe1c9c38a84df226a1cfc464878b102e22dc1ae86430dc544d631986370dc60d74899c8bb1186206a898c07f0a9944be26f85350a2544b635884b8a257236440b5117a22e1692894c78711b543e687c856ca20f175c3828675220d13fe2eb867307e213fc18c85f4a24f0e6c3469122a24b14d42d251238e5a1dc43a251218bbe17da88fc7bd11821e9a88ac39722294476398844f0ad5446e396868b089e1d2c374856aa23310fc38d5117a1fe221288ac7090e5a1dc43a351138e6213a42ca84550ac9444639884e90b2a11542b6510f8e0219e41bd8738a21b1c9c3ac875b0da218c439c510b91b620664668818a2130bdc1ae510783d617d2882c72710ea21dc3c587871192236c39b86310ea922ae32388db119a22aa881c72909c2155a880c3db086e1c2c20050ff91b2235a87ec56b0dee0dba87dc56b21f313bc2788030a1ef1784355821b0c3d) (ReplayFast.packedGroup 6 0x156a884c6732211457e8af88c4a4bb07f4195525b91b645ec4625259a2ba1ce292bc6790e71432e1f890ca916f45ec3c388b6a4ab0fc429a84df0e0613e2929c7810f494946386832ca49f04dc3dc8784a49b15f43a34579872e15e2925c2e505c6022a924c2f706c5491e2f7924589f2490e42f8896a48319dc39b51e188aa478291fd15d0e6d489e2bf868b0e9147f63c485a48e871a2c2bf87428ec311142ab45938d5a164c3b051e18ae215928e8c597119946d61179152a36708e410351a78e121c728c0c2eb05d2022a8afc4f910b621e28acc78f10020b6a8abc677230944261f885eea1f3090c1b144b18cae12c246cc3db083d23363568760918f054c8a948c5888a440a461c72723a1230639891b2917f1c9c8ab48bd8e4a460227fc70509fd02a602680a8851f177c14748578e4a215a45bc725236922d639890f88bef177c2fb48b38d3e4562307c5d90c1d22be3959108914f011c8f0460d8bb21832452c683244d0abe02882ae91470c148fe435f8e560d7a449c729234d2246347915e8c23176430845ef8bae17ba093c037024d07be01c81ee83db00e40f643f580760fd21f9c03b07e50fde01d83f6816f00d405b40b9806a02e2059c035016502d601a80b4817700d405d4137808e04da09cc047027104d60238134819b011406640cb808a032a067c045019d083e024820e841b0124106412b806e04aa0f8c03903e108460248210825300dc094440b8096102a206c04b0819102602584088823012c208440f8096103a3acc7270eb1223646688908fab23643ea479791b21e5a3cac8d90f29218646c8860802b22bc00a4835915e20d23eec8af0fb91e7e457879e90ab22bc45147ff915e1ffa3d4c8af0f5121064578854907f22bc420478391821e0a419c8c110651f9646087e48f7b23043de47b191821ec2414c8c1107d202641488088fe320a43f843d9911a0f62433c88d10cd217e446885e909b22344264647916a191a0e7c8b5039d220e45a88b2900b230c402485b9186216a41cc8c31125209e41388389103209c4534873904e21ca422c827108920c644188a4904b220c4124801910620023f3c8830fcd1f7e44187de8f03231c3c0482d918e20c23bfc8c50efd20ae46288808fc323143f046e3917e1b8a3ebc8bd0dc51f5645b86e287b320b41ec479790560f620e7c7d7039d1e563ea81ce80d71e5c035478f8f2a01aa3c6c78f00d51e163c6806a802b1e1400a47838f0600523c0c781002948f61f886730e0611a4057829303be17d28bac6950bb245d21aec72b06b90d8e395836286c31cac1b047378e4a1cda39ec7250e791d76393875c8ab71ca42ad45578e52155a2acc7290ab11576394855c8be3175c2f845f38bae17ca2fac5d70be91a8e39786a2a40b1a04902518d8d1e46328bcc72d22f1455601f91548af31cb42bc51498e6645228a1c23522850ade05582b6843b014410e441f80a6107a3b1c72f0ec51d8639787608ecb1cbc3b24201808208022b4c7310ad1159e398856686e31ccc1b8456d8e6215b22b2c7310ac915ae398856aa23715cc88d47478e5a1d1a0eec5e503b90f8e2f183e28283013c0a040d5809a0352064c03d019104c601f81308bf3177c2fc45fd8bbe17f230ec5e10c39186e2f0861a8c33178430c46178bc2185a0ffc04103fd081e0208206840701041014205808208121ffc04307fd0ff602183fc8807010c201440180861002202c04308090da6399836886d71ccc1b5436f8e660dba887c725221d17ee2ef85fa8bff177c2ff474b8e5a1d2a3a4c72d0e911d1639687448e871cb43a140238082008a91dc67d23e9482e341920aa33f1cc48cf517f80a245fa91cc769075d440602191008eff1dfc00a40a981aa029c054866487c3107c2f183e10df148de37c811f245d48d632e825904ae1be4919c4eb09da00c2918cfbd214a168c854522f8cba196c0569170a45b06cc0d6809f0191183e34d860ea4531b9c38d51f98bc2086c8fc521d8e161c6a88cc67503d609a27e3caa50b0e2a6a7dac6a511af178446b428f8bca1974101828e983b1c4c38a8c1c8bef1c2c88c85f696931a7c34d8b489f1f3f1c2f58f8e9f23057438f4ec79f223b1c18c8fb4804701cc0118202a40b1a9426886ca8f171c943c54817a3ee205a4c0d0ff111d205e01f804124124714494921d008647d491488170d4648144ae898112e22634338922b8dfa48961219218a40b471440b86a312524874914804323ea1c049028679244a259c4cb89f7047e48661cf9218a44b4714494921d2452205c90288ed238a1a8c912922d11e9489602081eb2015481601e8041244a48128d2c5ad1197469446552258d464874912922b245b0e7c4984817925248749148816a40b481449b522b807a0104902893ea45300f40208373244e472c4b8837b127d489e1768294902f0e7490e804323ea489c33c881712ba26044b8823f0dfa0eb44c692198d3e1d5e39287569fe7053c8a94817873a1c9402191f51fe6259c4cb9109102e2364464910e9fe70e743928ff312be0bdc120835d102e23648c74ff383d6005c03b806d01aa006c020807b1fe6402410e83b522b53fce0208e7724320ed47f4829b1fe5489e01e8041244e481449d5227873a489690e803d008248143808725008647d449b893f12964424338878aa447)) (q (ReplayFast.packedGroup 6 0x43c04f9170a55f05ec0bb8030977b1c449574bb58b16161c5da4bb3976616245de4e7d808e39f472f4871869e21c429f53eb8c92194416253e986664f7c9f2c689224139f638e870d009239f4748871d00963a8c9f08e5722021c2c74e833327ca3ab29f3c3db08014f9673b83190bd6260a9f1c1bf0f9a1ebc09353e182b245529efc1d103fd4f7611b861c86d30c1419f430b8666186212bc30b04ae0da29edc68707f217fa9ecc68f05254f5e1e686c307914f560779262a2ef1bdc8bb53d38cc6095c12c88b48bdf0fc42f753d1889e1592882c71509c644129e7d2790ea91b3e8db86cd8d9e192436653cd8e1245e29e5c15b02814f263b48762a78f234444186b8a2ef15b422d9176a4271c5490953c584320d028f1c79123c54f0e1c392e8a7831de438e53bf871e0caa9dec21d06791fee07182d50166473c3fd53bba2ca18fc1ae53b9860a0da29dbc39d06b94ed632387d6a767150c38f53b1a3e621ea2f7c5ef08c64ebe4268896a75b0bf437c53ab8d2e19b425f86b8916309041ae488d911a22c29d4c303025a0cb29d3c68722414e9614a829103e6093c01853a38c4217ba9d0c701273f0ddc39c539d89d246ea957c689255d45263999148a7371bfc39b539989b603cc25c53978232045c37c539588121eae42287aa8d571aac160539382ba14840a044938c92195c24644878926193c2454475890e11d433247d381d21f4c26353918616095c1b7538f824e4e361a3938b90261ed29bdc42307ae04a49bd83f2a713214c2635387908a1fa289ec40107fa1a1c89e53858f7204d29c1c03501ca1e127a4c6510cc6123a25bc8450f8512c625884b69003012c0238f4885af1e3c40082d6a1db168c876538181fe136a9bfc47f09b54a662ba9298a6fb192432b848ea6f7209c3db50f58d6e43d29bcc59f211d4dde31083f4a2df19ac8b7537588521e429b9c2fd06794dc6355821b0c314dbe23884810cc94db62858136a6d7112c24753698a3a15329b3c051009e0d0a998c0ed2661046e08d86f8a6cb040c094536382064d3a0eac1d504054d862de854c80cf019c032806903da1f7c3da87a126bf049c00680b2a6bb1a1c9adc70b0bf14d66280854c86730ce437c53578fb61e74059535588ee0ff29a9c10502514d461ed83fca69f229c9a6c7bb26971ebc0945349801a02d29a3c1cd041d4cfe047933ea68b473c3d2530f824e4c3c09b5343861200c29a0c08f01994cfe065933f0f491f1e084816f026e1ef43e3533fa39e02d299ec6f506811b7e36b86df2677459499cd10b06b94cde11c8202a2df45bc39b533588ae4c32956c58725594cce0a3932502121e9c3de8136a6630274064532f889615ec942532d8b12162c6115133a26622ba36dc6db06b94cae6ca859d1b114ca60848134a64f037406d8fa4a64b025c065532381d2037c7325051886210ac82853218f7a04d2769c037007600e476952a5a54a033a98fc7132306227430648d9886e236298ec1cd03d9305613d82009823306c6088c14a6371bf48c24af58ce219e457a48b989be22e298cc6790e794bae39992eaa62f458c39e41e185f20784191531589be13ea989c2190c354c46093930f8f5e1eea986c6a90cc94c2e34f875c864320141905309845a453a983c305074a0daa982c6ff24ad4c0e33992c4a603111423452ffa29e21bc29f52fda46a0da297dc30507624b0a97cc7150eb14bde33b873ca5eb04540a052f38db218f42ab52c384a64b0c92f52f191c2234c977c75b0eb218c4976c6d10e6d4bae18286f8872b1a341ca8744917f1a7c45f52e9860a0e941b448d78d52235a973c1eb0e0a17c2972c3a5070a0f32971c7590c7e1b6c1b152e186ee22ba96fc69f0eb54b7617e9250a5b7228c1d2830522c20da492f83c904ae08dc30b821ca52b0e0c94a52d98dfe1cea96bc7090e3d4b56183821ca5a70bf419552d184920a42967c24905894b360da83c88177038405d52cb875a4a8a964c1eb063d2b7e33b8ade961319c433c8b08a58f13842ac52c587e217d28a4c2ff246a4522961c19306e14b0622b8664a57f1ff44078350a57b1c04920525d8e22497295dc54325614a36354928ca5731c4489046418c82155a95bc09d00614ad633c8736968f1a7c5a352b385be0f3a958c70d0e3d4abe0fe85f895bf19e456f52ad90ee1d62955c7010e754aa6063868f04920b7c14852a78faa23228ccd199036d4a963c887a6a5471ab43b152a18cc60a4294fc6ad0ec94a7603f84daa4c30e2c930529b8dfe49048ae88c4a533113c9425297872e1d2a94ac24d06d146ee22785750ad513268dd84c8a52719c437e8736a52315fc3a5528b849a4a2a947c1f3051949fe270927ea51b1074257528b87024522944c3df07f94a1e1d3925ea50b1a3c063848ea20b44142ab86350c7a1cdc8b18754a5071c1c45d527f8dfe22dc882855711b649fa940d0ff0aae49fe31e87548a270fc438184df09f221644308513080e185a93ec87d0ab149ee1cb8748a4f3458c39c527786f607ac93ac385201149ce0ea81fea1f705f41c290faa3fb47f4469527187e213e4231926f90962172936c8d30e6d173e2be85cea4d7071c2e952698dfe49021fdc68707f64482933c8b911b549961f8915ea4c7029406a47438e121d0a930c24d06dd46ae45b91aaa4bf094c1b4455ba4b2) (ReplayFast.packedGroup 6 0xdd4458487182ae21c2a77c70b274d4cd62f09334a5fb1ccc97e48c38bb2230a1f5c14d07d5214607288508a7f054429f54218c965082001c04b0005512e0a6944aa71f053c9c752358e6648d21f0c05307c107f61cc81fca3db10d4a7745198e6614625dac10923d90c268bf830897672ed45d946df8c721b7a2bcc7750af1457e270915ea4cb1c0c93254f3829653ca8e4c04f239151960a79464a8e310bca38536d82964db2a17c221285d4b5e3b892d68f2f176c3cb41cf8bba073a3cac5dd0f290f662ed83d8a90f0564a4354778b6a51daa3ec43f28f94c76110931c851f192c147543d8c9650f2a6dc0d92681305611c8c14a64f037c993532381d64c8a56fc66b15bd2c263358b08a5530e4c95452bb8ef64aea307c7130c1d229e0a288a68c1b1c4c30642af846e0abaa14c0ed285139f60228e7ca7cf10dc9f351eb887e500a8a1c04122850c0e18194daa36305448f548c1818e177c22788c1092219940bb817b07f246c2a80c209067953fe8d688d50e754f6e895835c83fb1c440fe889127b6093c1258031060604b419854fd889e15d42b4482190420d82a7dc6310c6e4ceaa7cc77929ef1c2c38e54f587fe00a406441ff847207faa79c50b021204da95cc1ff25720802297c5430a5d53c635884b2a9df08cca76c1570f2153ae0789262a9d3196433184b8a9cf05cc8a554e5a39e52daa71c6490cb20a32a70c7ff0fa152ee07c94baa9bf11eca4d54dd81fa136aa6dc30100611e8e3d181b8a9b30f6c9aa54d78d4a112c3408664a9ab19dc2228462a393056c8e454d382f205d48b854d1a2da1af29dfc2fd277d488e29792230a514d2e992810926950b1e8eb87b90196003409a42bf858e196415f42a78d320a9aa67c5d90d2a22a2a66c7790e45532e18283a52529122e245848f0d0e4f9aa64c8d123e617d2a63c305074a0cfaa62c30524bd4e8e33493a2a9871bac19f54c18cd64e829a6c10326994d960a29364a903149c0a0485190a25202a5fd14f10de1502a5ed1cf10a552ee23d80c8a97311ec1fe434d869a50cc09a411da8f6107a08dc11d023552de04794b69c57036471554b781b202d213bc2770cc952d61eb9496a967073410654b1807610ac8a7540fa81e02d2a57c43b011551fe0a3947ea95b117442954ab908a01aaa54c83b081d529e38c9396a94b10ec0b1851d0b721532a51c09101ca4794a42429586320d42145c28b0ca20a521f5c08f00ca473c3d780b507d604a2a50c4b70819527e3df883f08114d2e88f813486130c2437c453f8a7e4d2c435549d87ae10229c2d385036d1d9e3b38126a9370f6c21b83fca93310fc2a6548581ca118405a4853812202d22cbc597253d214642988511052473ca429497884a10228f6c14723da04daa4ac149046604d4a49c34f2867204c3e0534d828a4d34a19533f81b24cfaa48c08f01b2032aa47c67d0d8d52369cb8140a91706dc8cb834e8ecf1ebc3e681b6866f0cdc37c46a38ece1a8aa44c5110811521e08681408f471e8c3e54931926a24c40455485802202d29bac04b26e9146638682ff0a31520e00c80210115520621284c6a277053c18b913b271604aaa3fc047233151f624183fca8f71aa430c40a3829a4d4a050c0a101461992a3cc51f28dd51de220815d0a3e15329efc23527bd51d63e781b6a8e7020404480c900520ff23c9c0370f2551c61eb860b081551be0ae92f481eb00f407a808aa8db125c2508664a8d711042e384daa8d312c422584af26fa50a635894288947128c2558664a8cf0ab415a866488e303e423880a3019151960828319024d518e017841b043951860ae851f0281517e4098346a8bb1f9c107545b805e080aa2cc147021247b409a51eb825247ac29e45238a4604640a0545784560d1a898c083226151560e383ad0b32514e22a856aa8a3009c06a544f844207340f75363828a4d8a001c83f229e000c204544d8d021242a25c1b9229a04a29aac43d26a951267e082af067d511e0a9834aa88b02948b8544387e236ea999c0db266550f632e943ca883013c028933c9937326c6928d69063a327aa1fc0db191150f61499337052150ee35b8d08a8730e6c34691238dce448aa1bc317029e049aa1ac1452867040c09a54318fb220341a3541fa83e36ec2158dd6a85f0c7498e542d8f6604a2a15c0ed2853027406a5427808200f414954218cba1bd42ef85e50dce0a4414693ed284150960709423812202ca99bc5df0bca4cdaa10c32d0405326ea108ca3062a326aa10c317063234a2a0fc433085e36ba8dec1cd2379507607080e918c94d7e3c8878d0f3a1ebc9af4c7f8092011463f42d78d6e0b5a69bcd371aba088c6a34d378462089c69b53ff88764ffaa0dd3fd0f995066323881d06c1505e14d8c92a82b373c35b8d56a82704dc8f7853ca823038404880b3281f05cc0dc5385a70a1f2aa06d12b1005502e2f58d04a813051c09b4cc78096011c66354078de614b424c852aa48f19cc1f89246a80b16142718558a807177c2f18400851f01dc04080f901fe0a3aa00c8310f1d4ffe2f085e30a3a107a16bc29b05ad4ff68e780b2a7db00fc9f653fb8c424fe669a8cb3063235ea9fbc43d08014fd621e80f908f6136a9f9c5df0bc2301c606862118114dfe07c937ea7e30ccc16053ef8e0a17ac18f4c9799f633cc18c8c96a7db))) (q (q (ReplayFast.packedGroup 6 0x46f611091bcaca71174a4d56518372593e8e99434ac9b418c77084f520ad592e88483f12aa1592600a87c902d9580e887837b03d6580c467519589a21a948ca519b84a6466ab23d51723e24a4ab22c42f29a945368a6812aac87111432355ad8dea56b2962c703258955b6217956ca20b161c88255b7875656da981c7032605570e38995c2ab2f1a04acb51098e064422a9dc66b2a7554561839514a5cf19d4973520d8cea4b9c0f5920cac831a0436352b387264aca319c633274158fe1ba8b148ba3133c2e8526fa4de11a2b1ec6852a4d571635787310aea5712b1dc40507c520ae3ba882aac731a5435c482b8afa49ea2c6c82b0b190b8634182e10d8d4c3e081930e97fb2ff42c38c02ac6f0f6c1ff56358d36191ab19c4bf0cda1af2b18c6970d7158be21e83fcac5b112c24854e1a9c206da960c6a5258158ae0b3962988aa15b28cec7312339504e0a594128f4b1e043d29324ac4f1cc422a919d0ad605dc8b856258e561a7c1218646ac4722c45bf56218e5609043378646ac3f039c8cc525ba4b61d72561c24115854b3e35892ceac3b161c3b046c58d4a1a0426886c507861b22b0dc64f0cae1b1ab0cc27104fa1992b0bc1c707a558560879522a42b0bb490a56138d42186a90ac683242958463508417882e185ab07c8d7146d583646b8a60891f02fc228848e858b198416243f98d0e11341fc8030aaab05f4aaa559187de478a1fcc3f909111c46468916f23e60b2cac895168bf319f438885f8ac1753ec93c56098d061b1ab03c78b06b95816098808504055716ae288c0ac07201418f559d8aea5672b00c66b0e6d4a463459290abff01fc17955fd88320f8aafdc2631ca10c8619088ceabf320eca4b464187220cb20dec8cf119222ec8c48640837706ec03081bcabef1a5c90955f585da4812af9d1430681481e9039118abe30bdc19155ef83d64b9c44a8322abdb4f9c24445738d1615caa06c2f7048207ac1b0940d06454cee1cf869f04864ceaaf5c8bb10f2155aaf4c7270bb21a6c9da55e7a256223aaf2c1b507a10d7e1bc835f2609578e0e183d0abc30c14aefc385250d57768e98138abb708cc8cc55d9a226062488855d78aea444aaeac6590521574e2ba93d0aba319f489055cf842e0cf2ae6c6f7268611642b655cb919e216c27d55c982f6116c2b655c78d060a42ae2c6592315570e34d8612a4330de41208679243157062c58a868dbf0e7c36f55bf82fa56f61c29306ab770bdc1218360aa2315d4a8855b986f24c12a7fc37729fd4a9e17b92a7274156de12482df0d554b1e8ae92c6ab6b04149c755b3835a06cc04f8180ab6303ecad7c23705e556b637385df22860caa351c3ad0d454d0e183934286bf46a41af45f9aa4e17e2ad5c565032615b2ad4c17d2221569e020803f066115de2bb9112ab4b059c888512982ce54d23a5d129118915ce2b9874aab4745ec32053bb8d4a134436446438e4e190a371c58b24fd1b7e34f91648c87190c37188bb235a23749dd46438c861b7aa7fd4ff115d56860c9818f091d567e854909f09ea3bca05bc08f01b202daa84c6a72a11567606381aea2370e340be911aab371a04268936aab33059c963559789a25656225848cab2710f4202531182060514988559183be0a2aac7c2fd025e0cb2ac6c43f080922264418888aa4f010c02085fe8bf3549c2fc558b836a06a2ac4c0ef015149962709264ab0f01bc0185585919e216c27c558391a20fc44258462ab031cecabfc80911a955f629984f8aaf7196c37c55798a6655c2aaac5712aa955de3548616aaeb1bfc392954389be550a2b4c4550ad155ce3bf8798aae31c34390556f8d0e1232ab6c5eb07e955ae21991e2aad31ba4390556788661e42ab2c6b10969131e21984c696172c2c3108b0eaaa70fc4aa955638dd61c82ab0c05100a6186aaafc67708cf1114233555d83a20872a07c09101c2503a988d3110269556e0828126a7c704140a693e2aab300dc01d84fcaaaf1a1c2fd484f8b1a20ac42755438bb2550a0eec30703b9555622a858f0ad1490e92185f4aaa713f49808121015e06a2969c70d25a555469d79300aa9f13a437c554d85ea059c1b0519d8d624672aa5c21b0679552635884aeaa8f20943e05545911a1ae2410c8212a69550e38b88baaa8310fc1fe553f82a252faa9ec64f0cc60a4a357c041007a0a2a1d9c6af07661d92a9dc66d0cd22fa2a9cc02d03014f4e07b80c8a2ef4f4c8bb836e88e711cc2428664aa5f1c0c1f8952f2a6b1384a9a55378bd61aea91ed1f3109648f2a9ac4450ab954ce44686baaa631f54447552fa76217d2a96c43f080154ae34c86baaa5306cc07b922caa4f07d401854c5876253121eec3dd07f954962fc85fd086e0f6c34383fcaa47058409855218c423102a8fc6b1058154760ae81408d57086c355551b89c21572a8cc66f04d905fe18291a302fe13bc19e821700614a3e125928e83bb094410b81dcaa2f19c437e85f0aa27544c95785670ad213c422d8030aa2b08640ee551389de11642b25511889e031c3478490aa1f543c37b8564aa1f15a42b286e909de0cac0f992aea8331caca0c550d847e44629edc8c90c7e4f6aa85c24d2771542612486830cc94cbe267932e8ab711142ad550786f608fc166910f223254163f888d4a4f349e48b25503a74246a497048b185ee) (ReplayFast.packedGroup 6 0x17843738ab907fe27f438e87711617548461f49fd8bbe1794585830f1af627f4a1c82051a6a0c541cb8d9893fb35ec585830f07fe1bd42ef8c1b067a0ccc69a89fd062a0e4c6cc4c1b87fe0e945ea8c1b077237da60dc3ff141635ec585830f28821bd42ef85e50bc6366418b831506ea32cc69a8b15066650f41a080bd2dd52c2e585839716160ffc1c88b9a96170ffc37a85e10bca1b9c5858b9b065a0cac60d81f718560b7c10e96d9067930ae1ff865d25d22f545058d9928821bd432585e10bca3574148942119de0d5c6d583ab043a2d441a09417021a02748b84c1b8dce1bd419583ff1572177c2f28b152b5a080419e8239075635745a5c2cd16a12c2e325912293fb30fc0f58b1487ff2d2c32089fd1af632cc1ff93f914a50ffe32e85df0bca178c99b8203040a357404483931b32462c89d831707fe2daca218b8e93fb2ae45a5864118365104329865b0cba1bd42ef864b0bc217942f186e72dae1c7458589fd266e080c1028333011202041c98291067a0d048c580bd075651ac01880d5027e107c2594b0b8bbe1784b7a49fd95721b9c38e8b4b0bbe326c1e183c50726325c5858aaf0bc21884313862903d627f45008d251a46054c07391529837177c2f08041131a27dc9fd89fe97db0c649c746418dea1b9c3204b4b9696177c60386ff007e0484a208ab90cd617942f186e70e4214cc9cd88cf10b613ec26f84e1183630ac9579110972b196c32596ae96972fb455c865d0dea177c32585e10bca1b9c9f0833f267a0eac15783330e3a0ee41468c2d0c422c2c5ca9507169530b66bd8d351b320c545294bed8dce1bd41c8832b03be4ea4a2096f70e3a00fc8b881210e6a2ae43bd8fc1185a5b5c2f096571bce36cc31093f307e22fb28cfc5e50bc6467ab2bc6f30dea1b9c0c6858128c255ea616c6fd1572196c32585e1017e12442ba929311a2233c8f9885b2a2e5b5c31093f30a66595c61656f7a3d65b5ab7acb8f0c422e527e0c65d0dea192c2f085e5067e4cf41d583b92b5a3f0410e4dbf9b7e36b42308c62ade70bdc1bb831eade30bdc3ea56ef993a13d46a756ed833a1222b75c10d0061467e957919e9617177c2f08b0aadd3161461556e7871a2982b72c6b71ac15b8e37a82b305620cf213cc5df0bca09e4b70c23904015056a0a8de6a8773464a1d8cf6adbf0a4410056dd83d62c4ab6dcd310bd636cab6cc3bd0e395b5e3738720a88b0454a225417a82e351ab6ac3170632401ab69c6510cb21b1ab68c70d2b4e4522b67c0e12d9b05340db51b9888246e244ed1a1113a570ab65d33f05495b267f190e10b4243c2afdcfe321d6168c8705019807a010480c95fb20cd5b1e344935aad8b4d0c37c51df87521bdc8ef53d189d24f42b60c053009e13a4298529780ea01c42a646858d0a1c3c94b55a988761104257557faafe0c8a0beca632b5205f21d4c04f00a614c20bec3a914c605f4b6096c3951a162455156c1aaaa298a504d48725b905f62c18a09140a05f22b7c56f2d7f133c2435253a4a6032a1d4ca630752160c94f47a3811e1e8aa57c053295d45de225847b07b612ca0bec17d070a45dab5ec8dd100a237c3f791f30cea090417b83750e0a07ac97396bb84d20c7cb4a83230bea10bc1188ff290eb19e443a56b986f209041cf96b78d3e1d5aab2c44b2ac95ad621c841ead670bdc3809606ad631b5439c557b8e6255ec2b6464389be1c54321475d8e261d72941c4e1250554fe072953ead5f02fc248517d8bae19c48be92208f171e2c1b0446ba5ea06b2232c46b0c6a1192b56d26923e24c0a99cd1f325cd1d5e3ab96ad0daa4ce2b56d1650da21d5ab55c66b0e715aa6182870d07020caab05c45d0b01553e04f8030a63719c498d54fb8e62553a09ec3ab0582492c09e8342868b04fc1a253dba9f6582c9ed8738ad4f1c34020803f065d1f6e11482d50ffa1f6c3c8800903d946f602491bcad4b12641f147118e224a4ab51c39d228d17462bd85d0ad43074c12d569f8912069c246569d919e49a2b4dc66309115a66532839f14755a5e53c858b14ed57b6af694f0ad2b09bc071826884db5a542d580e701c209b2b4ac0eb01ca09b2a2fd45f0f814a068c49280917f0e7c45f5693883212bab48c1530382465e8cb8346917f090c45f568fa6e22ceab07d60f145d5a3634f8754ad1719c49cd53158a6a4c5236dc39f0eb518fe3ad87590c7e1b6ab44d293119e216c468884b09c20fc494d94d50b3a13e2b42c4df2d095a1e27083f109f95a1629a84f8aaa30fc4aa89302ad071f74408568185be0a2a371c7150dc559fe34b875aa58f4b1c9cd567da21247c439c567b8c4258e2b3cc1052cef05343b3555389c2554ab3ac16722b959ce335939a9197232c39d515daa6a457493456718dd6552ab37c3912c2d478626a86cc8ed7012c02495c28b271dac2c9458f8b1e4782b36ca3b059a288a5d1cbcd24ca2e8ab35c2ed0d995006a00862cab8f23149d89302a5e310ec20f52ad85da571a91fc6770db21b4491f8760a4db45a4978875910fa1b64b0e487790ee45cc956875b10fa1b44318926cacd30454b33c0a5030117460e385d0accb162438a88ac8217042c17c844708925922b31c233118d5986128919cacbf161c93f474b8b0e1d2ab2ec5872cb71d6c45b88daacb31bdc19f565789c213eab2ac599095d)) (q (ReplayFast.packedGroup 6 0x2fd6118822f1af52fce2ef85e10dce2fdc5fa8bf30c421c6c3bb8bf8990b013c642534581ce038462c4d3f8096012469f533d81d250fa142d6f7050948ae29987209b7b147c25747638ca60eec1e387629b7705149874db38cea0de49154db18f3e02ca6d6c6530cb612ca6c0c42729d935ae1bc87389a0b37dcb728dd899c7378c6e08511199933160ad92f4865b013c08a832c994f023ca488c61a68a02ca4bec65b0ca612d216bc43b18590a166d982d7050a329c0cc8d0512fa05546d885bf1b7925f61428ca7033234140d18c61031a338c0d28dbb1b010b5e1428ca705ae4cf4aa78db1198a149c6d6804b084e36cc0c681a50332068c6718d811a0a31840aa803501c225f4a12879d0f225c2c6b5560781c22ed2aa7d33d05ae147c662533d850a329ca438cc5998a36cc1428ca7031a0664671933d1a094ade02692b6a70b051c0849384a85f1ee4b1f533d828e0a1465381a5034636046308dbb81c225f43cd94249b6f11042a64d3d8d864e02642c10d22e11ffe086946085af36cc1428ca705ae068c63042d79b6e0a1465382d702c2066468280e11b7635ac1198153036e1f2c3e787b9101e1ffc1a8830f02610b5e16b8db7050a329c6d8859f1a790b5e1428ca705ae36c40c681a50332068c6718d811a0a31840aa8c849b5f0134b3e4d4f8bc2178cb5a42d785ae0a1465386f3088205842a683a91a7a0a1465381a318c20584220854d0a020634671803f0dea1b9c0708bb5198a04349f0922f034a46e46c08d6b0656054c11c941104ca353a16bc2d71b5e36dc1428ca70b4234f216bc285194e0b5c69ec1991a090b5e16b81531ad534ae8e7942285af0b5c6718285194e06940d18d8118c23216a08897d84ba099c1328d2b16ba353a3ffc285194e04040868cc52e02502216bc285031a329a142c2851ad60484117822b1a9e5be469542858ffe36bc6b5814f05ae33140818c8518c20a14093897d01d60abc6a742859ad6177c2f2830f06320c5c6958d81050a0812642c2d7198a040c3ff8daf1ad6053c2ef80e512fa049c18783191a560ccc99e497d8206011c6d78d6b029e00dc2f085e30f5a1ecc3dc914f084210946d6841f0a0204da16bc7ff1b5e35ac0a78037009e581c4be87b3285e5b8c64280450f1a1f6416b8d2b063251940938ce30202004c0f6832d18c2099cb768d80865b17942f1803d2a9d0b5e3ff8daf285e581c6b5814f2dc632144be87b302421bd437382d7061e0cb409381052dda338a16bc1212df2353c0228d6b029e00dc2ef85e50666081469e8dbb04ba0b5ab71c7ff1b5e50bc4be87b32c0e013c6b5814f006e177c2f296e31a9e5bec6958041288a338c0828127061e0c5c19982051b0234f46dd825d050a5bfc63091cf2e195bee4be87b32dc6353c3ff8daf285e581c0278d6b029e00dc18c9465024e338c0038013288a1e3401e87d918c2098c0f656e39ad60484b7c8d2b28ca338cb7194eaa85f03ac0748d4f2dfa34124bec7ff1b5e1f744be80eb01be50bc6a78c851a7a45fe11b82b122fd25f63ff8daf2c0e35ac0a780370dce453c0258dad12fa10ec390497d806e1ffc6d796071ad6053c8a78045190a012c6d68c2d095236c46db859d009234f40038d6b029e177cb7d83331a560c64b84897d0382071c68256fb861e4e3ab03c42108621094b7d8db08fff1ffc67181051ad6581c187970eac0f1ffc67181051ad6581cb87d70b271d5c3604880e30165581e3ff8ce31ad65c2c0a78121006e1bcc37a86ed0bbe17943738319062e34ac6c080412df2008c1028333050a353c6dd825d1a7a3184071804928461e743c893752c0e36b424d92368fff1ffc68281891b651ffe6b5814f02421ffc07380e101b6353c6308c852df200f40c7804d093e511464d8db7198a5c0498747ff9ad6053c3ff81b6ae1708cc6dd47ff9ad61f3c3e887ff2e1234acb86830f2e155c366b581212df2353c117814f006e177c2f28205066636ec12e8d3d26ea0b546d6829b09363212b85cd6b02425c2469596f91a9e08bc3e7880f029e0d1ab84c7cf101e0a560a7822b05295c1e04780b2ae0b0acc931427f8cb6192c13f81a709124cc2b76c1931b6550be6d785df0bca03ac06f80e501d2353c6428c611a0a066c60a96ed1b0234ac12e942eae07140445357018a0217842f185070a2236c49788dacadff0124113878cadfb0f1c6de56078842581c21496fb985a36b2b7cc6f50dce09e41969336addb196c32596ed26615bbe0a980e729c3538416a56eb81b6039c64056dd8ef61c72b6cccbd021a3272b57c6e70e3959f601f85e50bc602940878030819b0334b2bd1d72c7f1f2c0db4ad195a22f54b1f8b9a99eb341c67a860b1a31532633886fd29924a4ab03c42f086a36c2af3cdad0bd634b2ac3cc6118d213d4625552193fa3462a05c7032815534eb778d54a88730f4b6e8b9886df197437a836ea8434b9caf388b096bb177c2f296e095a32b441bd837916b9505e62f8d8108c2361aa05c6712cf94fee6288cf704c633ca9f9c5e50bc601dcac346c78ef2194c32586c6a2470904b034fc1845608bc6914d39907e20421ffc3ff0dce4f02690cd390c1635b264bc213047530b62f085e30a42107a615cd210bd634f260dd10f27422b721b7d4d306dd0abe37a85e10bca0cfc157933c93fb502c67943ff8bbe) (ReplayFast.packedGroup 6 0x124791880119a6334415c84a280131acc0228e5d00923c8c4008cd319a203c411b82b105e600242518fc900923c8c0228e5d01e20ac46688cd31002002430a80a880131acc0248f23008a3974158823701e20bcc79a82831c22011472e825d000a015c02d9357100200246698cd104ba0a04251827304e20f82140c25d050209f41f0cf3d1e3e0c540f642dd846e0eec1a1427f8ce617ba0accd5701ba3232030c06102b200040ca81a31a21057e199834082b301840008159030a0644688415980c2000437986f5023e05640af8c7b01ba0abc67b415f8de61bd408f8061033a057c06e82af1aad057e0ce8c8d02b300f42f285e3256d01860008061050a0f9432e864b02b2038c0af827f280e353c1578d5119ee32f46aa850b1aae06640cf8c9d29a60a44081937b01622b9213fc15901c603940008d091aa60f1c6ec415f82b203940af8dd901ca000468480e3078e354a0afc2af02b2038c06c8c81093609fc0b1844102be1bcc24f85310a9909fe0ac80e301b2000463d8cf7093e126c000917f19ea3464683804d196e0a141f286f30bbe178468a85310a2230644eb89fd04725be40b091b882bf0564000815f04fe17242de8d1084ff03940008d090b9637620afc6f302be1644295415f82b200040af827f07c2143416e8cb70b8a3332286cd0d0b8a37721f0c28507ca196c32584910b8a170c68e42dd8b36038c06c800100c2019414285df0bc20b7463d8cf71a0e45fc1eb850b19ea10345ed8c1910760fc4434853c85bb17342e28dec84ff057c0ac80e50002194c32d8d091b9e16cc257415f8b36056406c80e500ca0a141f2865b0c96353c2468cc91912372c6eb84a91ba6141c0af8ce71b5e32ac27a8bf282bf141c14285df0212504c54483f114d505660008c5102b20664635415982b2318c0af8c6f04fe353c16e427f850a0f940ac8c6302be31bc9ff9587189609fc62642dd8952319406f8c4884ff14040818061269d057e625815918c631340008c5100c2019437a85df0bca057c2808c6b033e317c928943d261e081418e8c5484f31ee409b415f9896040c14283e50dea1bb42f086e707c210ecac38c690a0e14fa0accc4d02b2312c081815f0a220a1404dc3d70135057e0ac8c4d02be31940758c591896040c0008c5100c60f04b7c8c5b19364e3a0afcc6f02be127c624415f82b231340af8c6b0002314406e8c59189601840cf8c5f261e0c3c18e933718a9057e06f8c6518de000462885bb0a02142c63481631b6d0566626800118a2057c0ac85010a22142c6378c690b7209e462480df1b6e319213cc5010002314432d86f31b5e09fc632819901d615ac62c87630b3105660ac8c4901ba0abc62c4159850a0f5c6268daf189e042404d400180ca0a1407080db19ba0004a0e8c4922fe31cc62b849b18c60f5c3058159189a09e4627810904fe103425b940884ff126c6318511093e31ba13cc2850936318c1eb8daf093e312c637851102e35284453415981c2000466e941d18e6036c624917f18ae126c631860b02e20134a22815882e30a142ef85e1008209fc4f741598002038466e80db189245fc62b941d18e6126c631860b009a0a1437985df0bc209e401f8159290e127c29491b9047205c213fc5eb18a909e6070800119ba036c624917f18ae5074639849b18c6182c14285df0bc2562c13c817198aa17ac554413b908a51c2000c0e90002337414285e50bbe3054697813b0bd6375a09dc00101d2337499e917f1a820a141f2827f1b0e17942ef8c151a5e01840318d6f062a50c4a274099839a018ca2e400180020264329865b097204eca3b96d682770abc66e409b80c201949a2409999ba036c00086f31a9e10e424c8c8d013214ac2de937f0d86325204cc0db19ba00041428c930bca177c60a8c7d0bd610e424c8c8d192230b4645859f19160a1404c84f5034631da04cc5df17fe170c914400180020644026832d007a02748b8810119c63332000d439009a00f404e9171020233748bf85e50bbe305402b806100ca018c06b82850076194c2ea849f0936351409d8dc719aa351c6778d35188e0f5c642949f039a32cc3b28dab07fe1d443a982dd024e1eb43d9883b0f8a1dfc3ee840901360264000944f0a1a162c32385ed02e20d643eb42dd8bca177c60a93f88277179466e85df182a0274026803d22e250e424f849b1a8a1bd437386f32af645fc03180d7050a0f943298dc5293e1d941ff80d5052e04ec61595e728e2182c42187e7042104ee24d849f009a00f404e91710de6177c54a858b0b0e2a2454f85290276133c8dc82dd2661527e15980d49b8b1bcc37a811f034633326a2ccdd22fe0a142ef85e11a8a34cc6e28df10bd6182c5545439813a013401e91710de61bd4099811f0202068c6715345a93e04da671c13300c20194142849f0936338c6e0813707ae527a66ec0e701d21bcc37a96eb268a354c026809d007a45c466e81331aae06440d1811e99bb013401e809d22e25b6465e832d19ba59f4a1c80a30f5e1f340dd5439997a0cb437a86e70de6127cabd804d007a02748b896d902420a141f294d31aae11fc2de9438acfb32f424f832d0dea1b9c379957b0b36355c23f9439a66250e42c0563f846208cc6a44c79893631e2aa7c425229d53b6214914ea97b03c4b82543fa97a1e325fcc1050f25)))) (q (q (q (ReplayFast.packedGroup 6 0x154acc91a28bdf23c403d807900ee01f43b182730d2e23f437f867906f601549e745cb8bde172c3eb876311fa09cc93f86e30e264a6c4d389a3135a1dec1d587a08fcf1bfc33b9259118917be2e5836d134a0db42f783ab0fae27743bd876311fa09cc93488c921fe46843aa89df0e2a59c49d989d28fbb22b43edd1632c011f5e1b687630e6a09cc2cd87d70fb6161c4f087dd0eca16023edc7d704e61d8c1b688fd007a010c3ed959713c21b8cb2f89d90e26222c55847db8fae09cc3b1859b06da1cd447e85810fba1b8cb2f929b0fb61c4c4d78fb513591f763eb836d13c2482c3bc82e72032251a3b2c7630e6a1de43b247db8ec60db447e89d32536268a3ebc2730ec623f4b3988c921fe59941b6876311fa09cc48389012cbe235c38989188f43150cb38871e8efb0fc42fe44a38b861de425145c393e2015c4d744a38ec61cd4021923b102e1a044d4436d86da0174474876323fe23f437f86790b86232487f827300f201dc03d807d00aa468425147658d02205a3b1c70f12511d4e290854c8e1f1dc48d346ab8e1a1c72346c04100861a1c2ff461584a60ec435545fda21e47c488345ef84e61a5c34d89e123f2277a2f6c6fd2481175622785752899173634b866b279d172e03d807900ee01f402a45c5850225ca2e1d10f0e720de44b845bb808e493a2bec1eb2c8d15de182954a8adf1b64456455b897e4f1a29fc5d723b514f6335873c876719dc2ad439b9f120c747d74273a47209ca164c193222109ce1cd91ff139e09cc4ac8771059227dc4c681eb0766445450282c913ee01dc020804300fa15fc2be89b909b627ac1f884bf20190ece16489f70082010c33f83b30afe403c4dc439b939e47fc4c68a0b08ea27dc29e81eb0cf20dec383803d00861ce446891f325ce4b144dc95970735034601e804301a1097e33c8725088a557c12f94ce8a7b01744ac439ba6e20e6a02ec39300b914be7c78fe087471e8441283a28a1b19e489144ab811e03646309340883f175c45487eb22310f86381924687671db493d439b940a18844ff4365a5ce0dd490340578d0e1c2ca93405580ae022c2c183b32906015449886b108aa23f41b2814112021624486839b11f211d448983f126e2244c480801d0086160c20f8919095e13541f0892089474dc448c44758082010c38585fc86cb15dc494911102ce444c27488fd08aa00f4020858306ca23d4aeb95ab11f20a0493488f111920bdc1bb912b06c20904b4088e886cb53141d883652585107638682fd29f50f8631090bf0a223d121cdc03d008615ba144c3f1220d017616f86ae80ab0a242c183b300ae022c1d5890700aa00f402189311252161c486805d11ea094c8d193b902ce064c47e915d2d7e23e202ec8fd1116246438985d912521ca4270805d073624843358737119e22ec17a82f72d4e23c21cdc77d09aa150c93543278cd64612144c5830766015c045890700aa24c42c3828912190b26387963c8513150c96b4273873609ca140c70d05fa569a139c2490d1a509a068c4cf0af6121a02ec70723fe23c202bc5830766015c498405980a2013433186570591015e029804d009e160c896845500ae24242c3852f1221015e482858b1211015649889070b162402004c3d700d621149ac8408800b01240228f231cba034400280551c22016402b86810d0e450c78f8f5900b63ca41318953129a00242f58f4d08f23d0a02dc0f12b5d015e068880100ae19f4140805b1e9a0124791805901a2015c33e91431e3e01547088461135617ac7ac405b80923c8c02c80d100ae19f48a18f1f00aa384440084390d8258dc7948f591e86098c2f5894c80af011472e880104e6015470888011eb200244d8805700aa384440089b108c24d447a1405980aa384406888010d1e1a0c7ac80590872015c7a680091361016606886890d1e011472e88012c6e3d0c13980d10d063d6434780551c22002423089b080ab03440228e5d1002126c7a680550d1e0a1c34186891e3e3d6400483e113e501560228e5d01a219443248cd319a24cc423a8f52800b001402c8e10800b001412e8055008a39740248f2305623ca4003805b04c63c7c9ef830f064e3cd49c78eb280b301540d38f52800b015406880451cba001470880ed013a0a2425580c8800b011472e80491e460ac47948297000a016c3fd4057887210dc7a684611e8501560248f23008a39741588f29052e001402d8f3d094601543fd8e1080ab107478a80491e46011472e82b11e52128c14b80d100aa015c02c805d09564cc414381951e3e3acc18e87da89570124791821b07660344025868f12b622744a7441d80923c8c0228e5d05623ca420e84a381a2011472e80491e46097413082651e3e38448a18687266110760228e5d00923c8c1588f29052e015c02c805b29c10f862f582819e8610dcb1b427389363d32068c0451cba09cc06880451cba20046698cd10946011472e827301e20124791828101e63d3404088010cb2075c10e8f590d9200244b583a5075a266c503841d11661c544ed42818502011472e880119a633442514281808a397413980f11e523d040798f4d01da38440248f2319a2196433187651eb21b24004896b140e0e7c8a3899b227e254c9ef82631e3d002600486b71e5109ce400827319a6011472e8cd1095602a2139c0451cba) (ReplayFast.packedGroup 6 0x1a1622a804d00a62394259869329e223bc35289250d522474b3288df1106236c3c3801d11f612241f291f30d0a4e8c48a468580a6013422a84b30d4a2494b3288db0f0e23a4342892c91d359cc47f401d897e19b435e86b9059a18844758915003a2ef449692bd11e5239e49a804d00a623942588583222623a447d890911ce24b491f916923421d5448e86932ac123a6029804d089612cc35488e5222623a449a48eda3422472474c9111212247447f87132cbe24b4473c77124f52396324864f096522ce46293b122112266467885b2d092096b3991632cc90cbe386832e902f47542a048018e1a4f823ebc51117691e8607892630896519a1b6c42906d91dbe01a943e8ecb1ea441f80cb002210223b1c5eb09ea2dc23abc03501b21e12357c0e101d2391a356d2a30b310e8609a954707411a761a192d5067d1a362208d3c8cb3038442945f9885610cc85f45c5806e00d47034139844a0d3ca1981388b870a7414d902e89473a1c73d82991d2d123e337823f059a09a21b2cc0703d61c1433a825d13a20d4c17b824106ea123c97383652bde483444788991072053c117912b0fe2233c1b0969504de04149a987930f6610843cf885308ba0fb4202909d072e306c607448f8e1e301c33a825d181e0d4c4e88c1b08a30dd412082f703d61c1433a88d1119e23248f987ef100a44ac88382692d2a5bcc1918361085e08bc0a78bf8883f052c0a4908a87070e7c55a436d80724c220c3c189030e045466293d5014a53148898180864b052c09b42d38dfe4964a8d407d8052114424793f7092101ee3248659052501e6166950c80ef1c04b004017802e0a0403e807b00f201dc4984281875a079e35693c883c30c647c340d18e4a08fc34e801880db1c14964405d8cea107a02bc7090ede493200bc70f002d010e18c904480830c5c7f5403f862a0c5c76b4017802e24a201ec2f7267500ce1cb93cc803b1c24893401780ba01dc03d80170d661a5c335801d03ce010c0f082f300ae258c49b80d112ba443c1bd88d1119e47cc441880500660e0c4b3403380ba239401f8033008207ac97386270c5200f4169806d1d9e3b5c19283c5118e3aea036c05d11ca00cc020812522a60e147fa403d807e00f401980410d7a388c7668feb01ca47ea02bc04301a2007400b806d11e2541c02b891280db007402181e111d1010e00e81e7002e19ac140836d23fe010c036893e8087005c00e81e70d2e0e4c347866b007a0104021828b2a7a0b2c24684bb29a2580222fc37704e50db602e836d23fe25721b6c05d002e257ca6088d11106007414089370d1e19ac34b803d0082010c1b682cb0d7a12ec24683932a790db61c986ae850300740f3801700ba00cc14088e512c6257c1bc82412b72234446791f30fde20148ff895d05ee0db416882d30706259c0f592e70c4e0c7c8fd83228707015c00e436d80ba010402191192aae259a140c01d03ce005c0208043243247fc4b895072aae265a0f3c6fb0dfe1bf434689c083c300f4020824d07064f6200ec8f903c2007447e41e180ba23b40f080170cd600fc01e81e723fe23d41cf82732a060dcc4ba897b038e0db40d4967512f109ce1cf84a283cf005c335827283c3005c335805d03c2079c4b08273931e0e7c251950306e617120f3c05d11da47fc00b866b0d2e12fc0f081e724d2234444186bd059a1bfc165803d008209cc49f8393051509ce00b866b007a01041cf84a300da0dcc14541e7802e19ac02e896313260e7c251950306e60a044ba41e191fa23e400ed269119246240f0401b8e2a079a00bc0170b8500661bd86770bae07ac00c9107221e23443f7801d0c8d006641c88cf221d005e021923b003601744b187570036250c3ab8017003600644e0801b04e60dec4ba4273847e1a7c139801b0e4e48848be88d123e617e422f910712e917e691088d10fde09cc11f869f0e4e45f4222867704de07acadf897880db472c912401d88be09ba00cc01b0031005e00d8757002e034400cc05d12c6250c4e08db31325005e0368019002e00742fc4757807a01041c988a48c5b1c542c493ce84e7006c13985c28bdf1a8430b45c38036271a251c2432d6d11d61bc875684e700f402195971341079e2c4875480371cd402e804100861bfc00d923b0ef2205c34091ff03ce26a4139896112e648641bd81eb24ea263a0f3d1ff0e6a1de440b8683008648ec01f81e71276252cb5683f11df20c6483e41e7808648ec39a8779102e194437f805d03ce259c90c899705f70e1497441e7a4d2233c42d86ff007e010cb5683f10efa079c77c907d271e1c8c083957c83c356fc1c293072252241a00dc4a3119244ac467880511a21fbc8f9805d12d21a7c47386ff0e4e00cc00d807b23fe261c2e589992996254433c823f06f611d42eb81eb25ce441c88c864704de5a5411883ef07d20254451821d0c0218b4450888100d6049419181e105f61dfa23ad1ff130e170c25188c9225601744b485cb1332532c4a8877d08ea27c22e5c39f25c1128e93492930b850db601f803d038e15c40d942738d021a0c4a040d18e1a483a02ed1ff01a2017447440d186da09cc38987150fae03444ea888b13c9034606885ca86db1d8c47885cb0eca11741b688fd04e61c9c03c807700f601f42f789e10946138488788cf119214fc8c482f71332)) (q (ReplayFast.packedGroup 6 0x2c9e1319424964b03849c249fb820a2fb24cdc103286d06fe0df91d312c5052e0a5854123de0c923a7c0e510a51a161bb86848c7318f431c95ea871301440e889ae85ff177c38586f883cb1c4c17f891d071207945594389860a1c244c993c283cb1c4c17f81e52996287c45183a5123a0c141c28389133629349ef870b06f6400c0f58aa885ff1c543898a8a854b00cc2c3927c83cb1c543898305073a47740f2870915160e344cd41e58e9e0e7438a87130dae1c9c45194cb1566287c0f28ab129f21de455491432d5249dc52641e5860a47745598a8b03ca29341c082fe83cb532c50f88a304120c140f295df146d079688788d111061fdc3f7837b0cd608fca8382cd091e191c35d95190d7a0a940f28095086618ac07280cb23ae22824f7d507146d272e2c380330eb21d6c43e92f28e930584a4c467f8322444a129c39f261500ce2c388e10eb2161c470875b0b0e19fc470875d2cfe094c0198ab10e2a272a33fc58711c259fc12980330d3e28e2129c8e111a6161c977403384a619fc01988e10b0e1d2497c968e8e9319fc019858711c230743ac467f8066161c470875d1f6a2aca129c58711c24b7a019c7730cfe00cc2c388e10eba207c3a483730c7e5b9c2c388e1103e00cc3ad87590e2a19fc3a483730c7e59fc1c689ee8067161c470967f13f600cc1298a7e93f7161c470967f11a62c9459387590eb61b44318869f0e6e277c4fd888b183d2c9e2c388e125f12c962c388e10eb6238446985870c622c949768758964b161c470875d156527ee34f8fb52d1d094e4fd82530b36153c9e6858114071de48ca49fb8b0e23843ac88e10e2a161cb3f875d15621d6c34f8a391397222c546425391a60dcc96c825302ce161c470967f0eba207c31f87590eb61c544e589fb14c227be8fc89ee93f7161cb3f91a313f60e1c5a449cb8d3e161cb3f875d15622c9459d8b2684a7161c4e58253070a280a592c5872cfe1d643ad871513f70e344fd4a0391c21d74530967f0eb21d6c38a89ef23f22cea4f7c69f164a3ed459342539396238412985872cfe1d643ad87150c621a7c4f78a03169a2ee44458b28969b2d349e68b26969b4f3459dc88b176d280e34f89fb298a4f3446b8b3893f71a7c97d89df96763ed45a642538b0e23843ae89cb14c21ccc2cd854f13be18c434b8ab1279a16044f78b4913f6094c1b794d693df161c96349df8b0e1d6a3aec69b0eb9272e2c388e1103e4b8c2c388e10eb50c4e2eb831d062654c42fa49b38ed247424cec15722a125be2c1896f075a4a7a4b7c58712de2ad24c8c3410656262611a955c92df161c2c2895591ae2a4249ed11f2921028605080c89113169444486b891b323642594939859a54aa362c7292c8517ce1b9838507220e4c36285f312722ed449e45f3806a00e433c85f313de25ba2f9c701221e233c40289df0be62642362c39307220e141cb8373006a00e401b899d1312255412082f70d8a09bc3f6880513960c8a362c66f0cf6280c36289b2976b1c04ac085f295cb19ac98b966493df0904572873c8be71c044f744658be64ebc01a803b08c9277e01c803713bd2b96a82826e93cb00d401d84450cda49bc4f24a0b861a115a2f9c6690be5281607b82f293971c1c4e541118222548a4ffc70b2db927f637f832693ef216cb4e49f38e1a5b724f8c77b0e4527be01c803706ee57c22f9c039007618842f94465897e11924f5c03900761c142fa49e589c255624f0c323243609ba4efc85b100a5564370832293b719c491091f113b5277637f84e12ab221744258035007619dc98049db807200ec37e85f493b3039c9c24017802e46e21b7c01706dd275e00b919e93ab005ca5749d3802e5b1209ec01702791b3e00b86ce939f005cb1349c7802e4b021fcc01707f1270600b93429373005cae6417f802e05fa4d8c0172a5126be00b9512935b005ca8749a9802e47220fec01703f90c0e00b83029183005c46049a7802e43ea4d2c017255d268e00b93a49343005c99a499b802e4bf24ccc0172465265e00b924a9327005c91a498f802e48b24c6c017246d261e00b922e92f7005c8c04979802e47324bac017236d115e00b8456889b005c2264973802e45c245ac017116900c600b80308117005c045497184ca09846fd496b84ca09847134969884600224b3c017088246ba4b1c14902692586381968891d3012c474495f8e524a0a00cc725003125760258d8085ff0bfcb68495986ee5aca4a9c72522f9254601c91bc929f161c936494d8e02580a1b6c04b06d9252e399919a928f1c04b7949438cf235aa4a0c7032d0d24fe339964a927719ccaa848f586ea23d249bc6732a5d23c60a288f092530414a1b49218846527202dc2b100b515de1d8857692330884a59491589d657f2489c70d2b1d243638693be920f1c349d4432b8e1a0caa198c70d066100160238004857f0eac1718213057d240634395c4837b1ca40de48fd8e2657a247cd403227923d6382940c91e71c04a7f48f18206049a474c0e92a9d239e23086588dab19443a246858f0e206417b93a10c6e0d721c4c0170e1a0e24ac793a9228e45240a0401d809a014c258893511ce1664029804d08aa12cc35486a50d2653c4488890511de249448e87152cca237c46d88830f0e007447d88e9125a1a1437d86d50ae60dcc99d911b11ed) (ReplayFast.packedGroup 6 0x47dc17393ea8753469495a431b829a028c5fc87b3001620d41f942798e621cb42cd8db704f20c6c1d4859f0b42356c6e68cad0346063421d81610b0215346338ce908ba1404290865919961e7408487bd28110ea618d82791b6e1cc4396859b1baa32c407485a31bc2379421d8161031a1b2c0d18ced0b021534638845d0a4237cc6bc8659000a054c6aa879c863709e418d8d790b4235c218dc2790b360c6c1d485a11ab61cbc0d3819309911cbe09087310e5e1bc46c49251062e1d4a264c5a118ce0384398859b1ab61cb467484c92c16214a264c14d0f350ea618d8279029a00dc6db859b1baa03a42d18de11bca10ec1d481a7032631c467684c90f3a15340ae8df3000a3552264c8e70e9e594c6dc43a981d2053401b8d95062e06dc3b387cf000e35546f9431b84f205346db85010752375407485a31bc237942908cd302060c6c6ca83170ecd0c6e081814d034e064c6388ced012204dc3e38dbb0f760c6c8e787af11ce1d3c8af812887531404398872d0b36167c2d08d5b1b9a14846658cc91b761eec18b91cf1b12069c0c98c6719d2160407094ac84f336dc1d48dcf0e621cbc378859b1a16345c6878d13099209e40728c530322068c0d38cdb1932340c9288cfd12520c5c3d687b90ea6140429088a719711d4e5bb8b7a899310ec0a184c90ea632e2264c14919f909e621d8279197214840ae854c84f333ac21d8d0b099209e42198d1a84f3011c2958c99034606342a68c5319b614049c1810904f114ae02380370f0a1ee4b81854c8993011c6758d0b0e621cb40b08cfd193200dc2c08d1b08ba10cc26486b719f20f0c2958d029ab716846e84d5380964662675cd1b046633f2365c037006a32c40d18c7087530ea4398872f0b3631dc1d48da10b3633ac66186cb1bc211746f28189033206740cf8ced196231c4995810501ca024405a879d0f6250dc6bc4ceb9bca1cc432f864d0e5a16040ce848c9987058ca4c46cb8e621cb42cd85810d9532960e2808a8d9737942ce8dde8a570c5c6a943a987520e7432f8655095e101c9468da10c9a0efc1db83bb0d9614ac3988df51aca161c54b8a990d6e4c7a295c72f0de2198432687330e5a37bc6cf8199033a494466143a98cbe195425a84af1b421bc41d4852b0b3a3294675833e99870a445684ca58e5e1ccc533452b875236842958df5078e356c39787330ef22f4c35b8df28a5736a46f28df5078a36541ab818919d90ea632f8655096a12bc2038413251a1bbc1d48da10a5636a4652839f01de1bc46618209113a28dc19f821302b6022a661c6f106793296378873314c2540444e452b81de1bbc1d485010e621ccc396859b0b3a161c7e38a9714b633ac295816313aa363466191831b4e236c0cc86851b7632926c6c7310e66296c3308655073e28c4109813c99d714846d18ddf030e067c67583571b193686398865f0caa1ccc6ea8dd70b0e376452d84af096a376c1df8dd11ba636826ecc6f11bb1375e39787331bae299a6eccdd9067d375e6eb8da11bb30efc6ed4dd78cbe195425a84af073a1bc46e8833f1ba73754398872f18ae14846e68187033e33a41ab932a9b9f376c68f85a11be9372e21594a29b8b192c32d848c9a1f345c2ce8d0e9b6f195432f84ae9aa34f843868d509b6709ec9e94dab809601247cb4227845608bc7f742239b56089c1188223204d089e6d5901b044e410a6d5c225046608bc80f4d87a052088c8224d81862e0c747fb4d6b82ba27526aac2332acd12de285936d096e103a6a9c14528be50d24c9c3051325282e82090870d6e425a152c4e10549252e1d392871296095c5054d518a360cda6a7c199032e1d1a36ac2430da9351e2f78a609a8b10f426d435d86f2090433c96b106b935062a192009a7b1c048ab4d2f8492177c344866488eb090423a4d158cf25ae200bc04d002d34361eb882910664ddc2054cf5887a4e02673c435046652fa671c425291133761198037029e4dd266ac02501a9334601b935e9993040ca044cbda72e4f2a655c1630a99327639292a6992b0214aff4c938a6a59942c4911699231ac4b2a4af38e9a2bc45798af895e332442c3858915e1324657f858515ed322e2d18f7a97772eec2c28bc283cf079c2cc4c7798ae31dc5534c8981de03c41e84c8588961aa42594c81873a579263ec71312bd2e2e88b967e95e7162c5794b798c9e1924026805309712dde5bc85870b122dda5bccb7d0b162de25bdcb8b170616145bd4c7b8e061c1c5c74c77ab822a4a637d0ed21c531a61199690912b01b444a910698cb099c631c5eb14393186041808905e52ec67b58f7b0d6e3e124b8c9711cea098c6ff4b7583d62f6a1b2cb7515de0d945d84c5798ae2a742c28a9098af16242c38a8498ab16842cf90da989f00ec01c80351c4931369ef820705c60b02625c1b50b51312604480850a99311e15d84970cc930b631a86d30aad30ae019887d2c39306e801906d06323bb260cc77b0799304e1cf88f2980f1c249484bf3860208020e4c1c90e4615242e486ce97db08bc8f147718c424b9a36ac69911510e1e1c387710e121b525edc4e1088a0fc498195c7176e225c2ce884d08c52ede1f8924526051b5636a93c28c871c1c17b8642976b021c94e4b4d8cda12fcb1c47db8fb659925a4c2f70a7d2d1e2c4858718252cee34d8697168d))) (q (q (ReplayFast.packedGroup 6 0xaf2297cfdf0a5e0af2608ccef1cf10ae615c914088e72ab45578a5f08be28d215ecc11265a5ba461942bb87ca0a1415e82bb08e53d7e5398a7514aa117c5154005800a37e4a5890530d6e4332642cc851ef1391672286b71c9d36de6db8e5c99d34f7c939833c85871ac4a748ce903b20b0a78ecedf0d6e3c12744c0e701b63a22712c153028e3cca0dfcf1d0d6e3d547129093037e321278ed03f1ed23c9c0a981be9c332abc55d8f1d154d098613082651c31373e9ef8dcf040932167b486b71f01236664288d89b2b05347734b6796ca18845b34d899b2a3fcc6c44ccf999e37a4a4a8d7483f307e4b634f5b9f9a3ec46ca8fd708523d6601b8ff29e9f03f4a354f4d8cd219bc50e4f4994a628445288a3f1a2a289a7a2cbf3040d2366225937d11b2121a67eccfd1df93d0e07992629e830e440884f3d9c363e1c7d08f9f18ca3eaa79ac0e101693cc60148400988f311c0544f29a19e11847294cad845608947f44b7796ee32b2791c44505a53c2e7858f56959b05340a38eb4958310bc21490c0866305340a98eea850f29845668ac12a062c32020c041050d0c0e18183309db735e48cc4e6181b603847024b7b96f6287267ed08519fa404a6fec393036532e665c8e1b267e399265cc1b70f961f348eb91cf1972398432c8dfc82e706dc0b986589d9b29445088379147d01060208edb062a3b3278fc6950d3228da78ed1fd24410ede0d583b70361263637386f50de626325bbc0e716ed3c5e0a381531e71332e7ad8f2d0d6e3d3a638cccb18e13c56185828a9e234cfc7284f0f9c6a394c35b8e469dff3b8478486b71dfd3c2e0a38e511ba23aaa77bc22f23313bbe87090670d6e43ca776c44109b5170e38785808947023c41a429f8b86128c14f904a9bc344e47d64dcf805e047247cc4871e92112c21f88f907b612ba064c09f0191363624481a31b890d460db87cf101e1f441a88d8d1b9e59dc00394b09baf45140f0cdd71b2a37840f093108913192c32d84889dd3192c32d849097e749445f98328853f0a7c80e4df38dea1bcc6f94ee5849622d276ec30324a10106143831d0081318e0238c629dab10942199058968334d486f46238c4e188c5a04dd59b6e37547f5822d2085377e6ef8fd49d9f188c3138aa88b87170c2514dada7fe36b2764c15322a13b0e325865d0525075696e81d502bd3b06199833c9d7f09d414186649d77192c32e82908c9f193c9504d178c925752669ccd31a2d3ace12094189d6308ec1608eaf83a6081274bc34327be3a2e9b38c9701150a1e7f6903b06323b7213bc28704ed3a065098377144534d62178429217933be0a68e80996734d46598cef13f635ea741cd951f1a3d7c4fd8fb09d03054c6c64e79829a054c772439b87363aec75f83151d81396673c8e591dde0c648024e7b872625ec1e441e19d7a07847ce4e799cb20c5c18a8ed49ceb1e74a5b4e738cd64f1c7344bf9829a2fe2734c7012d5539760a9948a9cb33fe4772831d20dd38c60258049008a39e2713c39327be0d0a707c0271c1d38761c983c89c1700dc01d80351c1533ae6758e1c98c7012c6314d179a2e3abc0a48ebe964f06dc6ec87cd239e2c9a6fcce251bf136de6ea8db69c4b051c0a98f250d6e3cda675c0e719d5387667580eb01c638726aec0292a71348ea9093fb14393166142828b18b235346ae8c651a4517e621285f89af335e41158233202d388e07380db1ce63a2c2f58e809c2328cc5248aa52a0e286a707c02b0301381e01b803b1ded38067008a6d149229745198aa50cda540a700c4bf1456295452088f314e537ee328969a9bf3051c0a98f309beb025c41a44bd898612f45364df3823e25ca6e7cdcf2079378678786b71e2d377e7d486b71fc13776074956a9997039c6654d959b2a3b0a638cc711995376ea17940899a705346694dd9828e57740db4dd785961adc6ca8d891f2627ec7b14c7181d631c26eac231045208bc6d38ffe9ba7452c8ec94909ba3023c8a580cd0f9a0b349fe4dcf8d6e41ea3abc08f006a1e443ab879d059a02ca6e6cdcd20aa108c82c4dcd885e10a48274db981ae136c6754db79b4e368a6d4c4251f9d369e10f93e90445368e11582331fe136861308a1c9b2b3af435b8ec89b1b3b6c35b8ee89b133e7435b8fb699fb08ac18c812a8eaf33f43ab4d799ffa08b48494d7180a208dc045439b87360c5c18c8f8a9ab701148f24cb9a9224c9470a4c6f81b632e262acc5518dd1d3e119874e837f04240df4d559fae3f0c7e694711f31346e07280e91c41345e0a7814d028a3c42687c0e920bd342e1ab904c91cf3dac71a88e720ad340e25f933e99fb475ca6d4cf999f2439421490d099f310cc21290d699db3a3499f8e3499d733ac07080e91c6133ae70d80e51f4933a622b912c995b32b473280d91c35336e66d8ce901ca037c6fc4ce99c3a03647344cdb81c203a406d8e0099a7054c0a38eb099974c9c9918e82997305348a681b6996341842d1905c995b038406d8dfc994b58b426d4c9987a6058c6524c7181ba39a221bc053086e022a593ce0f1e3a2c9c7854c67a1be168c8744c63808a3962629c26318c52dee3108a1e96ef03740718df8906b595c065479b809653b23b3c0f31a891d3e21a91508e5f529c0a0472da32e06da365c0f909b504ae0a7938d0255132634491f487e7) (ReplayFast.packedGroup 6 0x376a002c01d033e00120cbc8a72382214a0acc1092811001600e81a705721d041b9853307220564002864d0cbe1cc413c858114922a9453d8a93091a19ac39e870109c20f94ac2400582b2007415c81a719d6069438c80050a36148419c85f3032d0d46ae489b8832f088c1a8846f1b56065c6c4446f99de06dc72e87d1141623a42d09083121e37721a8c22306a236ac7ad4351982206dc72e87cf21124dd483f400582b200743a0839307720e4415c81a719d6064c0d287190a02334c2378e272a4a3a1c6d384731bae0d440db87d1000a16844878a9f14362a94a5885fc88e7334c6758e83164e3c92237d6590a6107867bc894682b300740d2851f07720e4415c81a70326389c28f851d0a02334c6758159228a078474142b9803a067c3b4801d03260694359854526fe12ec38c87410a8e0dcc299839107720e4c1c2911111ae160422e847d08de11dc269912107623d3448d801709420ae47458f1f1e9211cc70889391ce62dec31089ee927328ec55d8a65053e0e7c5c5491b91ae151c2a289150a3e148479794e9015a3dea48acb771e9a334c65c8e971e3e3d24239966d1ce62dec31082cd146d2306499876b12350a7e7e38aba837f0b3456e40b7ad9229b200ec0b7003a3bba08dc9c1067d007605b941522260e141c885470a8a02dc3b4801d078a0ee473d870f0e32377c79b88c11dce046c3e587cf031e1ee40df851f0a420a7c0769469266106fe6428f370a023aa40df8f1d1d36229c28e8f551e6633747a348c1822204c49f08cce8237377c60881ab1a06599cb34811a9113036c0dc407d817e01f2113c14d044d07263bc81c88cff19fc88847a38ef259aa337c66f1271088611093468edf36b44be468d886634d22e3c22f1b4513b621e94b888a7171c34643b188a624521ccc6732aa50b8635382e082ff0ec40bf436d873226b2161c68911810a76070876e844f03843d14197886636a20accf1b06d902de05b8ded0a8a02dc2a383b9078a0a1401d8de71a22355c6b98da50462054c21781590002126c7858dc082b3355c11882850076177c2f08159191a0a74067c0451d9e4a9205bc5470d66444c05b80cf0a42089c07984a1002e3bb41c8838527c259a40cb42b9846a08147589450832f117410f8def20ce425478390d51f06065c0a780370336394407188530f3a4dd48794227819e148405b854507224f843598e7d20ce3aac84a8f0721aa03740a78037044e066ca6e845d1cf1089e8339095045e3f8c8cc842921e5033e05b80cf093e126c29881a18dd21c720cbc0f307a206ac2408c4682733d5c84a81490271033e05b8501019e065c0cd8f2a819f3aac7ab8dd51fc6063c9998f82816f1acc05b80f31dda151c00b821f09360f1438c91130a8a17cc067839107260e149f0966903564fd4240809d274e0ae46578d131b8635d46ac8de91b6a053c073804b08520022067d1130a8e02dc35980f31dda126c24f83c50e3214c437784ed1e820e441c983852cce06ac9fa8481013a4e9c15c40b7844e235c3b483c50e320ee438785450d6614042f9829f016e4fd436581a1274e334c1c88393031e369c1618c331dce033c3e58edf1e4e1ee445342c39ec23ecc7628f131fc20414a4a40cf81ce3b9c75287cb0f9e3b3c5bd91d70f220b3406780471cb50a7e88987190a02013c28d85211e5e1be4a53833905860a7c5188a33147628b451e960f057f161c72240b7878a2ddc1138719016e0afc7a08d1318da323c6e88d58857f151472783c516ee1c642808e3319a639b41c88db71c7102de38c845d016e3d04636933f191d02de2808e3308ba02dc11883c51cda334c5bb8e5d1c71089e2a388d70ed21c6488984bb0e1e151435985330b06089c07c93f50d960e149d383731c320afc7c4808a857f4e9c1b98e190d2e0e441c98f4d057e3d242398e1111122e2c3108a37070629827c4c92d1f0f242447f891d1c8b1c4c93f42278a3e1c641c98391044e3d046679522844f147c1e283911c8a2ddc2808cd31cda3e1c71c93df044e3972378c6f1067d3e1e28f83b906853e16530862117993e067088a9e9ba338946e842b98942005ca3680a9188e0ae47584f7b809e146c4e94f4b8cb6194c7a5898c9bab2ddc6ea4e9f8096011474f4f4b8a4212e279bc0e701d24172667c101199d3cbe32a865f09713c2e02580089e0b1cf437f95ca9d533d2c86f908502125252743d52d27ce13ac2984e4fa512526c29840b79c9e3d547548f05016e50d2719ce331e4e3b7c7858e869e5739447838eab1e163d5a09cd0951eae04e481b4e6d9cda3b147898e1f1e1724f44534dd59fc63c2c833411b8202046a6d3cda71ba93b9eb6681b702a63b9a792cdd91cba3c921b6cdd906da3cac1198e5c9e373de41b6c1b71bb21f447978f3706da3c6a05bc7bb0f7e473c3d480b7059a536a752cf7921253a6e74d85a11dfa50d47a54e9b9e0650d47a94e459f5240fc7198e9b01c2397247cd36b26fa193447c4e399d1e374471c4d0396ee377c68181b71c8a1f2c8eb94911d4a1adc7544f79845e397274dc22327be368a74cce9b08523a627b4ce71267e388276aced50fa5046e667811a9a073a1c719905d1a061e8a7b1cb47185d3c4687190f520d139e67888eaa9867036c0738e868be355142f84af395e62bc458342bd9ffa41e484890930bd6)) (q (ReplayFast.packedGroup 6 0x2562005cc4317a630341af8b12800b0014005805b87865aba005c3970016026c1c986b3000a016c1e183b5078202dc99882c91fc6425481b8e510d5e054c0248225006a047c8708fe32d9212f48f140b787261acc002805b076a02dc08fc51f068502de00283c3076a0e4c359805b1912013405b88f928d250aca14843b055a04f205bc6b3000a016c0d383430896148425782b50926318406a94f71e61026e04d800b000a0f041e18501059202dc28f90e11fc63d5c0748dd8816f0b2488984b10a425b2487080b7154a29ec54984c11fc63d5ca2c915c81370e4c00286b30016112c04d8c9518c20f041e18501059e147c28e88e50966047c0cb80f7034e35c409c419788ba4dac7b481a51e2e065a167c0050016112c1e184b1096a1924b4f91010e390a7e27495aa8357036c9c2419799b60d9c0cb411f8cae1924ad040cb8cd6464a056c4e9089e56aa00ec66b29a214f2005c0ad001600740c9800507860ed40c7816107261acc2808f2b00b60d0a00ec0ad003a00141e1844101fe35c42808138815b002c00e86b3000a11049c0851f27a2063c1e1845d070a59a473c401d8326002e00e800b000a0ed41e083c30726110407f80cb02c202b2065c6b308824e042258501035612040658c951f063d5c6f78fe32666519c75540cb888203fc056cd71068500761c28391072e00140ae804f0882265c4bd800b07860f041b993e102ba013c4b382390a424f74220851f0d6644448e8938109760b2c0d5848127ea17ec7a690f11e923c7c14f86bd22da39a2005c005076a002c22080ff0686151c6b8400b800a06941e183c1009e05744b3821f0472002c7b28ecb1f7227ec7ca400b8d660014220938108ba0f0c9bf8477034a14840ae804f12ce087c11c8e0b003a0cc40058ac1009646640708e171c1a38ec4fd8e28803b14840ae844126fe11dc70583311ca6435c86780e10195001600e8193000a02b416783c50dce192c00e91eb28760004a0f82850076196c37986f5023e147c28e8cc71bf20e446d39198823f1d04abd969f0b0102b600e81930b8a001432e86f5059e0ee41b886b3088200749bf84bb078a1d048f586f30bbe17841b981a507220e4c08f80ad08ba134c2a38597009a127c2e145978b2e24522e2c005059e1acc220801d26fe0f148f586530cb6177c2f2804f0a3e057416b81a5273211741c88393040a348c2e2801701e6325c00086e71b4e32cc06a808d0cbe36dc62d465f850a10bc05a879d0f6234346b68ce51a5a519465445c58dda3d2a056c4410cb6197426d847d015a4fca167c01d000a067c167819300c214046788d1d0572335a167c0051a0a00740cf86b308820a1401d91eb0ca6196c280851f05ae06949cc845d1ac237dc68e8cb51b92039cb1f8ac1029a0b3a2e1c6f30dea1b9cabd85810cb61bcc376864b0a6206940d3969f09362632295c42502e112ae1cb858088fb03cc776446fa3a633221b3c367036d0f5e2d081b886cf1f2c3e687b9239e0d9ca5b846f1cbd0d9e70688a71c250ce68888580832f3b2c7108f65032e3c6204dd4f10a3a5592002c01d033e0012004c8a70eca1efa002c0050a8e151400e809b0a42002419c81a50d6637849bf845d08ee0f5c1b38e211fce3f447e58e711a1a39d21ebcde1002e087c2e28e211d963eb47e88fcb01c6032c0a78fb886731c3c16442cf80961e34035882d108a0f5a14ec22d0466088c1998fea8197012c4b440098d66151400e833926fe026c2908005034a14040048eed01ae03cc14e80ca85930b242c040cb88fa0b3c71a905b20ae032c746447d9ca6435c86780cb1d590b3e7058ac104620b3c23e814d1c1a3be472b80cb9242023c3d580ca88fb39f43c891370f0a1e9c41d80cb12423a72167ce7d1df6390c751814d0ead0a76a7b958c80131acc2a2801d06724dfc00281a508ee382c22e809b0a42151c14e8ee11c6a416c82b8dcd029a03840258ced002e087c004429d834a11dc70585210a8e0a747298f0921ae433c0a6804b0846587c10f82cf05a2005c2558eac88e71f34b67429d88ee069422e819305390f5e1eb937708190a7670583310462148456080e70a8e354c005cac11eee390c8608659053a1e74024800b1cfa20cc81980172ada08d48084339800a026c28f8f110a4200740d285450a0211f40d38cf91dfe053401b8ceb08e614ac19c905f20b6168402581b923c61f2c31294a88a57439486b8f290b420ff40dc83d52bf21f2a19cccf9067111f6788845d034e11ce67c8eff029a00dc7878ceb08e60ce482f85a11da911ce87290d70b42214219cc2310d6e354c868409b803a064c04d41738906526a04dc01d000a06942a385450a02026c78c86b31bc24dfc0b98e1b1eba3af445387bb0f7e473c3d4883f06722ddc6dc847709363e844908fa28673214c22e8eed01e64c9473241739eca388407185c51c423b2c7f388a7028a08c43dd87bf0a561e6c8e7842f1fa2214cb298fca813700143598545003a0ce49bf850102e6035c07080e716ee136c7098e15093611dc0848e2f013638b20b9c01d034a1acc2a2833926fe05ca237c7cb0f9a1ee48e79349026d0ce619c80e71a1d05ce28081731c260ae470b417382e6140415c8147036e1f2c3dc88a71d7105ce00e8f0d159a05cc22e91110b850ce66f085011762332c15cc1470212) (ReplayFast.packedGroup 6 0x7521b6c6ff0dfa1c045b841d5a99a2ed40bb814108aa12ec398836d026207540d993f50d960224210843918c655dc39084c92ad2057c66995630e460d0437d85651da60ef47e48583093a199433387371af2234c3c485ab1866466249acb3b0eb5239646d88e50f0e4e849cd924117390db622a8bbd25a60db40f985610932269447c963a83ab53345da81770282115425d813103664fd43658089084210e463195770e1e1324ab481d519a61c8c2b28ed3077a160c49a8c0f17e2308461f83f10a6a431a49acb3b183a1d5455688e10f1216ac6bc8e232331246e6309380922b109c86948fd82aa3b6a47cc43d08720f8a475c37906f62d4a04dc679013523a6470878911b61e1c9cd912515e9239646d88e10f0e1e249208b61224a2d7a465d699110a28fc1bd8a12910b0ddc1bc8a1090a342dc85a85a31f7d0d8e17b90f915860d8a419cb6506ee2e821bfc37d24920dfa3f3c5d70e560bdca9891068f631cac5a447ab8a6a49923d4c4bf19251d9650482fd2be64b4a3abca67155e294c47a8a248ea3020c0438131131d11aea43846a86bb20643c3835c883f389420f8f128e83429c7dd859f21551bb68538fbb0b46428a26cc4d90dda167c2d090d889b33f6c7ef859d1fa9135e26c84d701151bb686e85a321cd1a067f190eb0b3e43c20afd5632ae2057a32fc7312321195e06d8df48bf32d1c61085851ec517ce5d98bca8b8b1a0c8c345c38632098c56345a7850a0f940638ee88b2f3a6421784231d41143633c82410f15130635284b8896317e45a0449388821b32243c285085e108c6e341f783ee022a14fc55f2d8102b62ba89d68033165414f40058a8a151c00c80ad090e02b40028aa2890f24444ba4451809a014c2584219843200c2056c38513661c3c05680190a8e151422882ed12ea0b9c47b892d11d634544774451815a00642a38545126a25d21b3d163139502b638780190a8e1514002836706e600142a28547003211442ca8373000a15142a38019015a1142167ca63073e28e2056c0ad059d11462288925132d114655b8ab925b2232487f8a63153228e41cf89ca86cf30346058bad1392265c4bd8b351a2a2baa164c73d185a1cea0cdc681277500664d9801881a32e745a98ad3175629840688b22832f47f496c418fa216094a04dc67114390066387800507220e4c1c280190ef2065c551809b000a063c5108373059e0b220c7c005156d026e0028aa306e6001455c8ab70136063c5b98aeb0e020bdc887867904823454464878b166a43fc0b39371273a2ac45fe91a0831f0014510837325b2234c3c488cf10b6001429986790482066c25d818f273a0b2646b8ab10d361c4c42b8a98831f1bfc1b98167031e064c3c584870dc246fa0cdc373023e16942c180ad1531026e5d695d711ae2efc15f8ab0803300643668019000a026c0cb8aa3000a29fc00280b70e1e0dcc29992d911a61e2416482cf21c2419c075819b036a16a415ac5871531066e2808fe32d92376428f8f56813700640028aa3032e0e141c983910e1e00141b9853301362dcc5758c0b175a1c0417b867904821e2c139873902ce2cd4469939d07561e245fe8c4b07a1026e0cb838507260e4400283730a66026c96c88c911a643fc89587892bae0ad41b3839d07a206d40cf819b0b52160c47c43679396588c57d42b5977e161c4e58c810b5107860ef935a8137001405b4019870a0e4c1c8870f06e614cc25d809b03c20ad41b386a51f6a0b24167948f08a2124c5b78ae917b22ea45ff8c0104821a6c00c4493892613045658a1d16022be417b85d724421c4c4af88ce89831c9c33c8241260a2344467884b098214346118c31088a1764b1a450d8efa0fc4a6a8b7c89832d8c5f08bdd17c60bdc2eb8c7c88a3047c83384c117ae2fec5738ba716da26f497b845121e5130696c88d30f1216b40738f792129124e5cf8b5715ae1df45e2444b91a2114499c4367856a026c0f084bb070a0e4c1c8870f0a661a947da82c9059e523cac685f306ce2b845768b05143a124c57e43678e1e0d9c5c48c2717ce30145e48c3505ee1c1c22284e10cf6090447e43678e1e2a0438783670982112c0da8fc70b4e221c8bd8a73118a2a6a260cb6917022e34249c58724c9112e120870f05ee1c1c2258be9185230e433d844509c223f2225d0cb0e1e26d45ef8beb2d7a161c8e1875c86cf2f042c38ba317810ad604d81e10e1e0ad4167c2c922250ad625d838507260e441b982b50d4a523c1b282cf15c62bfc50e8677088a560c91042cf87260e441c2836506e64c14468884b059e0d7e53a877d155d0b3e5b58b83171e0fc4a6a42b58e1e0e4c1c88bf1173630bc6078c37162a19ec38394f716ea30fa0f0c4bb070a0e4c1c8870f0a8a00141b9853309b6537436580d70592444c0cb80b715be0ad40f08c25170e300c5818be50e020bdc88787e70a1a233c3a88deb12bd078608f90671ca23f8c39e8b7f15f6098c467880503c10ad65df811f178d065e0028ab88137481404d411f8b0e04e40cb88850da61b44940409b89761c3c00283730a66026caec871d0df62ae455b8aa3032e2a6204dc38507260e440028373023e026a0cbc8cb0273161c2d2411f8e3a0f4437d870b073a02dc5848739119243fc8c188d7156102de3878ab681371c3c5cc8c4317a62c4c12086792386))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14fc1888ffa83a70dd4528415f956e221456c837b16b104eeafd83bd10a24a643768c9525ea04ec0af4041805e002c26c856102f605dc3988041010b0fe418382fe80830f241d583c9073a002c017929909b2059c2c186ed134e5334387876515a201047a6967f11be236c441881903aa02140e986a90c2e10546e793e7083637eca8a89a483a7074c1ba8b291f0a19ba0eac787273623ac564868515a5074e58f8b8d172618843374085959e0d8c56d40418082236c3ac875b0e2a1a7c59c404190321e1c3118b09010900be04a800b2bf600bc1de84d90ac205eca66870f00820b7c4d88691290e07644e740418e1e002cafd802f077a214437689a7008226c4a43815f82be451c56841cb86f2299a0afd14711950106a6689a7001657ec01783bd0e1e0ba4a7584d90ac605ec39880410d5258640e984b280832144061869d08d6021c02094872a7606cc6d98329080a075425f81d681870b3c55c402f805e02563858720810b4e6c4758aea805f0f241d5802e810702540498646805f1c3c017948703160f2400584d90ac2158c0bb86ed134e533439880cf018604c4043840502be0a2c34881cb010602146588f3c839754ec1ce956306820adc33286a9050e0102061c731001613642b083c9134e033c387802f0ac6160c37694cd0185033e38693ac8187521c1ce817b02ee04c4067807f0d52498c259841b134a27049e240839c920994041408592d6168c130408399623e9a020cc671fc100be1e4800b09b2158c0bd89a7299a1cc4017898f07561c3c0408bf300fe4bd47a286910792010435481db0cc9010604184050e1e0f241ce84d90b061bb40678ddf0082319a017d2dd04ba002c26c870f03660f241ce856302ce160c37689a7299a1cc40618277066612b435486b1094e38c463880cf02be088c2358087010a050c2028203039600bc258820d122e27d423289b6805f1bb426c858307920e7438780cf126a1c3ca9d83c918e20ccc718839d0dda1c840af82230df611ac0438143080a380401741d59ebe2d9a017c8db1032237c44184d90b0658c4472868d005d033e12d8ab1126a237446d885b0f0e033c949836d22ae20ca061c3c90756030a067cbef1816307c92a8c3a8187538c0d980c304ba1c3c1e4800b09b2158c4d394cd24c612cc06781d3883626941259514819f136493184b3293631c41ce858303a6050c0b2833b0446033c6ef81d718ce1adc658404183ae12fc35b804116cd033e259949b1da6101c06781d503ae0124219915322b240fa0e9c4b3080e4bd40e941d7a1b2430c67e84f51df9075612d88c31561074e26c85830e42558c37d83410412033c6ef953b18ce32c435b8e592dea24d444e88e51725033e12d889d156100be703806b0f2221143fe88231aaa0dfc1be8cb104860b52005c1d5001653f40d7911d09e202fc27780310dee06b4398849d290e4dbc0eb834080170754005849f05b1002e00581d5019e06cca43802f0d02574c1de9658805f033c0d9800b01fe05dc0ea94cd093a13340e981dd005e113c398868705861994098825119290776180812f065608e4045402f899a00bc0d98177080204c4a888c95236607720e9c1d5019e11740e98e7884b72e6461e8c43169e2f4c338950283a7002c1de89a703aa033c0bd84990ea211e4227849d0e6219940d994870c2e074c12d81d985560d0a0e9c3bd0366521c1748fc9068504eea618572819f002c0bd817703aa269ca66873127ea062c3a8802f1dba0b6424080c727ea12ec24e849926de09440e981d7192a17ec30d81410b06031c1658167019e489c1e6839d215e2b4459d893511be220c09d8f4d0d7904ee568893511b6206418185970c45033e1de83428017075416c81d5027606cc0fb817702ce113c25d89a7299a160c24e849907c612443a886670d161a1ca4381210ad607440ec8617065604c40a183c9073a2ddc1d587210df6002c3ab8c4f2cfe2cec46f88832c621af414382d112e20b34067400b9562002c181871323421a6c46d88190c46165c93c4623972e0d8c5e8459791d223aa143ca1d0c420a1a2b5c30706810f8e24e81d5027607dc227873108f219940d9948702f6269c1e481db856e076a181cab116262c4457588e92341076e1d5825b03b60d0209dc1d502760b66ab495d28537439c83290911e06432427a913a8277075424094cd03164fd40fb817b089e269c3988561093a12641f1875126de0944b5081d703b60c0c2b5814303964c4c2fd813b0e1e0a6c16c80411e910b6607380dd0736399c72a8e630ec639ba14dc2231c623b4c1068435122908363c291530fc23a3c812903f0536083209dced302760b6407380db1d090b667d380dd1cd504ee1118e310276373449c8597041a1f8440587f9069e0b64311908c8277454c0359077211a420409d9022927340c421790348ad705dc0a0834083ef05dc8c59511018e2404125843d03660a2c2699605025e07da0eac45503aa55a42b541d583aa53345da8177028205ec49c8cf50ea200bc08d493983aa0f223a8c455135e26942b096a4871342dc2cf8fbe83ab53340ea83888e9f055c3a740c981f203221c4c1770ea22ed40a082fd25a624e41c4834092730bf438687310ac21be22cbcdcd0536165a3a8cbb50ea204c436581b283ab11540ea849f0b5755a42b241d58756) (ReplayFast.packedGroup 6 0xac08b93bc883f07649ef441b9a2e193c259429b9cc20a6c71041bf837e2caa0fbc1f71c9510563289202880310040a98d9488033ecc0a78ec487f7040c2dd43f987f23f4c2168fc287f310c42158fc487c7151c2a2808a87bb360476883151dc5092e1258998876741c4b6a8ef0874310c42a042cd83d619d4137401d859a00720dec4e30b0a06f21c4c97507950dfe38583fa86fb1c2c264843f0e410d8e33485f0843355dca3d841b04310ca634f87150b16496a188c6a9082a185a181c38f12f60f4a180c86d0a810ba639582f70e0e44ca171c4df04a50b6642a862a85ab137c3d842d18d1e09dc24642c38e020eca15ec8dd11b6568c4af405988b6116402c8030857742a479f850721610ade35382e70ef2523a129c7011939063e1cf818f115d0756129910b03a9085610a947a84c3171c1308fff0452410a08dd36702350aae06c934a853b089411790208537398406c8e70850f2a6c52d8377148d0986118829c84470a141f28dc483a700dc01a8e0882bf057c0e941fd99163d920fbce210b46391a0eccd2f04924fc20afcc5502bd074e62a8fdc82ef10f41ee416580fa3b320afcfe50b3a3f6207bcdb304f6009c0ff40cd8e62115477285c4819303dc75f80a080fb3a041ba837b14c900be0008daf27da3234b838c6a8017002c0178c770b32378a017c9d700171c3c01789a70016057a017c07d005e05dc2b48c7680fb0324005807d019a0c3c0bb85f315e6305c1bc8fbb02ca41c20bbc0cd061e00bc0058fdf212205960dd87cf101e511a0afca7b154a2a9c54386e31525027e28184270a8101f6064802f0016357470780cd013e031c34781fd036601f40878030813f0c3c63b8bbd1fbe241c84881812cce027c0ec8a9314da29ec54f8c69116503360648c77005e002c0b290aa819300bc22a85aa805f1c3c2cc802f019a05ec2b089a70016074c0eb80c9214e3eec8388a7b02be062c0fb8ef10d62088c27a909a82bf05ec0bb81b3290e057c09841f782aa062ca158ef11d2600dc02280db03821f3c8f690ac83a71cc406740c983ae429c7dd815520e2032471e80e103821f3c407834f044a08ac81593df200d03267dd818b01924cc49e98ef118e2428c7499047006e10c4022822f118d03362b189a70e62002c0e9845d018e4a1424f81f7093a586448681650199074e2b08731019e53341438177134e002c0e981b3290e04c420f807f176a498c66d81651f763a4c2518e3c83a7002c13081d2850f0b7c1d583c883a7062c8538a7b20e23bc452484f52daa074c84d42618016269c0b241db83e64b4a0afc07f010e158c398815f2ac60cfa0afd59b073a0eac552926303b6098424e86650cce1a1c7c0815e84c3122c46c425b85da1de41e7420d94ba2a9c5528a1b1a2a28ca0ebc20d03ae0dec8f442238e621214b3089a522ee1e8415d83c8841b2e245ab83791595075e58283751791074e063809501131014201808928b5059652e8aa506ee29220afcbc7170e540c59f4041862e59da005c70f00160104a4381ac82770c5cb3c400b8082002c0d782230d021d040af83bd0276315c20f8f7f1fbe3d4c1ab810907424e1414b80db28563a9a0afc2230082002c62b8f7f1fbe09844ec8f52822b00ec8cc408d81d24e12020c00b02be0234111874109b2059462b948703660454238847b09024f5c1e480411e063f7c8738de521224324a33831709ea31bc753416582ca062c1068c571fbe42440708e5d046643ba0b2c4d90366031423d81d709b21d0426683c9083e059404594ef043e08e415e852f069e20343d781d30b3e3c0c4cd8f5283af13640d987410d020ef426881d6822b04541d295b2819b38f499f8e928013142c004408d82be002c11186810e82136406481b3021e0834046817918ae0334079849701aa0e9c92f894b04ae1bdc35f803111f2136a066cfdf21ce055407084d90d023a9c12d808f04ca033413082970d86246a046c22302be136406481b3021e002cb33808c84c34194830859f1f510236111815f09b203240d9810f0016023212dcaf11fbe439c75380e102aa023ca0d81b6841b3934724859f1c3d023662b81811fbe439c7268ea7011a03840aa883483bb051c0db415f8016057c2cc84d883a7422c780899b1ea1057e005815f018e06cc0e982230d020ef408780c708ba097462b81dd0262050c7ef80bb1c990776347928b03fa01f40c040bba9ce02ea0ecc0e101b6380a0e9c0c70366043c347918d2316193c127824b092200c42cc966707b653a20afc1d300162ed40ee8cf52702108421c822303b21a041de9563252a08342648741031609ec13a828324a214bc769946d02be3a7c75390e701b623f2111c00b0b310836372872083bb074c00585990e822ed40eb81d98366043cab8813083af062c9fa8c570535074e005877903a5057e2fc815f0ea60ddc5dd41d5873e43e20e9c5990d01057e5d985f906ee1d4a09dc3892171021621e8490808303fc1799563046e0cf2005c00b005f55a4a29400b801613642b0817b02ee1cc40178085008200bc00584d90ac6269ca6687310276057c34587a12bd9057e02094cd134e002c017813b05c657ec1de92990dda1d946748ad102be074c442836d03aa0dec3ed8b5483ab1f6c56a41d38e4e288c0e98b5b17722f345d787152cca137c29a81eb11ba)) (q (ReplayFast.packedGroup 6 0x49442ef819d287a08141b796d7005e02b462c84b302ca4f342bf8f4e815b00040cc80230dea49440ce943d06de192c373874502ca3672017c0010dce018401780230c96000432e86f50bbe37b41df8081015a06541489143067902b637a85df24a23b02017c02306de0004373802f00c30f1c38e402f800206740cc865d0dea177c32585e505224944102802f00b71c3c0b2402f8dea4944a1e8223050a0f946a68ca31a52317ca0b85c31ad1008e00086e7078a1c72000d4412dae008c02d828500760f9437a85df0bca00040b080ad00c20cac60a823916ba259c12e941f035e36bc6888de71ae632340178cdb02a608cc6ad40adadae0004011805b0dea06340d180610656241c11c898701e20f8ca4382ae80c300049f082af00450006011805b2d5e018400081ad2dae114c14283e51dd20cb4157400180465b5cb57806101fe110437a83bd0002151c6b8833c80035abc02d80232dae02ec030845308fe5be424886f5065e326c3b4857501fe17842f192f118921d4c2cc84a31a6600041168df080c3008cb7c805b19361bd414283e50cba192c2f085e5283e02b424481ad136206cc196825d289234c42008d4300c22542056c28507ca196c32580bd091a008cb7c805b01765b5cb5786530cba1de43b48575112202b416b8dbd0cb631246488a04817b1c3cb6b802300b602ec2b1876f02824cc205dc77b2d5d02b605f81911be501162de83388047016c37a8023008a02b4928832b050a0f942ef85e50b4e2e54096820100e625ca056c0450046177c2f280ad0b4e0812056c05b008a0202000c001050a00ec2f085e3015a0f8c2cc92f11aee121c76440458046016cb6b828507ca197437a864b0bca080c22085bd08fe12b41488045061e4944ad6832b02c2063469b92b90a9a01cc280812d130e126c2438d3f017602f467d8d07069234e449040bd9a7e121c69b8285007617847648d491af6316c6908265143d02ee142803b1a023b246b4404580b619743258023040611fc148845d050a0f942ef85e50dce08146d3849118b212cc05e93e108f202ec08a8047008a31e466340bb850a10bc6398265017502f61e1877900b6008c37392910046080c23f805b095a5b5c1e1828507ca1b9c6d385e50cba192c14885df040a326c2ba84910a5e16f425d853307921da41ce83ff017a081c14685a51716221c5bf8b97116e2dca146c3ff0b0e291a103c2850076177c5b795911709080e011805b050a0f9437a82031b1a4942101c0230446177c2f28203018e0812101c6e700b6008c1038c9b2522080a103c28507ca3632101c28507ca1b9cb6b83c31b4e192c32986c90b7e016c01185e10aea0f243b4839d07fe02f41018b7f17222e5c5b982bf170d080e14283e5283e129c01d943b1d9214fa05ec5df0bc2262c4c1931b1309020632e864b051a0a141f285df1b22355c6f38d312db63682011c05b00465b5c1e1877b0dea02f4101820706561de4220865d0bbe192c2f2946b0d960204b6f4207850a00ec1f286e71b4e4f840308d111bce3334217947e8407016cb6b86f524a21de422085df28d61b2c040828f040e15a46c840bd80b6008c142803b07ca129ca0f80bd04060c3c14f95ad1a6e12140d78daf05b51216142803b26620b6e63f8d111d9235ca14fc4a704ba34446ab8d73282a2fd416d8153257d080e05e828507ca507c253802300761b9c6d393e11a2251fc66640bd80b6008c37a85df0bca494405e8205040608d412e8ebb050a0f9437386f524a2369ca0f84a7007606b41968479090a355ca0a9158817b016cb6b864b0ac2008e1e1877b00461c3cb6b87790b0251ac25891112261008e38796d707860a141f2805b0ef6197432585e5004606340d18581052202f495c9111189102f637a86e70de655ec9ff828507ca507c253803b0656122c24893e108f2331c8cc402380b61bd4b6b83c324a21dec37985df0bca178c3738581053e081410180231d7602f462489a51be6147cabd429fadae0f0c02d877b0b02192c32e828d09b219fc2c0805b0ac60a7c0d444d9a52e13642b14569850a177c6f38d3118ca31aa2b1c5e50bc616044d281a88ac306cc32e828d09b34cc43b743c380b60f4a08ac00108f2136202dc05b0bc2178cb6b800525e20a1401d8d111b82000402584231ae6598c6f3405b834a016a002c5430009016e37383c3034e12b42f085e32dae016c2de800525e2121c220828507ca177c2f286e70c820e4c6d382051a4614bc2a6815d198e136202dc05b02290f0e1e1871c822b0a141f2865b0c965a7c0d384a70bc2178cb6b86e70e3a16fc00292f10bbe179432083931b4e081469181150096371c6df95e713550456297828507ca507c08a453f9ade352435b8d7a8a5f05340a98c9e89b3045414244a3894645fc69f44cda8ca4e2c14a44919d860a142ef849089670a142ef8c5f1a52314c6cc44b18bca178c2c08481134912b60008cf701c63142253c0011a1203ac67b448b89163f041148d248947012c0228c86892333cc6808c5118ca3462245cfc11a91121602480471975120603a806f09b511e623c8cfb029232da23cc14702a632fa238c14902a63c62235c67d2dc10a7614e8d8688cb03ec17941fd83fa3df222dc027003e009412789c688b3178439884552619113e9f3959482830b7ca15402b8282) (ReplayFast.packedGroup 6 0x521c281905b0b3e14cc0da80651c6a16c47b585c520cd0196834859f0b76001c280850320b601940dc87cd0f5e141c79694871dc214cc0348f6b014659340b9906680d30644833406581d2036c2ef905e800f41a42cf85bb000e416c213817f0a8203a4070886920be38d441d80a11242415a003c53320d2167c0218a8720ce16ec2b5845b1e5a149419b8ee100ca3dac0c881931c6a41248228317000d01960218a870b7615ac22d8f2d0a4a0cdc7708533020a16c471a806900ca03a48d8905f01425932034c53300862a1c2dd856b08b63cb429283370b6238d4770810502fe512c034964d0636526a2d8cee1020a16ec070940f28961174a4d964c866f010c6b281a5031a20041c7833720923dac6858a5c88b7116c2d8456b8f861ee443987cb0ad615022f1c1a720cd171e0c990668b63229c770457b829a195a2b4c1472651120e0028c488637117423f84830346417c82b964d1dc203a4828831a88df087c3cd906a8047419c0da80228143010c9fa86a5014109a638f91012445089e1348226853b00146554227844e3b84822904908de3dac49487b51026053c1b9829c88df0624833429d862e0f2c1a3833b053909a60cf906683b30a2c68b864f03b1089e0cc90668087419c02185c680ff08cc3cd40438b36010c7b58191031a38d4770807f044e3a3203fc0431ed606d42b8846f1e5a0294b34807f25ea4bec7a18d4080ff01fc97d80d4808716ec2cd8043282238d40d18ee1034e41244f885bd20be03a49f183172089010e2378f2d00863b84b3793e0808715ec12e85690b76166c9f1804304d115a607080db1c6a4cc47464269820a09740dc87cb0f8a09a471a81a72662412474683750ad109a60dc87cb0f8a04140908167036a02bc048940f035205b433d837305ee090413487eb22564edc1e8446f838e419c2f1905f0b7a418c2d890690a0e3eb42cd846f08b706340d1845b1ed5178e2f19067034638d42f181c71f5a03a40a390670b3606e43e587cd0f72473c2f89485016a415c22e949b20b617cc83487d70bc917ce833818d0b5e3daca7990628be3419c04885e5831a3daa2f1c1c71f5a03a40a3859b2ca23b822f0d3251d1911be0dd846f1dc1177e24d8e8c8b8f071c7d640079dc200dc83180e103821f343d79437000e1d3c83545c583260f4a2e1c0cf27c116fe18b8193209116ee0a990448143359407c847b087a582405045ab81b64c92050c0a10cfa53d22d3d42b092e0f149984597862e4c42186c30d02ea49822c2c5430eee1c8a1b6c67706da1ce22bfc777232915ce00287208ad701940dc4569812e05b2251c4a327a515867c882e28a7f1c344c9853e845b233c42d88d1109647cc27086770dfe0fc498191091282535498084f9045a10cca9f453f87024ba228cc45d07ca526c231844309721d9c25744b18a6a12c210cd57700a60862258c87d0f12219ca0285a90b4a023428b43898ef21514002854707110aae0a482aa86430bdc3808377064253021a5c70106ee530417b957e86531c349e0430387224b72146c3cd297a0f4a02ec56113e216fc2a4854b0ad616bc46685430b7a166c2bd857109620a34541859b0ac227c42df85af0b7a150c2a4854b119a15ac2bd857109620a3453386ff0ac227c42df85490a9616bc466856b0af615c4258859b0b7a150c1468ab90cd61c9451e8a9d14ea1a641218445060614fc529839d06ee0f4473d82cb144a0174a7b8aae860715ac51e839106064b4c51281df06f215a44a1428d86521a5c28c96971fca438c84c80e902a607043e7880f06960d3c38082330519146637f9601119243fc2b98a590dfe580446490ff0ae623443358a8514d628bc22285188653030c53f8a99151a28e41948a708ae71b8c38a8a3122ce0e7c52d456b932e48422b4d505091d158e375833c8ac327c42a585490b7a1ddc367453f947a540c529445788ae5a4c018452f965a2cf455f877d1631020e04187fa8a330e7cb1286d722cd13c61c98d1689b3106429444b791ae293200ec699003912ce1c88c1889630e141d28c18895b1a5cb2d445bac0e38d2000c00108b5129e000958885a3000416840c980020322066c00101990cde00083368947000475f44918002197a245c0010b89033e00080ce891300046234277800209da243c0011aa11216000894a88f300043974475800232f2050c001014104460008110883b000420e446d8002274a200c00129f50ffe000919c878b0004a8443c3800214621ccc00128d90e3e00092ea81530004054436f800245aa1a8c0010cc90d2600086f88673090c924432fa2c659fa196c84f09950c4e1a8957a85c70004a4642dbad060a5216bc4552a910afe547858b15350abe51b839f14c10a7e9b88a60851f1c54171428d845e45ba142c7050fcd099637b83508447036465341db871e076a0bbc46d02ed081e8b4923f1159080e381839884031c14189417f82aa205a0a0c0371b9504b67578c4c822b18ec31c40bf8e062f6a05ec22f2ddd02ee278817e815b039c7bc4081884e12da030c67908e900be3818bb68047069c1e94001a8820004b5783c72dae5abc0308001005e03f422085c90c960a141f28023032a1de46524023adae5abc0308023005e000432e86f50bbe179492886c71e9e462c102808080c3000437380610002066401185e50dea))) (q (q (ReplayFast.packedGroup 6 0x7c1f1400b803e002a1d9c01f1cf50e5e00f848486df007c64c41c9803e07221acc01f12cd0d5600f846c827b007c09e4337803e240218dc01f1381069600f89928177007c05d40f5803e03d20c0c01f1349022e00f89a280eb007c4d04071803e265a037c01f12f5014e00f897880a3007c2264043803e22d2018c01f00610086045801f80a20cdc0108043099e135400f8071124a081c47d405192120084026c58f0dd25b7200fc01f00e201342c58904809b24242c1802100e2010c029804d09aa555422a8b7929d2249447b88ff225a20ac22c88ef125a24741cf89fc8043019403880210b12010c0d284bb123a46844708789224a23fa027c6692cf50086482801fa3be008400f806f00ea575c0c08385180e010c2c8831b093a125403a806f003e575c010818106de014430f81670b0601c425d8053009e23b446d88e122f61e1c3c483590a5a13742ac89e306aa26fa1acc5830a660f0c2d2897f13d201dc4f3431b8086134403ac5910086120403a8359125904e6299813880eb1dcc1d9406f808601bc03a859106361c241cb91792522136a18dc58300e21d34028892d06b24e7418d8f8686b3160c038805111f6165430f835912110ece02187430e120e5c8bc8480871b445c3aa41a58d525582039c673034901c6140807080af0e3402b404380e6010a1acd169253646844e243558f0e1bfc45b92b5129101ce3b4835500e301c4037807300ea24c21aac3370ef21144492858306aa0d64b3f839d26cd0d6646d87872c0201dc949853d0dfe270c4bb8995177a0de44a24355809e531a19bc70f12590c6e30f859885eb11542b281892c5109968fe873c849f13a439882fe835f06bcb0a81b284970e449694227acda2ada106c68f06a2093c12541a78e0e550a066c7b111b900063418731000203320d2c4e1088a49c20cfc58710f6237c2b7855682e7121ca43416f82a6039c5f641358ef207e43d1921d0a8e135a032c70f02e60eac91c8aa7154a29ec37f813514ba1cac0b78a1b25520b7c1c995b714da0f241e58aa10cee49a48c280650ef2176438988cf11922a8c87f88ad0b06069445d8355033d069626e84e11526159c2b6819d0c9d067e0b983ab02de286c1c982df0792019491c8aa7154a4aa4536867714f61bfcadb8aa1230a04d452e82f505ee0d6419f8a4919c20c0c08a957082df2a9453d813514ba0de433c816f0dc20bdc5248303024255c42998f0482df2a9409a8a5d06f229ec37f9257119243fc4678679048205cc1d59239154e1cac3c5816f14924dcc8a383030436521c550841d0bb21c4c8d08a930aa622ea0b7c13514ba09045528a7b0dfe0de433c878b02ce495c467880511a21fbc8f9890f02de2a7c0f5806d25ce441cb4a8193864608cc1f78f5882df232487f88cf02e648e45538a7b154a2444385937129f22a8455191a12aea05bc2c18a8704ca10020b9c281026a29745198aa5154e0e7c0b988f3149105ce5538a33026a083409a8a5d073e2ef454f870d0d3e2a9453d86ff2526233c464885b21fe0c0c8b281210db248ac27d416f952604d452e837705ee19ac395890f12162a9c34b93a108be23444648a331096227c87f83ab2bee4dc455085d90e26468412984e709ca15442a986b10c8e3acc11e8247048a286c3c092a905be20f453682c102de082420495c282df12f4b228e72827719dc791413592220c141d283852b7a228c943825700ca05d40bc8031079208dca3192da80cb06240c1870f154a4b74524806514ba228ca658a1b27be0dec1d9406583064b7453d8189030a01943878aa525ba29241bb90ae80cb1c3c5528a4906ee0bdc37f8167078e1de43b48aa3154e19ac22f878b146608f432282412a3e0b4c50d8a930c9e0a2c68b8731083d015621d85af26d1010e027805106820106375871c80471a949fa4007a0ce001c7d681991dc2067c8249045044e165c7964007a0ce41140118e3501c201947b5818d1dc2001c796810300860104824404380ca064c7b54007800e418c0328f6b031a3b8402a905f00863594a3c946f20d2146c2d080cf0b7e2922050d64f2d9901560328f6b20ce063477080231c6a03842dd80a11d1a127c24d906920b6015479681030a22376a02ac0651ed6028474680a50936416c24f9069000e418c07980d50882008c71a80e1006a16ec0ae805508de1f440db40a1804638d42dd8dd280cb019483381a31dc2069c82280a102764122032cd65000e418c0b781151e5a042471a85bb00ca04d20b7cee10b7602840b78f2d28ea0414990416f9dc205bc0b3800720c606d4021815d208a05cc0508167000e418c220843b20be41ac82d88e719ba1e720b7c167000e418c0da80431aca10fc0b78f2d02ba04540b9c54d000a06a20b7d3850143001c83180431aca03a407080db20be38d474684410142419a08ad48727c2028e28d80ce80cb1ee403240a188fe169c9bf4007800e471a032c7cb2295001e2f18e3501c2171c7b5800720ce069477080650b46417c05080a30f5a475c24f85e0814314ccb2685350a7211dca4d849f087a416c74683fd07aa01a69ca932480cb3b84082809101c2001c2c185330b76358c6af944b27c606e4a0794110b6213dc27987cb0f9e19ec82d87c510da109c0b6816f0a82090417b84450a1204549da4007800e140483485071e5a) (ReplayFast.packedGroup 6 0x1384980894108f213e423180e5063a10d4039878d239e508c0598093104101ce3878a0c805f015c00a85eb14a6078c2f4803900ba09742f3918914ea111401789d100e605b41bb826f05861d84468816902d613940834073805e2744529805700ba005453a912b0bd6078c2f4803905ee097438285e70bae1ca403980bf0faa1394273855302da111417b837704de0d844688247020f212c3c1846308d21e7407280b2817f274422291890db205b4137855d11a205a40b5884b08c611a421980e5017e508a039c02f13a2294c02b805d002a29d422291890bd6078c2f4803905ee097438285e70bae1ca4271816d0faa09bc287855d11a21e5c0b4816b10961e0c23184690f3a0394a11402f94a6015c02e801514ea11148c485eb03c617a401c82f704ba1c142f385d70e52138446295350faa05a40b5870f005e143c282879700e613e442e885b1096233c980826f01ca508c5069572805f1c3c529805700ba005453a91892a6a05ac0b482f70e0a175c39484e10faa11142f581e30bd200e412e85e7005e01cc27c843310ba216c42588cf260209bc0729423141a02fe3ce88290f061e5c303840e805f294c02b80150bd217ac53a9189118a1c3c22285e7005e118c42588d104de2aea017c057086a14cc2c18a530e0a179c25d859d005e11e442d88cf04de30dc3bd926a805f1674180401594ea073c8c4802f048a091c322863714a60bdc02e825d0e0a179c05f89d1139a05b41bb826f11a2233c8f988050bea0c8c18f83e7029e005408381050ab9005600a942c817f175c39484e107e202fc49b93031276571c3ea8459112e1414426885f08c611e40728389074100be52985e7005e1384534812911920a12094c02f09c229a43398445139a274427384e514a60bdc02b87050bae1ca489588a902da0ddc4ac873906c2233c0b58805128e0c8c119814f02521eb43f0877f0f2a18141508210805f294c17b87050bae1ca40e7802f0fa9073e52985e7111e23240e79303050b05b4137c37706d9073e240813b86ee463a017ca7500ae175c39484450ce622a4301813b02da0fc405f93031276571c0178897086a1414426846301ca1ad4196416d8e1e303a09dc6730e52175c22288a90d26294c8c482f70e0a179c1bb836d0aba276c46888cf02d205ac8f98805260617d4191831f13a230241f3814f025218643d68209039e1dfa058c2331eb1017602b8a530e0a179c2eb872900ba0d9427080b1137626dc5718ba50cea07ac17b8375048205b414491192d2a09bc118816f027602d4092879d064623d43f28807100605a48f9912b0faa17d445883e90f061e5414c828485131fbc468910f090105be120837505ee07ac33a87050f221e740b7827f04de1fb44028f59063d0a16304821084ff04ec05a416f84820dd417b81eb0cea1c1447a89e102d602d20b6c4e1086a10bc22c413b86ea0244224846e8163179c02e836509c2015c5298705088a19cc1f8816d0b3604ec0f5877d051224ecae3802f112e00d405885830a66213442f846308f205bc25d848482df2b445ea8a0d05ee0a1444a850519cd04ee2f3805d06ca0fc4339844500ae294c382895712b61c3c568813b162905b60b68b0702de09fc2a78af715e21eaa13fc70911ae2c3c3108b13279a1db4100c0050e3505b6387820080bb294c2f3854f14ea0e1c1c2805d0b0205bc0f58201181e0dec0b6420183d619cc3be80bf186d05be5778b1512c22c1a02eca2514ea071c1c2838714a605bc607837b00b905be0f58289126e225c0b3884d10be080a02eca5303d629d40e3859b070a179c4ed877d0bfa27441f6805d200e3eec8d9904702de41c20b6d007040a4e440b3845082771ce409d88d1119e47cc425885b260611a4a6a847903d2024421980e523cd015e53a816d14a61c142eb8729088a2a0c27089e507e224fc459910904fe0f84072888f112e12fc218918910be54d44a084790122048c10084870a0614141ec87d505ee0be4b2489ed141a015c4cf44879506294c0b684e111660f84382844504fe12fc2189109112e217c23c83018a821634434420187e219a43be940b284608043ce8505060105b60b68a8289031c3c5f8416d94ea138452987050bae1ca4222893f116644241f0827f111e225c218859d2312217ca9a894108f20244091848110de1f242a085052de205b2242c7750b9d12060728841099511e627083f11282054427c446f89c2090417b8361103e21f42ae42b588da0ad4612446d8b0e019222fc121060503062c48715119e232443290ff225e46842038d4681170304045445b91ae31da22cc703248613e2228ca8314ea24dc55744158db2155a1c4cd2b10d50b8e38682e2870310640c040f381e61222188c3110a990dc61c0837081eb070c07a41fb83f64d6a1b8c70d0e660e94200891305c6451a1b5c77b053b531c45183a506d60dc414e83d1046e115c391429d8e4611042e4829c86e30dac45183a5079608dc228436b86d6531c972815b11460e94a658385038a53141e58c611ae10dae97294c7074a0c141b58cc507121c8a1b5c37106d60f0420a445782ba0d62228c7230882014c1e6444d82ba11e220fc69f0db508362d9805c803f007c1064001803e000209ac01f0269100600f853e8713007c1c443e3803e115a02ec01f00b90c4e00f83128787)) (q (ReplayFast.packedGroup 6 0xfd42308c5d00da32846c780e900ce33040c88cdf2d9a1f2c3dc856880db359c0368cff0bb6175c0318d97085e0fd422e803b03de352c0b68d850407114c6cd41ef845e019c66080e728fd07a60c68cde837736140b6c461013331740d18d8e80c7026467f882f0f72019c6608063194205b40dd856919bd05b604c8cff105a1f3403381dd198103de2ed85d90815018e04c8cff105a1f34b66809919fe209c3db88370fbe019c660806301ce03840748d4b18ba36144788d67061e363c0b6847f01ee349a0ddc0e1031631720b7c4a919050266417803b037602646c584f502de328204cc107104e00ec0338cc1008e01cc04c80d701f601ac092cd4b045e359a04cc1e91b0a058c083882f107600ec2ed85d9024a209c41b80671982011c03985d90876275410f806b01d6352c6b882391a76026469341e982c620dc08388310bb2175c07e84410042087c0f1c62b1b2d073e69d82211a4d06ee41387b700ce33040dd9365194106ee417803b02df019c66080470bba176c0ca818318ba337c04881090efd02fe21680be82db17742eb831903dd04962058d8280cf359c0338d8b00e617642eb8d97046610d43158881102a0d3a05fc5db0bae13d41fb4067817e05bc0b685dd0bb2049469d820f0fc21f8c0248067194200dc2ed946f19be04143c08091037631720dfc0e907ad06eea378cff194200dc0ae80732a3a00b40d6947d1afe05e46c280e908561e120bcc44126c105be2ee85d9024a34ec10787e9108a176c0b7416d8bba17640928d3b041e1fa442285db02da05be28085210822360a0b6c5dd0bb2049469d820f0fc601240338ca1006e176c6628cdf020a1e040488c5d025306746c741259ace05b467f8125025217046c7412980e617642eb8cab08420d3c6cb82d9102104960b68cff1ace019c650803700e617742ed85d90a0214846c1804b025235fc211840d107a210c4168813024a363c0c4819d068e337c62e812301221e02094c43f1b2e00dc0ae812902de210c06b881300420a5411a8d2682df14846c1804b00e604a421494aa82db05740b68e5d1acd05b607480e71b0a352c11b83588253176c2ec85010a42360c214840c824b176c2eb83f7020f10bc6cb4067817e019c0368cfe817f359c1198d9680cf4f846b3815d00e6311418780cf0a360d1c40787cf037606dc2cd80e900ce1532039c07319fe054c6b340b9812202c60ca8c5c8127025c03cc18319bd01ce6b3814f194201b60cc8d8e80cf11046c24057a8a6079a001c0e90005003e023822b0632334447880670f66003c6d84015802a280c02b405d824a14ec27d40578e1e017402b94cb17a601b45ea405d944a0174387807300f22d2c621407980ae01740398079070a2894529837b00ae0174039807903d602c48038093031256f2058c5e70666228a049c2cb074a0f2203cc1bf17a501ce5298a250cea017402b8a8300e60dec88788d10fde446411e8645047e0b4c514816721f901ce3878a53144a19d402e80570bce2a0c00a845d17aa310c5a8869900e630dc03c8c41161654cc3b840798e1e19d46218699047e07ac03c87ed0fea09aca3d82092d9501e6300870f09c221944b794c72aee235c0998407184214d428a40738e1e015c1b58bd480db0e4c02e8057002a532c5958699018e2a0c2f38c7b0e224a4c46888830726017402b801529962cac34c80c70cd2179c3108a6100da1af416584f11e2901b602b80152996188453080c70d1e179c25d844f2aed01763878a5300ae0054af08bd517a64aa456e857d0c420a7a02bca5300ae2a0c2f38c7b05ee01745899443140e19d41ba82410e1e310c39c857d0bfa253446888cf07de08cc3f788052d2a3d64191405d80ae005402e857906a6179c5418c7b15a2289455d86690e7215f401c88d10c4228043f7937100f225b202ec05706a62a0c2f38c7b002a11743878ad100ba30dc58389ed0071017651282f709c2179c0f5824100ba44ac430836102d201cc3f687ef1072201446892e7220e1dc40368323260a2c2c27a86a90c2e235ca4a8407184225bc28a407380ba44ac458824103d619a416680792d2a0e8c13f405d848207ac33482f7111e1fac401918f13d64b9cb4a8323141a189c314812502dd015e00a8a83018e1c3c12e85e718f611742eb872914a624bc4998ab9157619a41bb873925520e4c46788c9147a201489586990daa56ec223844902d215549978aa700ae251c0f1877f0f3202e471b405786ee19a439c88cf10b6234444191f309c2015c1a596470bea13d431380b1235603a413240578cd2077c18c828b09fa0b2ca9b40398cd21ce4467880511a21fbc17b81eb048215f44a696950646189c3148f58802b2a0c02e8015061a0e2c126870f00721114270805714a6179c182926102ce05e4a9a887b012648f434182191616310a00ac70f007200545ea89f70072294c270805d0e1e00545ea80932a6a059c462839307e21c142f384fd09f202fc424884b107223440399302817f0fc4339844508c6080c2ce81c71795024e1f887050bce21ec43c887d23e6216c469930309fa01ce18e836c807300545d294cb00b900be22384490efd005602b8a530e0a00542f4802f119200e4387939f17e100e601788c910b2211c02b80150bd6294c0f485e900720bdc02e825d0e0a179c222826f02da) (ReplayFast.packedGroup 6 0x204254809329363a543c6845d29c902260838f73012200d483990a902ae03240ad85231b3e012c213809312ba453c3c7879d0f6620c4a1180b504ba117409285c31de6567ca32955b20120c3c04493df2166179c816860b0c55049683990a902ae109c01a804b0126453c3d981071ee64d4c77994870a0242a4213804b006a41cc0ab92fe820f032407cc189215d03260b78f7320e63ef4092859b025248c485490af0192055407c8073290e3bcc0d48037093e11fc73e8ef72092041c29a90b304662fe20b7c125215e166c07c855f0d5a0eb42cc4129824a166c07c8fbd00e60574a3c81290ffe12a4a308523214200b4012907300963ef4779814d006e367c0d681a928fa50a4a15909f094a0ebc21185991dee46ec2519048825351e47b98fbd1d2a1ffc2bd8ef2824b04a485084a9025242840b790a901ee3ef407c80731cfa521c092416f9f7a41cc0a98129214201cca3c8f7303721f2c8eb84a9264a3a520b6c4a91d2904a683981290ffe3bcc7de814d00e606e43e78cdd216504a607c94872152109c7de804b00e6049677980371f7a42a40aa809323c5041e8398ef3006e42a407f90b304661e3c97f88312b3e564c6a285e70d6618ba07cc51f0e4503de21880ed89324292064c4270b3e428424c90b0817b126c850849f2162144408481370f7e20fc490909f216610a420483d52c5d0276076809d01aa02f47de80bf833a42ba05ec0b92662097414b8007017a41ca05cd3311b3e02e2058cd9f01d2039c06d90a520923a540589331017309d41418398816303a4852847f215d0266028956e812f3ef48398153006e1e443e7815d03ba3cfa049d073011b08cc8594081809639f425490a080db039406c806c80f316bc857407381d2036c036d0a5093e3a52033c199215d014e11c805280c711042e48caa8047019c660806d1942040c0118d8b00c635fc03c85d90102024a011c0790046320c04b8d8300ce33040368ca10bb6176424f8d930a22104442287c3114d008e0118c5d00ce33040368ca1020602340238072812f008c62e8067198201b46508103011a01e4023849b190601ce06c808f02dd008e0368ca100ce330403988450f86229c03c80631afe13b4014847b087a1014a5d868929be360c0bb8067198231142888d930b6a008c13b935a80e7018c6bf807929be360c6cb842901ed01b60318d7f00f210f4036816100e6317423d80f909da1014010802d28e62ef4a91407380e6018c6bf80791b2e10a4049cd8329b2363a039c093011a019c660804700e6025c3f080991a96038c3c788311b2e024c2ec85d70c550266036816100c635fc03c843d0bb203fc1ac8d710472073a04bc0930bb2175c45081e2812701b40b08079043e0d64092406d80f2018c6bf80671982362c0498d8f29b2360c213806d0332211467f87c302b207a2049c07900ce3304283850b1b2612646c1407980f2023601b80350132328203ccd85012e33fc07480631afe019c66080730bb601e46c985a103721f2c3e8883b1082338c05c40798162023404b80791b16024c2db828c812702c40468d851b1e366c0c6855f194202fc0f380791b1636140338cc10a02147404940bf80ce33043af859909521404049c0931b0502e66c1949b08ba131c6cb40b1811a36140338cc1190602c46508103020e023c62e81911b1d02c60c68d8e811b337c04b8cff00ce33040468d84812f018c6bf80791b1610fc6c280671982011c03985dd0bb6058c04b8cdf021204a462e803501ca02443c0877f0f3202c464180ef0042087c3c6842510a6594c6c140b180ce33040848106812f018c6bf80791b1610fc0338cc10162140465585c10b72364c28880968163019c66080631afe060c6508d850312024c04bcd8327ce526c343818526d5024e2ed85d90a5501e605f8cff1b0a025c65080671982024c08480788127361405f8cff012e32840498c83019202c40c180b919bd03260338cc10a0e03246c940b180ce330402385dd0bb60c943dd80b10f01024e6c280bf19fe025c6508093020e02c601a80b0820f037c0338cc1008e05ba049c0970126328204bc0671982011c01b8103020e364c0b680c91906037c0b7808f012e31740c28cde82df17742ed925282db041c6c980671982040c01b8431008e17742ed85d9114e05c43dd8d830f02363c0ce8c5d011e05ba083c0671982040c21885070b3a052a064c0671982142c2548d82817f36142d180e90862018c6bf8067198201cc0dc87cb107601b46c1949b08ba1f4a036c5db0bb2142c20640638bb6175c031806d1b1610b405f83f5194206ec031806d1b1602fc6508d8f033233fc0338cc1031a337c08485d90102360c24d84991906364c283933280db018c2ed85d702da3614220806d19fe058c2e4810707ea1174a6e854d1b1e4f340c4804480db05b46c2806d0b7a363a036cd671b1e176c2eb8063019231740f7845d07ea108c6c1816d1b0a01b465080671982040c10141ef81c205b46c28067198201b46508103007607bc2118d830407126c64183eb08e503260b68d85088200ec039819126fe11fc66f80c903de108c6c1849b0cae320a064c6a5188a039c06d8d4b19061b0424b80c883df019c660804700e63bdc1018d4a82db176c2eb806308560fd42308c5d1b1e05b40ce8cfe82db176c2eb80630856)))) (q (q (q (ReplayFast.packedGroup 6 0x167c7de90af01fa02249b1404980a6012c85480111de6000c79f85370a724d8a01dc053009642a401d90b10b3a429402484270191012602590a90076000c15d8f3f00223bcc0818145006e011c04980488077012c854803b0952428402590a900063cfc28580111de6051401b809307f5014e02590a900da428421380111de6014c0018f3f0206052a036c04b21520044029806d215e567ca4d845d08ee4294218938900063cfc0088ef30f7a229a036c0031e7e00449b18ef280a7000c79f80111de64d3402590a900063cfc28590a100220204acf404b80a601b47de804b0b36000c79f80111de60514b28406d838e014a033d42b0351015e0018f3f00224d34779405380ae000c79f80111de6014c21d90a1215e50d485990a500063cfc0088ef3028a00dc3df806700fe41ca033c0e901ca01b47de405380ae42940018f3f00223bcc081814500ce32ac28081370f7e36ec0018f3f00223bcc0a28037008e41cc90b8053000e03ac117914f086642ca033c057214a3ef4074806680af000c79f80111de6051402b8f7300e601e40da81a908fe027432b8e9480f3000c79f844100223bcc7de80630a02040c0a281370f82204c0b180fd0042087c1a7907280e7015c00881ad088203f40b18021043e000c79f80111de6051483994932869015e07c80570a02000c79f80111de6040c0a281370f721f2c7de80732d9e38fa039c191215d015e02b80631f7a01cc033c0031e7e00440508ef280af42bc0c88e3f2162062402b90a129b2427c0c88e3f1f7a03840bc90b320e6004477980031e7e011c2178233012d015e7de80031e7e004477981030a2250243dc87cb2d9d015623b80bc80931e143dc83248023019c008403b886202d2008cfbd009200ec0088f73215e068c71f8055215248c40018f3f00ae142c24c90a080af038400182b91e7d0156070800328b23cfa01dc04900f242bc7de808d02c2000c79f8147008e01542a687490842427c859803b2bb641ca02acfbd00063cfc0c68f730092058402a90a1028e14040ac87bb0f7e068c8e7883f1c7e024432c87c708ba153c2c091352b1a02b2024cfbd00063cfc85880490b3616842cf90a5215e42a4220818d02c215347b98501266605640d18e950f7638fc8e7865908ba11f49e6804480933ef485780031e7e06347b981a31c7e0384a2c4011831a42ba001c01113e2015c0018a7a8023015c001801100923ef438e870d27c229ec779804b28960414a378f7280af00440248fbd00ae027c8584003802201247de80572162000c04fc5a10b3e429485790a902ba05e2001c01100923ef400190a902ba02c48988c490a9a35ac22090a1214a03a404f40b1800642a40248fbd009602c435593e11de605340dc87cd0f5e4e4c0248fbd1de60534355843b0022367c0168101022e046408e812705fe0ccc90b40b1a14201247de804b013f01247de86ab27c23bcc0a681b90f9e42cc35593e11de63374839404b81d2012c852400380923ef40aa853300ae42c4076959f215e020485084270a06027c434886f10762104207840907aa4d5400190a48103440438d40118162427c00890a500ae42c40248fbd010242a42cf80e90a0210b40bf4011810242a40248fbd02aa140402b90b10b3e02c484f842d0a8221b43e780112142126c4448e948163015c0408268802301247de80812152055402b90b10b3e1404213854110d221ac41d91cf1242102484f83d5002202c4852843d07fa3ef422e847b1e6a38fa058c501010242a421380491f7a055402b90b10b3e1504434883b081e21bc420800381d2000c2658625216502b6490909e811b03840588e3e8103367c28d815d00923ef402b90b101021684852844120e6045429090a1019e42cc056904908ae03fc6b893dd047240b490b860b1499020603280491f7a0204779814d00ae02342e98521214242942cd8501084a01247de8057216206fc3e987cb08ba20eca5a9497213e0f54aa04081811a015c02480810ba502364f885bd215d012e07380e101b6412471f8e95099e02e2024c0670096012402b80bf011a03e47b9408da1523bcc28090a5086242c42ce8105236209a4acf4049809642a485781991de605440ce81d31c7e03e47b980bf0a0241cc04684cd201201244d48421087a567c4384049a0e642a411a8239205a001c859804901c610d48da40eda5624f82064c49b214102fe0e393cb0232331402b90b1119a58a463b4089ab3e05dc23b8d4529361302025c1c7009501b60ce8e3e809702fc0408ef300da1484850804b1c7e00d407c8f730112429422089a9043e41cc0a784cd201208e400390b301c610a48a9408980da14848508e3f01023bcc212804b01ca00d483980931fe502066cf811480db4f2c0ad8057216204640868ef300da02040778cd5075e0bd463b40819c7e3a54a488e3f1d2a036473e87a7010241ca036c11900ae01b48584081806e053c049879108421532036ccc5119a06742b38c7680af03240ad852320e6041c7b9806d0b72147c3ff8ef3029e5294850804b28ee429404980811c7e0674a2a805681030504661909e80db0204044806d1c7d037e06f80ec816b127c8524081810238fc044c0bf0191020683990a902ae03240ad80892142149c07b9481290e040477980b50102024c3c940b5806a41cc85481572b3e) (ReplayFast.packedGroup 6 0x27e32a82c4813708d4195409381760e3a046c3072b9d021612482910c9a076202ac0a51e865a4c0184045ad862ae201dc2bf1575003e3bc800e802b521c97a81a8801f005400780650056478200ac2e10d4e0eaca7c802b0652578c09686cd0e460fcc64b8016801f1c3c14e86a3012601141948f4901260114194800f0b3653e401586a3002a487c35085ef299a1b34b0d81a12286590421c849b000a32ac2a6826102c21264ad5845b09563b1c8488e891cb9005600a8093008a0a74387800f29f21a8c55d969914ca0dcc4578243103a206c8d691f30fde227c471803b155a20141b9859b00aa1c4c3ae87b10b063f1c26e84552b55015638282f7122e2c3433a81eb2d76508201dc76b13f10056049808d29f2011404d829d0652003c1b9803b002a09cc04240158e0253e4022809b053a0ca400783730d460d9439c88d10fde01545e78add002a17f411f82cd17860f9405785d480ab53e4022809b001e0dcc3808739119e023439286a32a060bdc1c181a700aa2a4201dc70101360ca43518739119244ac01d836506be289201dc3290b9600ec068408da9f2011400783730b3600ac35185ef299a1b34b0d81a10a6612ec24c95ab08b60232049d4f900561a8c359829d0e1e024c04f86a12782456ca6686cd2c361aac0d096410df6199c29984bb144e02b451483770e72234446791f310b602c44b28b3308962af2058ca2906ee0bdc0588b45158a2cc427f894c8163047c0cb80090a5e160cad540ad96862d4459b8b2f13be162438a8512812753e41948093073a02c41c980ac816300ac341915b0d461c3c58f8b2116362c7437e91572bea2c5a056c097053a28a41bb8008813f0a745148329144e1c3c51d8377001253e451a94f901360ca4513829d14521a8c04f40a98bae1c0417b872b09be1f5409d409f8bae1c041b98a3d146e283c34d87130482254c42b93cf04a6110c518858309ba56aa04bc70f1475024e1c98074811b026c13240898d4a02a2022c393001f1de414e94f906524714015870f07a60724b6987232c3601040d0800f09160592007c3d3092632ac366800f03124814022400f89260f4c65586cd00ea0a5caec800f09363d0c24f942b036205cc298400f89260dbc1e98cab2c365b4c3668075001e06140ca808906660d04a3b85210981003e956808d001e05cc0c190711d2638f479d82ab1ee1003e1db8e0f040a08ec19d90471de241c471e8f3b200e053c131800e811b023406e8e2a811b39fc0718dfe8113401c7789071099a3dc2042c03b14ad01fe063808480bb1c1c02e401f8dde007a03cc1c7096501d61e58003079901ce1e1872280db138415e405f8e320442015c779053a00ac1da832905da1de43878165001100ae3bc8003079a0bbc17382f127821c8ca61815d000a27542f7802a80af0054557405385fe19342fb4003878e4b2c039805f07760f041b483c70006014c16f805a80a701d40e3806500da01cc02f82dd01f6070c01083bb07820da4a6183c70006014c0b282ed00f2015c03f819d011101fe1b480c302ca01ec04e807f2d320ddc38087db14b2105c34e40798686530c199898904fa448421b957680eb01b4039805f07760f041b494c3078e000c0c48747011a0592036c07303860eec1e0805f05ba0da41a186f129860f1c0018d4f0262044c036830880e70eec02f914680db0b7c0b2405f82b60f0407d83bb00be01b448392d3279608e49b9802100e60bccb08898880e7056c07d83c100da4b4c11c802108420eec96e93730332065418783c7056239f472890951bde43cc75580350466045406c899d21d501b602f83c7078201e202fc2df07820eec1e3805f120e4b4c17e92dd03b609c413e833d033226246f7807480bf0bb416f809300e60f1c1e080030e1e01b41dd82cb04ba017c0618097013b294c53383771575025e02f807f2d321a5c1bb870100ee1f6c46888c914b2220c87f963314aa58349ce91a10b0e296a049c1c700c9017e83a90bb1eea06640ce8ef51c8224a418b95b50f661e7c02f409187861c7a039c3c70782000c03683bb0306062496e8073011b0b7c044d0bb01120202042c68f00a2021494240899e0e0c5c84a408194a601fe51f839f144d01e6001870f00da0592039c3c70782000c387806d03064b740b2406d82b60f0407d83bb04ae56f4a62950b060a331419e82371ae256c4b08821c80af3bd483a900b099a3dd2029c3c1078e0e548bc846480930f7460d403b8d46012452c858514ba00ec02982ed0ef21a0c8ad8a6106e61bfc53395f50e262954b2f915714b60e74aec83ce809300ec029877900924854032403b947e284c02b8a590d4619e4533803b00ca15fc52a877d29f2297a02bc73502ca1de40048055800a1c8a029c3930ef20022024c73502ca1de43518a672bea03049348a54807703049cd4011894203ca004c009000602347de4003809642a40018f3f00220aec28590a102da012c85480031e7e004428590a10576037c00440118012012c0018f3f00223bcc0a29363215e567c0c4819d1ee638fc07280d9214a015474a4009809642a40018f3f00223bcc081805300763a540049231215e015c29a819d1c7e24f4192400980763a5402590a900063cfc0088ef3009201b400490a080db00ec029859b009642a40018f3f00223bcc24c90b10576)) (q (ReplayFast.packedGroup 6 0x97402983b5077a00240a98037062a08ac1a3880b101a1ee43ec81ed00264e3c4b18eb4806f3c8473b8ed701b60282014c3bd004a52f473e825d00a60ed40048003121a0cec9f08cad0052054c01f8e771dae036c01b831702564544b4884210a7201bc0ae9014807f0c541a3880d0f5e1f6405c40299f2a3e6c765839b05b64c72012c90d05da0bac16f825d00a60ed41de8009075a0e7400182cb007e02bca1580d50052009405393d905261a242018c4f00ce04c4a918087028627c49c080b11e323e547ec83f9008e08ac68d915281631abc058831504560d1cb48880d03ee34ac0fe40b19e424e147b3403fa7c20cec0588153007e32b41a3880d0f5e1f6405c8ed712523d9a05cc1ed263a004ca1b8ed881633b2c7b284cd1f2902be04e80af062a08ac0748a43149e289c51f8697048602c478c8f65029204241a640b18456054c1a3880d0fb207c498e968b0fe60a8a057cf951e4239dc0d58f6680a70ef40018fb90192014c71d80af1d22036c0db87cb23ae16ac7b78191212902be159942a80a702bc1de80031f7203240708d7d076a00248a587cd239e02c412e80b91e720e9402d80cf0606244c291811500a502e61de80031f7203840508b251dd604147b740af877a000c7dc80c901c202bc1da800903821f348e780b104ba099c80080d9074a02e40778105831a425206cc3bd076a00240018fb901c203240e087cd239e02c4133900104ba02bc6be83a501b227c4958810481df4b7408281ff01de06a206cc15d02e64b7408281ff01b203be0d985711c1d03266be815506623c5c0b9908e8163508c0598f6f011e52f4748409f847202c203aca6714a62894380800680e3158c1a182010ac1018e9b8960e80a74de484c404b856a2ae2020c2810191001e1bc850c800b1c8c029830f000a001c025829d00b5001e007804100ca0a0406480b7000e03e403180e70f5203ca031c0070e46001402080b700a6019401dc281019203e418780f3017e031c07b85752532018c0d7400780821c8c2a3854500de014c079870700e202dc002830f00ca0f4c1b781f9000e12ec25f80e7018e462c3478d1700ea1984253400781c603cc14080c9016e1a5c00380e7018e0a2c68b81df06160d8c31080ea800f11741f894dd2b1a4312002c053008200ec3918005072603e400780e500ca0e7414080c9016e599400388db022220641d3814080eb193c68b84b5294a106a038c3ab0075010639185490a96010403796170726010602085d713fe038a020c29d01da1c8c2a180f901e6137c14080c90e2a00ec1ce83ab0d56025c074805b05d100ee14e80ed008200ec029c6ab01d100ee14080c90e4601d4002833f28de547408c803b02ba0cf410480f90e2a0dcc00782f7031e025c10d8213028e038c02982ff023601c401080ef013d051e075828101921c5405b87270bae1c148ba889b117203ca01dc5832c5200ea09dc4df027505160d380f2828322c4076413b8e4e1c549339664825b0e4450480a3883a4aec200800f00ca028c5318a9914fe0ad4b2f88b70e26236c558841f016a28e2051d2bb00ca1004096809baae24dcc17e8391013600b48a380a328c20f0c13c81c501fe0f22096d2bb083a0e74056c69700ca0bf41c88051015a272cb2e88db14ae29f41ae925d142902b63a68a790dfe04b419380ac827321fc46a82c8825b0cbcb3940a58e62244c052407f87ca2262028c59b0ce21bf43a6824b03be0c0c090800f00a24e6cb2388cf1192216c87f95710a6613ec26e86d909c2033c3988a990c4202b445640518bce01440078a7e80a301441ce807e80a31a5c1c8890704960bf419e81d1228604b453480510d1e031c33886fd0496077c39b94c911a60f943c49511091a55c453c84bb027104b625f85ed11a2234c44187892ae258cc29982cb259a16b203fc6970b361bf41c88913025a01fc534894f022e1f6c53c841d2ae20c445fb407f849607cc33886fd0722241c489813b00de01fc2ba873706ce29e209dc391120e092c0f98051018e1d348c5808b1a2e198406784eb09de0f7c62b82d12cfe12ec060412d93e629ec1b8824b0722450c096841d14f2272c46d878725262eac0308a1c826f1a5c25f922b071904b617e8a090681022e347928f011600c2094c55b2481049e34288db06ee18fc8d4910c824b1b7436c88aa800f0ed41dc8006823f077c125411da2f61e1c164411b80e20f4208bc621169a45b42f64113919243fc4688883113e47cc28086970cd6459c46b8a610c424e8c306860f2a2e1aec4908299270e2462016c02d004a04fc08d403b8e1e00ea088c70f044d04363878286820f1c3cb4c41058e1e075a081c70f2cd901f6387807c82031c3c7e340fd8e1e24aa07dc70f124d03e63878a8e81ef1c3c54d40f38e1e2a02076c70f14c903ae3878ab281d31c3c52840e78e1e29ca072c70f1445038e3878aac813b1c3c04e40df94b2209452b40dd8462500206cd1550351034617b872511ba236c45d87870c6503263878aba8187218c432917b11ba224c31e801a818323843c495790b4902feb3288e10e2a161c25840bd8e261dc44c088ac81771884884888d009d02e679c8fb928b23dba02ac3852bc24ba4ade916104ae198c12c817500aa00c420c84b8816b0bf41d5954a816309ec50240ad88b62a5a052c41d05c5) (ReplayFast.packedGroup 6 0x2561e483b303fd00ee18386f7006644442ca84d9030100560348041001e1a5c015806501f2006c46d88191162039446e80f3002a1ea407180e700760252005c02b001e0014041830f00661cc419f833d01e64f8402483330e16093c23a800a8107020c19a8033000a0eac1df8097014e03e4aeb80e700d20d4c036807d005601940078033008203cc04d80e3015e1c4c0758095099218741ed9540815f003c37b86eb0dbe236c40c81370672160c0b38312814f00ac032800f0dd601a417b83530066010438a8589007a075403e81672b3a04dc073408380d20bdc1a98033008203cc002800f00560eac1df8065012e020c03e80a701f21c542c487a903aa039c0b3959c814f00ac032800f006603cc12780e30136575c073409b897e02ec053400b80ca00cc3988281008203e4226800b0f5215d4073408380d20104036864301f101b60348041007a1c4c0534069806656fc076403381ee01040158101010603cc01580650082003c01980bf01f100ce0768033014e001402086010e26468404d806d07560ee407482fd132100ce28084e101da00ac0328041001e1a5c07e80fb015e0e7419d83ab2cfe00cc152809711be21f40b5816904861fdc44f8557088e187c075871300da03a406084c3098a01a498f95c30d6e082c3d282a680d301a4a4b82a9107a082c3c040af81da026c053c8d701d5026e015806500821c4c8d0806d013603a2036c2f700d9020e04180e7008200ac0808065001e03dca6388a329960dc409993df01ca03a407980a701f2235c07580bd26ba038a053c7150a6a030c28b4083808200ac0808065001e1a5c07b8445033e220cb1982cb010603b4a6580f302061d2c30a81e48107010444193ab0d2e58cc118866d097e212c23384450e4e029c04b937101d61764b108082814f1114393839f04860494615402b8ef60012008c02b0021003e007801081430ca400840018002004204fc1350021024615b8010811f1acc28c408989220042043c48b002101ee12d801080f3066c00840738d663512037d5d10021019eb09801080a70f14008404b914a0042023c779002101163528010807f19f400840398e02034201bc6d1007100d64ee822c8053161c955811d1192236c8c484150ea900460088a7e804b117c98a4011804a02dc37f801125b2250c949837714422aac5de8a4e80230a0455c8025016e232489580110e2a1c4c5468ab10146293c2e5888b1471004646490ff119e21941408ab90022009405b965f0dbe2a6451c802923422ac487b88d7080e44bc546402985020044012859b016e1bfc2c18045083a13a4527962906ee0bdc0b3850d00262882012ca6305022ae448f89230022166c01280b729960dc45108a4f0cf2443c1bd88d1119e232446991f30fde216c87f878923422ac42bb8a390d3e08fc3aa826d0db2228c02e93df004e2aac2fe83ef25ce037488c402582fa012a008c06506d6298c3bd8011149e0bdc05b8377038e0034546828115721cfc1ce82cf2566009451040278e164d6ca9286490c2d009605b872505ee009446788c9034e44ac55885cb26e228e2012c0b70e020ddc92b40158e2a0b52009c3ab07260b7c042818507910046b37800300f100362a189f080070eb41da83bd073a000c0048013001a0e940088a09290e016c04e82eb05da09ec00a81a91bfa021c0ae816713e201940028025021a315c43b402593e2157c2ba84db02bd00461d2801304720ed41de80090022016c175807280230e941da83bd00120eb4008801f0146001200fca2503960102008c70d002608e41de82eb012100360128013003e09ec12e8003077a014c23880110536003471082231ce1003613d825d03ba1f2c00682c71c090046009801f04fa09ec1de8027005203843578c75002100a61de8013003e09ec00180271a3609c413e8d1f07323f62013d4bd004a004c00f827b04ba014c1de8003004e38847b28109284647044b14027804e4e1470b402783ba00363e691cf0f961ee4059800d12c50096009801f04f6097400183bd00a611c478c8e1301c206dc3e691cf016650940478f0d297a397a00fc3bd003e33641d580130472009472f80f105e60354044802708d500961de8003003e3c640128e1300a611c46e9401f8026007c8a183bd29ed007e029801f044a08cc1de9038803f007c1d58003077a014c238801304720ed4004802905e6035c0ee87cf101e00d41a34029803e0eac0128003077a014c238802905361cb41da83bd001200d61d2807c80530bc40098053077a52f40148347061e51440ff40299016203c3dc87cf0ad2452c70b401f8756009400183bd00a611c400982391a3e00a407894bd05e63d94084801f006a19f40444035a3660c3c1a6402980060ef4029801f00060ef401480471fce000c1de8fd91c420a6c01a80530866454a014c013047203fc01582f2804b0eac009802b013d007e1198fe680270ef400983b500120e94969805a80270e9412e8053076a0ef400480030052007c78c8f9502920c541158347101620343dc87d903da004c4b1401f80520094a5e82ed04ba014c1da83bd00120eb40018153006e043c486818b0262548ca9e807b1cc20634043801f03821f343e791cf101e00fc18a9456807f39dcb838e28803f166c34095fb00164e0424c801f0a5900de0148025297a))) (q (q (ReplayFast.packedGroup 6 0x59c0038a13145200cc0168031080e1064055861306aa08242b1403391a21fbc38980030c920114089848f03c2297a018ca29047e0d4401684070c260a6488c8a5f007e1a1cb198a54805b12e47a184ae800f000c38082f72676001c507402b94b200f4517400b80ca00a400180050e020074000805b0e76232487f91a1002e115439885830d36006c38985d90d62002c1a886670056296450b82f704a6001c26e962a805701940018005003a00a4000805b0d361c0439d88c921fe006c8d08017001611542c188d1113e1c4c274802a8017115400187010e76232487f91a10b0644ac11e825104aa010c0b3800b14b20e0400187010e76232487f91a10b06115412882550086460c1ce94e9055a13a422a8531030e56ac1e4401780ca00a400180050e020074000805b0e76232487f91a123060e742c188d1113e233c389869b0bb2008c3a6872514b6286462b82f7267619e412088bb1462191c26e86b1088600ac1288255005a005c257402d880e1064309831b006208241a2401789761a6c389802b0006001438080650a5253a4298853302ba0ab41d48017036a120c1e4402b8d6200ac29484b90a6212bc0ae95a9002e084c09e402b8d62101c2098613041204f2000c0290e261a6c2ec8023003a000c002870100ca1d343928001021a296c17b933b27b628c41ce82df04921cec46888cf1192227c45d90ff09ba46842c18c570d624b3c16080d30412084c10b8613080e14a4298815d027e005c1f1400180521c4c00e8003000a1c0400091a10fba236c008878724824aac949837306ee297c19b8a54800300a438985d9003a001403280030b06162422a802b000244442b6866b14b21374129402b80ca11542c1873100521c4c34d85d900060014380872502ce00ac1bb82f726764f6c39d839d11a2233c4648883117644ac26e836105ea574c11e80871c3a0b2c16f9633145500ae1c980650b1200a400e8003000a1c0452c91132bae57640c88a55248234f4468839d1096220c03d80030cee01942c1869b097e58cc08b82cb14be132468b808e8053008c00e8003000a1c040328a9714c20bdc0148589151644440b380071826287c0098a3680530074002800314c2049c1578023152e1c040148a1f049200ac38a8a8b00264442015c0030fba0222014c003000a1c0400e8a6100462a5c01487dd001d00a6001870105ee001c0b3871522222a2a011c01d0006001438080650e9a11b4882802300b61cec08e81391192221c44d88db0fe220248c489cb234245cc01493711182298450f835b0cf209b4016802b155100b617b88d123e61c0422581eb0bfa4b9c0c993ee8057019400180050e024414236801d0046016c08e88db2342272c014937115160e74443800f0e16081c3908573011a29bc29985470a8a4d742d481b5012900a600180291826583a011c065000a0074236802b00061c040118737119243fc4e591a1220a00b460983930012011c1038063055e4aa4537402d80061c040118737119243fc8d09105005100ae001870100461cdc46490ff234244141bb8029ac1a2962011c0030e02441431886350ce219dc335802906ee296452f809f14a90076a6595bf000a01940018385004628641d294c5221e28c4464869f21fe006c54280550b06235c00e402388da000cade81670196003a00ed1a1146e0794b46400580460014adf8a46800b008c0028a270d3e00741b9800308da532c9838a1102ce21d2011c0050e9a02040328019001e000c3ed8327096e2912002c01d00462934002801d06e65312011c01d00ca000c01188db22f61e1c015805b04924aa452092410bda1b4c525961d0d120ffc523402b803a0dcc00183970cce4e6c52140238d3600741b980652342006c2368a45148e4444a62801300b500760328003003a008c525922111a2232444f888321fe00ac523800f26e22934310804f2342183425d8583080e0b5a015c00300ca008c5259221119243fc37e801d08da44148d08a4511162932011c065003a000c048870b0d2e4dc45268713004628fca6580931422215c523402380ca00749b88a4d0e26000c04886970046284442b8a47048219ac572873d117a23245228583225613a4127954d2c51008e00e83ab03f21a241be82df0726387407a92d0803b000c513800f0cd609cc51f802b1496008c52084bf003a532c508402b800619ac1398a3f0d3e1bf4910862d11a2291444194cb142219bc31084b68047000c513800f0cd609cc51f86872996228c9ef935a8033000c38086ff148500560018725156a2a440d38a8280170bdc03e8360800b56dc02d400380821c9c034800306e6003c015839100ca03a417b800501f21c54b32803d11ba025c9b8814501d50016001839101d200cc00283b9005a0dcc0368097011a016400c40038066002c07480a505fa0d041048041083a03e438a914701e61cc406784ef120e01a4007802b0756000c03280970b121ea445f80e70116040a005c06906a60104187800b073a041c00a835700fa004c16f80850792067475b83171ed9005602080690056019400782f70046005407c80f30e0e04ea00ac04100d2002c015800f073a0d4c083808d006600b488885952bae5764358817b03020f241f183b105ca01ca005c30f00661cc4041800500160c1c00a803b00be15142a380492bb2) (ReplayFast.packedGroup 5 0x216c181812115064c544aa400b8502000400980b5147a0dc417e870d00ca000c5de8a25003e19e40088a9d0e6210741a48a911506002c26e85350dfe23444678f050fde216c090968524120f940ef848f00dd00460098371050200045de801f144a02d451e860100ca000c4b79319027223243f8824b2312077c54188c5091e29d40088078802700041408013156a235c1408001150601945488015153a015c0018013156a116c529929b14ea1a1c380800f23ea01fc03b401580020a040098ab511ae0a0400080152b7e299a00ac003001e0a040008a5306ee1c04b5588c92256005451288b1073a2a440098ab5126608546748017004e2abc01b80a8802f00041408a82802b000c00782810002294c1bb87012d56233c42d828100022a440018a530e020194541968507ca1324a888aaf24aa29d2009c2810002006c04e8a67002e000c5298701001e5aac464912b002a007488881672b76004c51e401d8502000452980170036027400a800314ce0bdcad28074802b000c00787012d56233c140800114ce0bdc3008014803756fc00bc00f00ca000c0008281153a17645298701125e24cc33580771192462400b84e30e2e06f4449940504a6042a00bc001050201940018a9d14a601dc467885b11a2220c42588c90d2a1c0400b8621155e1c2c39085331506138427c83e529de4f9453a8a252c6612fc12f40178502000454880650006294c54e8077125e23444418933119e216c34a866b0e0204a48b786b914ea130c2628a8300ae1384385868700ba46d400b8a67034a0bea00bc077119e216c270805d0cd61a5446888830d721314261870122de23248c48805113e0c844a3812303be08a42ff806b0f0a0f9442284f90b3a440c223802f081207343084007800629641bb8a44800b015c54e4001800a000420e80650006003c00d88250d2e001c1c880a5003a2a245de8017142d007602880028037001c00080650006006c1bc8a15177a014453e401b800a006c20e800080370194001800f15ca29da00bd6a300c1002e001853d0141001e032800100060dc400780df0002028c001400580020dc4001800f025a5a8c05640018006001400e80230002001c52d8c1326e228c2003c001003a00140328007001e000c57288d714b2304c9b88a2e800f000400e8003000a1c04032837300fa0ddc0038a5500161f6caeb8a588017031ca88801100960cdc19993e700cd001e39880032482232487f845511ae2964b32801b00a61a7c5144001803a000402d80290e261a6c00180050e02019439d88d111921fbc44f888321fe46848c1801b0b060e7400b873108aa002c01584e92222)) (q (ReplayFast.packedGroup 3 0x1a5c0048a7714ae1c542718039242500260008003041a160c007877b24fe1b8c2568713000e29641ce839f1bde2a2c0048071043628ba008c00314a6290c52286e3148d0036006800080170134000c28100022a0c140800100260dc45338011155e2ef45128241000619e40058ab50bb21bfc9cd88d1119e216c00a8a9d09c2003c34a86c514ea1a1c1bf81fb07220c0c1258907025e04840fa802109fa134c06283e501310056001806500020a040098011155e2ef451286792736233c42d86ff083a0094548401180060004140800b156a004c0078621023e591a005c2810002004c032800300162abc37e9293119e) (q (ReplayFast.packedGroup 2 0x27fc000400380020dac00089f3001a002c001800f0cd6004400280130012001a009c003152a296c53c8a850bae0a3a003c0190002000c007877b0b36004c0038a89120629dcb5580350ba229aa009c69700061c5437184e32426295c0668a7c8013160c00c8003001e00240868a850e2a1732004c003001e) (ReplayFast.packedGroup 0 0x85930006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29313 : (runProg 6 (evenMask 217) (s29313,get4 s29313 0) p29313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h64 h78 h79 h91 h96 h103 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29313 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R (R Z7521 u64 64) u92 92),(R u1 Z4 1)⟩,⟨Z913,Z4707,Z913,Z913⟩,⟨(R Z1762 u106 106),(R Z5769 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,Z6725,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z169 68),Z3750,(R Z7713 u92 92),(R u68 Z169 68)⟩,⟨Z1117,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1117,Z1117⟩,⟨Z1966,Z6054,Z1966,Z1966⟩,⟨(R u117 Z2782 117),Z6974,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z387,(R (R Z4086 u15 15) u79 79),Z387,Z387⟩,⟨(R u121 Z1270 121),Z5173,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6310,Z2189,Z2189⟩,⟨(R u57 Z2953 57),(R Z7163 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4290,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1527 96),Z5395,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2395 u106 106),Z6538,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3319,(R (R Z7393 u46 46) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3596,(R Z7577 u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R (R Z4917 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨Z2667,(R Z6792 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z207 65),Z3793,(R Z7753 u64 64),(R u65 Z207 65)⟩,⟨Z1147,(R (R Z5037 u15 15) u79 79),Z1147,Z1147⟩,⟨(R u103 Z2013 103),Z6129,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2833 117),(R Z7020 u116 116),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z440,(R (R Z4106 u15 15) u79 79),Z440,Z440⟩,⟨Z1311,Z5207,Z1311,Z1311⟩,⟨Z2224,Z6350,Z2224,Z2224⟩,⟨(R u124 (R (R (R Z3102 u92 92) u116 116) u123 123) 124),(R Z7214 u64 64),(R u124 (R (R (R Z3102 u92 92) u116 116) u123 123) 124),(R u124 (R (R (R Z3102 u92 92) u116 116) u123 123) 124)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4474 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5526,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2463,Z6580,Z2463,Z2463⟩,⟨Z3378,Z7426,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,(R Z7640 u92 92),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4940 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),Z5868,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2731 53),(R Z6855 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z264,Z3854,(R Z7802 u64 64),Z264⟩,⟨Z1177,Z5068,Z1177,Z1177⟩,⟨Z2046,Z6193,Z2046,Z2046⟩,⟨Z2901,Z7072,Z2901,Z2901⟩⟩,⟨⟨(R Z541 u79 79),Z4142,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z5298,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨(R Z2267 u60 60),Z6426,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3200,Z7262,Z3200,Z3200⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4566 u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1646 96),Z5564,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2493,(R Z6638 u46 46),Z2493,Z2493⟩,⟨Z3428,Z7461,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3716,(R Z7678 u46 46),(R u4 Z152 4)⟩,⟨Z1087,(R (R Z4974 u15 15) u79 79),Z1087,Z1087⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨(R u117 Z2750 117),Z6920,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3885,(R (R Z7839 u46 46) u64 64),(R u4 Z345 4)⟩,⟨Z1212,Z5136,Z1212,Z1212⟩,⟨(R u57 Z2089 57),Z6256,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2928 57),(R Z7117 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4206,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1472,Z5354,Z1472,Z1472⟩,⟨Z2334,(R Z6490 u64 64),Z2334,Z2334⟩,⟨(R Z3258 u123 123),(R Z7303 u46 46),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z869,Z4634,Z869,Z869⟩,⟨(R u65 Z1700 65),Z5687,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6680,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,(R (R Z7484 u46 46) u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3570,(R Z7530 u64 64),(R u1 Z10 1)⟩,⟨Z917,Z4720,Z917,Z917⟩,⟨(R Z1787 u39 39),(R Z5782 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2622,Z6738,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z173 68),Z3761,(R (R Z7721 u92 92) u116 116),(R u68 Z173 68)⟩,⟨Z1122,(R (R Z5023 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1971,Z6078,Z1971,Z1971⟩,⟨(R u117 Z2786 117),Z6979,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4092 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5179,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2197,Z6326,Z2197,Z2197⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7172 u64 64) u116 116),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4305,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1532 78),Z5401,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2407,Z6548,Z2407,Z2407⟩,⟨Z3337,(R Z7400 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R (R Z7587 u64 64) u92 92),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R (R Z4923 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),Z5826,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2679,(R Z6805 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z214 65),Z3801,(R Z7762 u64 64),(R u65 Z214 65)⟩,⟨Z1155,(R (R Z5042 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u103 Z2021 103),Z6142,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7032 u46 46) u116 116),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4114 u15 15) u79 79),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1335 u92 92),Z5233,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R Z2236 u123 123),Z6362,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7235,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4490,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u96 Z1583 96),(R Z5544 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6592,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3386,(R Z7430 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3674,(R Z7651 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4945 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1891 53),Z5954,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2737 117),(R Z6874 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z277,Z3873,(R Z7812 u46 46),Z277⟩,⟨Z1181,(R Z5078 u106 106),Z1181,Z1181⟩,⟨(R Z2053 u39 39),Z6210,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2908 u116 116),(R Z7080 u116 116),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u4 Z554 4),Z4160,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1416 u27 27) u32 32) u60 60),Z5305,(R (R (R Z1416 u27 27) u32 32) u60 60),(R (R (R Z1416 u27 27) u32 32) u60 60)⟩,⟨(R u124 Z2285 124),(R Z6450 u92 92),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3208,Z7275,Z3208,Z3208⟩⟩,⟨⟨(R u96 Z803 96),(R Z4576 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 (R Z1653 u92 92) 96),Z5570,(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2498,(R Z6650 u64 64),Z2498,Z2498⟩,⟨Z3446,(R Z7466 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,(R Z7686 u64 64),(R u4 Z157 4)⟩,⟨Z1098,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1098,Z1098⟩,⟨(R Z1949 u46 46),Z6010,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2754 53),Z6940,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4050 u15 15) u79 79),(R (R Z7844 u46 46) u116 116),(R u4 Z352 4)⟩,⟨(R u96 Z1219 96),(R Z5150 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2121 121),Z6272,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),(R (R Z7126 u92 92) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z618,Z4238,Z618,Z618⟩,⟨Z1495,Z5361,Z1495,Z1495⟩,⟨Z2345,(R Z6494 u92 92),Z2345,Z2345⟩,⟨(R u124 (R u96 Z3297 96) 124),(R Z7339 u46 46),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨Z879,Z4668,Z879,Z879⟩,⟨Z1720,Z5696,Z1720,Z1720⟩,⟨Z2573,(R (R Z6696 u46 46) u116 116),Z2573,Z2573⟩,⟨Z3506,(R Z7500 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,(R Z7551 u64 64),(R u1 Z14 1)⟩,⟨(R Z942 u27 27),(R (R Z4905 u15 15) u79 79),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1791 u39 39),Z5790,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2636,Z6761,Z2636,Z2636⟩⟩,⟨⟨(R u1 Z180 1),Z3776,(R (R Z7727 u46 46) u92 92),(R u1 Z180 1)⟩,⟨Z1126,(R (R Z5028 u15 15) u79 79),Z1126,Z1126⟩,⟨Z1975,Z6090,Z1975,Z1975⟩,⟨Z2805,(R (R Z6991 u64 64) u92 92),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4096 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1289,Z5188,Z1289,Z1289⟩,⟨Z2207,(R Z6334 u46 46),Z2207,Z2207⟩,⟨(R u121 Z2981 121),(R Z7191 u92 92),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4381 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5408,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u103 Z2432 103),(R Z6554 u46 46),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3353,Z7408,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7607,(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R (R Z4929 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),Z5838,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z6823,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z244,Z3827,(R Z7767 u64 64),Z244⟩,⟨Z1161,(R (R Z5047 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u103 Z2025 103),Z6160,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7042 u92 92),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4118 u15 15) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1339,Z5257,Z1339,Z1339⟩,⟨(R Z2241 u123 123),(R Z6386 u46 46),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7242 u92 92),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z703 78),Z4499,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u91 Z1590 91),(R Z5550 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2482,Z6610,Z2482,Z2482⟩,⟨Z3415,(R Z7438 u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3690,Z7662,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4950 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),Z5970,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u103 Z317 103),Z3877,(R Z7822 u64 64),(R u103 Z317 103)⟩,⟨Z1195,Z5087,Z1195,Z1195⟩,⟨(R u103 Z2059 103),Z6222,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2914 57),Z7086,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4174,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5312,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2306,Z6466,Z2306,Z2306⟩,⟨Z3230,(R Z7283 u46 46),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z840 65),(R Z4587 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R Z1657 u92 92) 96),Z5582,(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩,⟨Z2504,(R Z6660 u46 46),Z2504,Z2504⟩,⟨Z3472,(R Z7473 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3730,(R (R Z7693 u46 46) u92 92),(R u68 Z161 68)⟩,⟨Z1103,(R (R Z4998 u15 15) u79 79),Z1103,Z1103⟩,⟨Z1954,Z6020,Z1954,Z1954⟩,⟨(R u53 Z2758 53),(R Z6945 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4058 u15 15) u79 79),(R (R Z7850 u46 46) u64 64),(R u68 Z366 68)⟩,⟨(R u96 Z1228 96),Z5157,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2128 121),(R Z6290 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),(R Z7133 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4258,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1499,(R Z5376 u106 106),Z1499,Z1499⟩,⟨(R u78 Z2378 78),(R Z6512 u92 92),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 (R u96 Z3303 96) 124),(R Z7358 u46 46),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨Z890,Z4678,Z890,Z890⟩,⟨Z1729,Z5707,Z1729,Z1729⟩,⟨Z2582,(R Z6702 u116 116),Z2582,Z2582⟩,⟨Z3534,(R Z7510 u116 116),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R (R Z7563 u46 46) u64 64),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),(R (R Z4913 u15 15) u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u103 Z1802 103),Z5802,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R (R Z2661 u116 116) u123 123),Z6779,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u1 Z192 1),Z3783,(R (R Z7731 u64 64) u92 92),(R u1 Z192 1)⟩,⟨Z1134,(R (R Z5032 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u103 Z2008 103),Z6112,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2810 53),Z7009,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4102 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,Z5200,Z1302,Z1302⟩,⟨Z2216,(R Z6342 u116 116),Z2216,Z2216⟩,⟨(R u124 Z3090 124),(R Z7201 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z691 78),Z4406,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1543 78),Z5414,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2450 u79 79),(R Z6562 u116 116),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3372,Z7417,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,(R (R Z7632 u64 64) u116 116),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4933 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),Z5855,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),(R (R Z6835 u46 46) u92 92),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3835,(R Z7791 u46 46),(R Z253 u14 14)⟩,⟨Z1167,(R (R Z5053 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u103 Z2029 103),Z6176,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2880 u64 64),(R Z7067 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4125,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1381 91),Z5281,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2253,(R Z6406 u92 92),Z2253,Z2253⟩,⟨(R Z3180 u64 64),(R (R Z7247 u64 64) u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4510,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 Z1636 96),Z5557,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨Z2487,Z6620,Z2487,Z2487⟩,⟨Z3422,(R (R Z7443 u64 64) u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3707,(R Z7671 u116 116),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R (R Z4970 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),Z5982,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),Z6910,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3881,(R Z7833 u46 46),(R u4 Z335 4)⟩,⟨(R Z1207 u32 32),Z5111,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2072,(R Z6232 u64 64),Z2072,Z2072⟩,⟨(R u57 Z2921 57),(R Z7106 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4186,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1459,Z5336,Z1459,Z1459⟩,⟨(R Z2318 u46 46),(R Z6480 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3234 u64 64),(R Z7290 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4606,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1680,(R Z5665 u106 106),Z1680,Z1680⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6670 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,(R Z7478 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3737,(R (R Z7708 u46 46) u92 92),(R u68 Z165 68)⟩,⟨Z1113,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1113,Z1113⟩,⟨Z1962,Z6034,Z1962,Z1962⟩,⟨(R u53 Z2762 53),Z6964,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4074 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1244 57),Z5165,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2157 u46 46),Z6304,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7151 u64 64),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u78 Z633 78),Z4282,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1509,Z5383,Z1509,Z1509⟩,⟨Z2388,(R Z6524 u92 92),Z2388,Z2388⟩,⟨(R u124 (R u96 Z3308 96) 124),(R Z7384 u46 46),(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩,⟨⟨Z903,Z4703,Z903,Z903⟩,⟨Z1744,(R Z5757 u106 106),Z1744,Z1744⟩,⟨(R Z2608 u116 116),Z6716,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3545,(R Z7516 u92 92),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,Z7522,(R u1 Z7 1)⟩,⟨Z914,Z4713,Z914,Z914⟩,⟨(R Z1763 u106 106),(R Z5770 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2618,(R Z6727 u46 46),Z2618,Z2618⟩⟩,⟨⟨(R u68 Z170 68),Z3756,(R (R Z7716 u92 92) u116 116),(R u68 Z170 68)⟩,⟨Z1118,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1118,Z1118⟩,⟨Z1968,Z6061,Z1968,Z1968⟩,⟨(R u117 Z2783 117),Z6976,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4087 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z5174,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z6312,Z2194,Z2194⟩,⟨(R u57 Z2954 57),(R Z7167 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4291,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1528 96),Z5396,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2401,Z6541,Z2401,Z2401⟩,⟨Z3321,(R (R Z7394 u46 46) u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3601,(R Z7583 u92 92),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R (R Z4919 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z5817,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2672,Z6794,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z208 65),Z3797,(R Z7755 u46 46),(R u65 Z208 65)⟩,⟨Z1151,(R (R Z5038 u15 15) u79 79),Z1151,Z1151⟩,⟨(R u103 Z2016 103),Z6130,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2834 117),(R Z7021 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z450,(R (R Z4107 u15 15) u79 79),Z450,Z450⟩,⟨Z1313,(R Z5225 u106 106),Z1313,Z1313⟩,⟨Z2228,Z6354,Z2228,Z2228⟩,⟨(R u124 (R (R (R Z3103 u92 92) u116 116) u123 123) 124),Z7224,(R u124 (R (R (R Z3103 u92 92) u116 116) u123 123) 124),(R u124 (R (R (R Z3103 u92 92) u116 116) u123 123) 124)⟩⟩,⟨⟨(R u78 Z696 78),Z4478,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5530,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2472,Z6584,Z2472,Z2472⟩,⟨Z3382,Z7427,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3649,(R (R Z7641 u92 92) u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,Z5871,Z1871,Z1871⟩,⟨(R u53 Z2732 53),(R Z6868 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3861,(R Z7804 u46 46),(R u78 Z268 78)⟩,⟨Z1178,Z5071,Z1178,Z1178⟩,⟨Z2047,Z6200,Z2047,Z2047⟩,⟨Z2905,Z7076,Z2905,Z2905⟩⟩,⟨⟨Z546,(R Z4150 u106 106),Z546,Z546⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z5301,(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨(R u124 Z2274 124),(R Z6434 u46 46),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3205,Z7269,Z3205,Z3205⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4568 u106 106),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1647 96),Z5565,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2494,(R Z6640 u46 46),Z2494,Z2494⟩,⟨Z3430,Z7462,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3718,(R Z7681 u64 64),(R u4 Z153 4)⟩,⟨Z1088,(R (R Z4975 u15 15) u79 79),Z1088,Z1088⟩,⟨(R Z1945 u46 46),Z6002,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2751 117),Z6932,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3886,(R Z7841 u64 64),(R u4 Z346 4)⟩,⟨(R u96 Z1213 96),Z5137,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2095 57),Z6262,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),(R Z7119 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4214 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1473,Z5356,Z1473,Z1473⟩,⟨Z2336,(R Z6491 u64 64),Z2336,Z2336⟩,⟨(R Z3259 u123 123),(R Z7305 u116 116),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z873,Z4644,Z873,Z873⟩,⟨Z1706,Z5688,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6690 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3500,(R (R Z7485 u46 46) u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3581,(R Z7538 u64 64),(R u1 Z11 1)⟩,⟨Z930,Z4730,Z930,Z930⟩,⟨(R Z1788 u39 39),(R Z5784 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2623,Z6740,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z174 68),Z3762,(R (R Z7723 u46 46) u92 92),(R u68 Z174 68)⟩,⟨Z1123,(R (R Z5024 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1972,Z6082,Z1972,Z1972⟩,⟨(R u117 Z2787 117),(R Z6980 u116 116),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4093 u15 15) u79 79),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1279 121),Z5182,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z6328,Z2198,Z2198⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7182,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4307,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1534 78),Z5402,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2413,Z6549,Z2413,Z2413⟩,⟨Z3341,Z7401,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3621,(R Z7593 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R (R Z4925 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),Z5827,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2690 u60 60),Z6819,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z218 65),Z3803,(R Z7763 u46 46),(R u65 Z218 65)⟩,⟨Z1156,(R (R Z5043 u15 15) u79 79),Z1156,Z1156⟩,⟨(R u103 Z2022 103),Z6146,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2845 117),(R (R Z7033 u46 46) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4115 u15 15) u79 79),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1336 u92 92),Z5234,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2238 u123 123),Z6370,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7236 u116 116),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4491,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5545 u106 106),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6594 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3390,(R Z7432 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,(R Z7656 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4946 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5958,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2738 117),(R Z6877 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3874,(R (R Z7814 u46 46) u64 64),(R (R Z303 u15 15) u39 39)⟩,⟨Z1182,Z5081,Z1182,Z1182⟩,⟨(R Z2055 u39 39),Z6212,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2909,(R Z7081 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z555 4),Z4166,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1417 u27 27) u32 32) u60 60),Z5306,(R (R (R Z1417 u27 27) u32 32) u60 60),(R (R (R Z1417 u27 27) u32 32) u60 60)⟩,⟨(R u124 Z2287 124),Z6453,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3209,(R Z7279 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z811,(R Z4581 u106 106),Z811,Z811⟩,⟨(R u96 (R Z1654 u92 92) 96),Z5571,(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩,⟨Z2499,Z6654,Z2499,Z2499⟩,⟨Z3469,(R Z7467 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3726,(R (R Z7687 u64 64) u116 116),(R u4 Z158 4)⟩,⟨Z1099,(R (R Z4993 u15 15) u79 79),Z1099,Z1099⟩,⟨(R Z1950 u46 46),(R Z6014 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2755 53),Z6941,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4052 u15 15) u79 79),(R (R Z7845 u46 46) u64 64),(R u4 Z353 4)⟩,⟨(R u96 Z1222 96),(R Z5153 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2123 121),Z6276,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),(R (R Z7127 u64 64) u92 92),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z619,Z4239,Z619,Z619⟩,⟨Z1496,Z5362,Z1496,Z1496⟩,⟨Z2346,(R Z6502 u92 92),Z2346,Z2346⟩,⟨(R u96 Z3300 96),(R Z7342 u64 64),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z882,Z4670,Z882,Z882⟩,⟨Z1723,Z5700,Z1723,Z1723⟩,⟨Z2576,(R (R Z6697 u46 46) u64 64),Z2576,Z2576⟩,⟨Z3527,(R Z7501 u92 92),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3586,(R Z7553 u46 46),(R u1 Z15 1)⟩,⟨(R u91 Z948 91),(R (R Z4907 u15 15) u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u103 Z1796 103),Z5794,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2639,(R Z6763 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z181 1),Z3778,(R (R (R Z7728 u46 46) u92 92) u116 116),(R u1 Z181 1)⟩,⟨Z1127,(R (R Z5029 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1976,(R Z6094 u116 116),Z1976,Z1976⟩,⟨Z2806,(R Z6997 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4098 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1294,Z5189,Z1294,Z1294⟩,⟨Z2210,(R Z6336 u46 46),Z2210,Z2210⟩,⟨(R u57 Z3010 57),(R Z7198 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4382 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5410,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u103 Z2435 103),Z6557,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3355,(R Z7409 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R Z7617 u64 64),Z35⟩,⟨(R u4 Z990 4),(R (R Z4930 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),Z5842,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),(R Z6825 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3829,(R (R Z7768 u64 64) u116 116),(R Z249 u14 14)⟩,⟨Z1163,(R (R Z5049 u15 15) u79 79),Z1163,Z1163⟩,⟨(R u103 Z2026 103),(R Z6162 u116 116),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2859,Z7050,Z2859,Z2859⟩⟩,⟨⟨Z493,(R (R Z4119 u15 15) u79 79),Z493,Z493⟩,⟨(R Z1340 u92 92),(R Z5271 u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2242,Z6390,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7244 u46 46) u92 92),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z704 78),Z4505,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u91 Z1597 91),Z5551,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2484,(R Z6614 u46 46),Z2484,Z2484⟩,⟨Z3417,(R (R Z7440 u46 46) u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3691,Z7664,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4951 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5972,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2742 117),(R (R Z6883 u64 64) u116 116),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u103 Z323 103),Z3878,(R (R Z7828 u46 46) u116 116),(R u103 Z323 103)⟩,⟨Z1198,(R Z5105 u106 106),Z1198,Z1198⟩,⟨(R u103 Z2060 103),Z6224,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2917 57),Z7087,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4175,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,(R Z5330 u106 106),Z1447,Z1447⟩,⟨Z2308,Z6470,Z2308,Z2308⟩,⟨Z3231,(R Z7287 u46 46),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z843 65),Z4590,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R Z1658 u92 92) 96),Z5583,(R u96 (R Z1658 u92 92) 96),(R u96 (R Z1658 u92 92) 96)⟩,⟨Z2505,Z6662,Z2505,Z2505⟩,⟨Z3475,Z7474,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3732,(R (R Z7696 u64 64) u92 92),(R u68 Z162 68)⟩,⟨Z1104,(R (R Z5000 u15 15) u79 79),Z1104,Z1104⟩,⟨Z1957,(R Z6022 u116 116),Z1957,Z1957⟩,⟨(R u53 Z2759 53),Z6947,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4060 u15 15) u79 79),(R (R (R Z7851 u46 46) u64 64) u116 116),(R u68 Z367 68)⟩,⟨Z1231,Z5158,Z1231,Z1231⟩,⟨Z2140,Z6294,Z2140,Z2140⟩,⟨(R u121 Z2942 121),(R Z7136 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4266,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1500,(R Z5378 u106 106),Z1500,Z1500⟩,⟨Z2382,(R (R Z6518 u46 46) u92 92),Z2382,Z2382⟩,⟨(R u96 Z3305 96),(R Z7361 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z895,Z4679,Z895,Z895⟩,⟨Z1734,(R Z5754 u106 106),Z1734,Z1734⟩,⟨Z2583,(R Z6704 u116 116),Z2583,Z2583⟩,⟨Z3536,(R Z7511 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7567 u92 92),(R u65 Z22 65)⟩,⟨(R u91 Z961 91),(R (R Z4914 u15 15) u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u103 Z1803 103),Z5806,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2662 u116 116),Z6781,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z193 1),Z3786,(R Z7744 u46 46),(R u1 Z193 1)⟩,⟨Z1135,(R (R Z5034 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u103 Z2010 103),Z6114,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2817 53),(R Z7014 u116 116),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4103 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1304,Z5202,Z1304,Z1304⟩,⟨Z2219,(R Z6344 u116 116),Z2219,Z2219⟩,⟨(R u124 (R (R Z3099 u116 116) u123 123) 124),(R Z7204 u92 92),(R u124 (R (R Z3099 u116 116) u123 123) 124),(R u124 (R (R Z3099 u116 116) u123 123) 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4407,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1546 78),Z5417,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2454,(R Z6565 u64 64),Z2454,Z2454⟩,⟨Z3373,(R Z7422 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,(R Z7633 u92 92),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z4935 u15 15) u79 79),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u68 Z1853 68),Z5858,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2727 53),(R (R Z6838 u64 64) u92 92),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3837,(R (R Z7793 u46 46) u64 64),(R Z254 u14 14)⟩,⟨Z1169,(R (R Z5056 u15 15) u79 79),Z1169,Z1169⟩,⟨Z2030,Z6182,Z2030,Z2030⟩,⟨(R Z2881 u64 64),Z7068,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z523,Z4126,Z523,Z523⟩,⟨(R u91 Z1384 91),Z5283,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2255,Z6409,Z2255,Z2255⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7253 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4511,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1640 96),Z5558,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2489,(R Z6622 u116 116),Z2489,Z2489⟩,⟨Z3424,(R Z7449 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3710,(R Z7672 u64 64),(R u4 Z146 4)⟩,⟨Z1070,(R (R Z4971 u15 15) u79 79),Z1070,Z1070⟩,⟨(R u117 Z1917 117),(R Z5986 u92 92),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),(R Z6913 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3882,(R Z7836 u64 64),(R u4 Z339 4)⟩,⟨(R Z1208 u32 32),Z5113,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2082,Z6236,Z2082,Z2082⟩,⟨(R u57 Z2922 57),(R Z7107 u92 92),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4187,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1461,Z5338,Z1461,Z1461⟩,⟨(R Z2319 u46 46),Z6484,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3235 u64 64),(R (R Z7292 u64 64) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4607,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5675,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6672 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3491,(R Z7479 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3738,(R (R Z7710 u92 92) u116 116),(R u68 Z166 68)⟩,⟨Z1114,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1114,Z1114⟩,⟨Z1963,Z6042,Z1963,Z1963⟩,⟨(R u53 Z2763 53),(R Z6967 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4076 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1245 57),Z5168,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2159 u46 46),(R Z6306 u92 92),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2946,(R Z7157 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z634 78),Z4286,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1518,Z5389,Z1518,Z1518⟩,⟨(R u78 Z2389 78),(R (R Z6526 u92 92) u116 116),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u124 (R u96 Z3309 96) 124),(R Z7387 u64 64),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩,⟨⟨Z905,Z4704,Z905,Z905⟩,⟨Z1750,(R Z5762 u106 106),Z1750,Z1750⟩,⟨(R Z2609 u116 116),Z6717,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3546,(R Z7517 u92 92),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,Z7525,(R u1 Z8 1)⟩,⟨Z915,Z4718,Z915,Z915⟩,⟨(R Z1764 u106 106),(R Z5772 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2620,(R Z6730 u64 64),Z2620,Z2620⟩⟩,⟨⟨(R u68 Z171 68),Z3758,(R (R Z7719 u46 46) u92 92),(R u68 Z171 68)⟩,⟨Z1119,(R (R Z5021 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1969,Z6070,Z1969,Z1969⟩,⟨(R u117 Z2784 117),Z6977,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4088 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5176,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2195,Z6318,Z2195,Z2195⟩,⟨(R u57 Z2955 57),(R (R Z7168 u46 46) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4295,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5397,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2402,Z6545,Z2402,Z2402⟩,⟨Z3323,(R (R Z7397 u64 64) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3611,(R (R Z7584 u46 46) u92 92),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R (R Z4920 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z5819,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2673,Z6798,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z212 65),Z3799,(R Z7758 u64 64),(R u65 Z212 65)⟩,⟨Z1152,(R (R Z5040 u15 15) u79 79),Z1152,Z1152⟩,⟨(R u103 Z2018 103),Z6136,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7023 u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z456,(R (R Z4108 u15 15) u79 79),Z456,Z456⟩,⟨Z1314,Z5226,Z1314,Z1314⟩,⟨Z2230,(R Z6358 u92 92),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7227 u92 92),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4482,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5531,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6586 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3384,Z7428,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,(R (R Z7642 u64 64) u92 92),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4943 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1879 53),Z5914,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),(R Z6870 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3866,(R Z7807 u64 64),(R u78 Z269 78)⟩,⟨Z1179,Z5072,Z1179,Z1179⟩,⟨Z2050,Z6202,Z2050,Z2050⟩,⟨(R Z2906 u116 116),(R Z7078 u46 46),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4152 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5302,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u124 Z2276 124),Z6438,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3206,(R Z7270 u116 116),Z3206,Z3206⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4572 u106 106),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1648 96),Z5566,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2495,Z6642,Z2495,Z2495⟩,⟨Z3441,Z7463,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3719,(R Z7682 u46 46),(R u4 Z154 4)⟩,⟨Z1090,(R (R Z4977 u15 15) u79 79),Z1090,Z1090⟩,⟨(R Z1946 u46 46),Z6006,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2752 117),Z6934,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3907,(R (R Z7842 u64 64) u116 116),(R u4 Z347 4)⟩,⟨(R u96 Z1216 96),(R Z5148 u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2100 57),Z6266,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2931 121),(R Z7122 u92 92),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4215 u106 106),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1479,Z5357,Z1479,Z1479⟩,⟨Z2342,(R Z6492 u64 64),Z2342,Z2342⟩,⟨(R Z3263 u123 123),(R Z7306 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z875,Z4654,Z875,Z875⟩,⟨Z1712,Z5689,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6692 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3501,(R Z7487 u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3582,Z7540,(R u1 Z12 1)⟩,⟨(R Z938 u27 27),Z4731,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1789,(R Z5785 u106 106),Z1789,Z1789⟩,⟨Z2634,(R Z6747 u64 64),Z2634,Z2634⟩⟩,⟨⟨Z175,Z3763,(R (R Z7725 u92 92) u116 116),Z175⟩,⟨Z1124,(R (R Z5025 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1973,(R Z6086 u46 46),Z1973,Z1973⟩,⟨(R u117 Z2788 117),(R Z6981 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4094 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5185,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2200,Z6330,Z2200,Z2200⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7187 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4310,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1536 78),Z5406,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6552,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3351,Z7405,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3629,(R Z7596 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z5831,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2691 u60 60),Z6821,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z225,Z3806,(R (R Z7764 u46 46) u116 116),Z225⟩,⟨Z1158,(R (R Z5045 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u103 Z2023 103),Z6148,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7036 u64 64) u116 116),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4116 u15 15) u79 79),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1337 u92 92),Z5250,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2239 u123 123),Z6374,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7237 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4494,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5547 u106 106),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6602,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3412,(R Z7433 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3677,(R Z7659 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4947 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),Z5962,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),(R Z6878 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3875,(R Z7815 u116 116),(R Z304 u39 39)⟩,⟨Z1186,Z5083,Z1186,Z1186⟩,⟨(R u103 Z2057 103),(R Z6218 u46 46),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2910 u116 116),Z7083,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u4 Z557 4),Z4167,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5308,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R Z2290 u106 106),Z6454,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3211,Z7280,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z814 1),(R Z4585 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R Z1655 u92 92) 96),Z5575,(R u96 (R Z1655 u92 92) 96),(R u96 (R Z1655 u92 92) 96)⟩,⟨Z2500,Z6656,Z2500,Z2500⟩,⟨Z3470,Z7468,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3727,(R Z7688 u92 92),(R u68 Z159 68)⟩,⟨Z1100,(R (R Z4995 u15 15) u79 79),Z1100,Z1100⟩,⟨Z1951,(R Z6016 u46 46),Z1951,Z1951⟩,⟨(R u53 Z2756 53),(R Z6942 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4054 u15 15) u79 79),(R Z7847 u64 64),(R u68 Z361 68)⟩,⟨(R u96 Z1223 96),(R Z5155 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2125 121),Z6284,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),Z7128,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4251,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1497,(R Z5374 u106 106),Z1497,Z1497⟩,⟨Z2347,(R Z6506 u92 92),Z2347,Z2347⟩,⟨(R u124 Z3301 124),(R (R Z7349 u46 46) u92 92),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z885,Z4671,Z885,Z885⟩,⟨Z1724,Z5701,Z1724,Z1724⟩,⟨Z2580,(R (R Z6698 u46 46) u64 64),Z2580,Z2580⟩,⟨Z3530,Z7502,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3587,(R Z7560 u64 64),(R u1 Z18 1)⟩,⟨(R u91 Z952 91),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u103 Z1797 103),Z5796,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2658,Z6767,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z182 1),Z3780,(R (R (R Z7729 u46 46) u64 64) u92 92),(R u1 Z182 1)⟩,⟨Z1128,(R (R Z5030 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u103 Z2005 103),(R Z6098 u64 64),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2807 53),(R Z7000 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4100 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1299,Z5192,Z1299,Z1299⟩,⟨Z2211,Z6338,Z2211,Z2211⟩,⟨(R u57 Z3011 57),Z7199,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4384 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1541 96),Z5411,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u103 Z2438 103),Z6560,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3357,(R Z7410 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3637,(R Z7625 u116 116),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4931 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),Z5845,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),(R Z6828 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3830,(R Z7783 u46 46),(R Z250 u14 14)⟩,⟨Z1165,(R (R Z5050 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u103 Z2027 103),(R Z6166 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2865,(R Z7052 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4120 u15 15) u79 79),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1378 91),(R Z5273 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2243,(R Z6394 u116 116),Z2243,Z2243⟩,⟨Z3158,(R Z7245 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z758,Z4507,Z758,Z758⟩,⟨(R u96 Z1634 96),Z5552,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2485,(R Z6616 u46 46),Z2485,Z2485⟩,⟨Z3418,(R Z7441 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3692,(R Z7665 u116 116),(R u4 Z143 4)⟩,⟨(R u117 Z1065 117),(R (R Z4967 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5974,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2743 117),Z6886,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3879,(R (R Z7829 u46 46) u64 64),(R Z328 u79 79)⟩,⟨(R Z1203 u32 32),Z5106,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2064 103),(R Z6226 u116 116),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2918 57),Z7089,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4181,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1448,Z5331,Z1448,Z1448⟩,⟨Z2310,Z6474,Z2310,Z2310⟩,⟨(R Z3232 u64 64),(R (R Z7288 u46 46) u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4594,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z5586,Z1659,Z1659⟩,⟨Z2507,Z6664,Z2507,Z2507⟩,⟨Z3477,(R Z7475 u46 46),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3733,(R (R Z7704 u64 64) u92 92),(R u68 Z163 68)⟩,⟨Z1105,(R (R Z5001 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1959,(R Z6028 u64 64),Z1959,Z1959⟩,⟨(R u53 Z2760 53),Z6949,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4066 u15 15) u79 79),(R (R Z7852 u64 64) u116 116),(R u68 Z371 68)⟩,⟨Z1235,Z5159,Z1235,Z1235⟩,⟨Z2151,Z6298,Z2151,Z2151⟩,⟨(R u121 Z2943 121),(R Z7144 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4274 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1505,(R Z5381 u106 106),Z1505,Z1505⟩,⟨(R u78 Z2383 78),(R (R Z6520 u46 46) u92 92),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u96 Z3306 96),(R Z7369 u64 64),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z899,Z4689,Z899,Z899⟩,⟨Z1735,(R Z5755 u106 106),Z1735,Z1735⟩,⟨Z2585,(R Z6708 u64 64),Z2585,Z2585⟩,⟨Z3539,(R Z7512 u92 92),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R Z7574 u46 46),(R u65 Z23 65)⟩,⟨Z966,(R (R Z4915 u15 15) u79 79),Z966,Z966⟩,⟨(R u103 Z1808 103),Z5809,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6787,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z202 65),Z3787,(R Z7746 u116 116),(R u65 Z202 65)⟩,⟨Z1137,(R (R Z5035 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u103 Z2011 103),Z6122,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2819 53),(R Z7015 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4104 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1305,Z5203,Z1305,Z1305⟩,⟨Z2220,(R Z6346 u64 64),Z2220,Z2220⟩,⟨(R u124 (R (R (R Z3100 u92 92) u116 116) u123 123) 124),Z7209,(R u124 (R (R (R Z3100 u92 92) u116 116) u123 123) 124),(R u124 (R (R (R Z3100 u92 92) u116 116) u123 123) 124)⟩⟩,⟨⟨(R u78 Z693 78),Z4413,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1553,(R Z5522 u106 106),Z1553,Z1553⟩,⟨Z2459,(R Z6566 u64 64),Z2459,Z2459⟩,⟨Z3375,(R Z7423 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3644,(R Z7635 u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R (R Z4936 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u68 Z1857 68),Z5859,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),(R Z6844 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3839,Z7797,(R u78 Z262 78)⟩,⟨Z1175,(R Z5063 u106 106),Z1175,Z1175⟩,⟨Z2042,Z6186,Z2042,Z2042⟩,⟨(R Z2883 u64 64),Z7070,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u91 Z529 91),Z4133,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z5286,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨Z2264,Z6418,Z2264,Z2264⟩,⟨(R (R Z3182 u46 46) u64 64),Z7254,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4559 u106 106),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1641 96),Z5559,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2491,(R Z6626 u64 64),Z2491,Z2491⟩,⟨Z3425,(R Z7452 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3712,(R Z7674 u46 46),(R u4 Z147 4)⟩,⟨Z1076,(R (R Z4972 u15 15) u79 79),Z1076,Z1076⟩,⟨Z1924,Z5989,Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z6914,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3883,(R Z7837 u46 46),(R u4 Z340 4)⟩,⟨Z1209,Z5114,Z1209,Z1209⟩,⟨Z2083,Z6246,Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z7108,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4190,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,Z5339,Z1469,Z1469⟩,⟨(R Z2320 u46 46),(R Z6486 u116 116),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3237,Z7295,Z3237,Z3237⟩⟩,⟨⟨Z859,Z4622,Z859,Z859⟩,⟨(R u65 Z1692 65),Z5680,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6674 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3493,(R Z7482 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3739,(R (R Z7711 u64 64) u92 92),(R u68 Z167 68)⟩,⟨Z1115,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1115,Z1115⟩,⟨Z1964,Z6046,Z1964,Z1964⟩,⟨(R u117 Z2780 117),(R Z6970 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5170,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2161 u46 46),(R Z6308 u92 92),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2951 57),(R Z7159 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4287,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5390,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u78 Z2390 78),(R (R Z6532 u64 64) u92 92),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u96 Z3310 96),(R Z7391 u64 64),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨Z908,Z4705,Z908,Z908⟩,⟨(R Z1760 u106 106),(R Z5764 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2610 u116 116),Z6719,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3547,(R (R Z7518 u46 46) u92 92),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3568,(R Z7527 u46 46),(R u1 Z9 1)⟩,⟨Z916,Z4719,Z916,Z916⟩,⟨Z1765,(R Z5778 u106 106),Z1765,Z1765⟩,⟨Z2621,Z6733,Z2621,Z2621⟩⟩,⟨⟨(R u68 Z172 68),Z3759,(R Z7720 u92 92),(R u68 Z172 68)⟩,⟨Z1121,(R (R Z5022 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1970,Z6074,Z1970,Z1970⟩,⟨(R u117 Z2785 117),(R Z6978 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4090 u15 15) u79 79),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5177,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2196,Z6322,Z2196,Z2196⟩,⟨(R u57 Z2956 57),(R (R Z7169 u46 46) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4298,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 Z1530 96),Z5399,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2404,Z6546,Z2404,Z2404⟩,⟨Z3331,Z7399,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R (R Z7586 u92 92) u116 116),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R (R Z4921 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z5821,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2678,Z6800,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z213 65),Z3800,(R Z7759 u46 46),(R u65 Z213 65)⟩,⟨Z1153,(R (R Z5041 u15 15) u79 79),Z1153,Z1153⟩,⟨(R u103 Z2020 103),Z6138,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2836 117),(R Z7031 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4113 u15 15) u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1331,Z5231,Z1331,Z1331⟩,⟨Z2233,Z6361,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7234 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4486,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1581 96),(R Z5543 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2476 u46 46),(R Z6588 u46 46),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3385,Z7429,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3671,(R Z7648 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4944 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1888 53),(R Z5947 u116 116),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),(R Z6873 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3868,(R Z7808 u46 46),(R u78 Z274 78)⟩,⟨Z1180,Z5076,Z1180,Z1180⟩,⟨(R Z2052 u39 39),Z6206,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2907 u116 116),Z7079,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u4 Z551 4),Z4158,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5303,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u124 Z2278 124),(R Z6442 u116 116),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3207,(R Z7274 u46 46),Z3207,Z3207⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4574 u106 106),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1652 96),Z5568,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2497,(R Z6646 u116 116),Z2497,Z2497⟩,⟨Z3445,(R Z7464 u46 46),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3722,(R (R Z7684 u46 46) u64 64),(R u4 Z156 4)⟩,⟨Z1093,(R (R Z4978 u15 15) u79 79),Z1093,Z1093⟩,⟨(R Z1948 u46 46),Z6008,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2753,Z6938,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z351 4),Z3959,(R Z7843 u46 46),(R u4 Z351 4)⟩,⟨(R u96 Z1217 96),(R Z5149 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2102 57),Z6270,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2932 121),(R (R Z7124 u46 46) u92 92),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z599,Z4230,Z599,Z599⟩,⟨Z1487,Z5358,Z1487,Z1487⟩,⟨Z2344,(R Z6493 u92 92),Z2344,Z2344⟩,⟨(R u124 Z3295 124),(R Z7319 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z877,Z4660,Z877,Z877⟩,⟨Z1718,Z5691,Z1718,Z1718⟩,⟨Z2560,(R (R Z6694 u46 46) u116 116),Z2560,Z2560⟩,⟨Z3505,(R (R Z7488 u64 64) u116 116),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3583,(R Z7545 u64 64),(R u1 Z13 1)⟩,⟨(R Z941 u27 27),(R (R Z4904 u15 15) u79 79),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1790 u39 39),(R Z5788 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2635,Z6758,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z176 1),Z3775,(R (R Z7726 u64 64) u92 92),(R u1 Z176 1)⟩,⟨Z1125,(R (R Z5027 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1974,(R Z6088 u46 46),Z1974,Z1974⟩,⟨(R u117 Z2789 117),(R (R Z6988 u46 46) u92 92),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4095 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z5186,Z1288,Z1288⟩,⟨Z2206,Z6332,Z2206,Z2206⟩,⟨(R u121 Z2977 121),Z7190,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4374,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 Z1537 96),Z5407,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u103 Z2429 103),(R Z6553 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3352,(R Z7407 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R Z7601 u46 46),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R (R Z4928 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z5837,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2692 u60 60),Z6822,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z228,Z3823,(R (R Z7765 u46 46) u64 64),Z228⟩,⟨Z1160,(R (R Z5046 u15 15) u79 79),Z1160,Z1160⟩,⟨(R u103 Z2024 103),(R Z6156 u46 46),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2847 117),Z7038,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4117 u15 15) u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1338 u92 92),Z5256,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2240 u123 123),Z6378,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7241 u92 92),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z702 78),Z4498,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 Z1588 96),(R Z5549 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2481,Z6606,Z2481,Z2481⟩,⟨Z3413,(R Z7434 u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3689,Z7660,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4948 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1905 117),Z5966,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2740 117),(R (R Z6879 u46 46) u116 116),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3876,(R (R Z7817 u64 64) u116 116),(R (R Z306 u15 15) u39 39)⟩,⟨Z1189,Z5086,Z1189,Z1189⟩,⟨(R u103 Z2058 103),(R Z6220 u46 46),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2911 u116 116),Z7085,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u4 Z560 4),Z4171,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),Z5309,(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2295,Z6462,Z2295,Z2295⟩,⟨Z3229,(R Z7282 u64 64),Z3229,Z3229⟩⟩,⟨⟨Z833,(R Z4586 u106 106),Z833,Z833⟩,⟨(R u96 Z1656 96),Z5576,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2501,(R Z6658 u46 46),Z2501,Z2501⟩,⟨Z3471,(R Z7472 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,(R Z7691 u92 92),(R u68 Z160 68)⟩,⟨Z1101,(R (R Z4997 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1952,Z6018,Z1952,Z1952⟩,⟨(R u53 Z2757 53),(R Z6944 u116 116),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4056 u15 15) u79 79),(R (R Z7849 u46 46) u116 116),(R u68 Z365 68)⟩,⟨(R u96 Z1226 96),(R Z5156 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2126 121),(R Z6286 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),Z7131,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4257,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1498,(R Z5375 u106 106),Z1498,Z1498⟩,⟨Z2376,(R Z6510 u92 92),Z2376,Z2376⟩,⟨(R u124 Z3302 124),(R (R Z7352 u64 64) u92 92),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z888,Z4674,Z888,Z888⟩,⟨Z1726,Z5703,Z1726,Z1726⟩,⟨Z2581,(R (R Z6700 u46 46) u64 64),Z2581,Z2581⟩,⟨Z3531,(R Z7508 u46 46),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R Z7562 u46 46) u116 116),(R u65 Z20 65)⟩,⟨(R u91 Z954 91),(R (R Z4912 u15 15) u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1799,Z5800,Z1799,Z1799⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6778 u64 64),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u1 Z186 1),Z3782,(R (R Z7730 u92 92) u116 116),(R u1 Z186 1)⟩,⟨Z1129,(R (R Z5031 u15 15) u79 79),Z1129,Z1129⟩,⟨(R u103 Z2007 103),Z6110,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2808 53),(R Z7005 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4101 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,Z5196,Z1300,Z1300⟩,⟨Z2212,Z6340,Z2212,Z2212⟩,⟨(R u57 Z3013 57),(R Z7200 u116 116),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4398,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5413,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u103 Z2444 103),(R Z6561 u116 116),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3359,Z7416,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3639,(R (R Z7629 u46 46) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4932 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),Z5852,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),(R Z6829 u92 92),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z251,Z3833,(R Z7787 u46 46),Z251⟩,⟨Z1166,(R (R Z5052 u15 15) u79 79),Z1166,Z1166⟩,⟨(R u103 Z2028 103),Z6174,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2878,(R Z7064 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R Z515 u15 15),Z4122,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1379 91),(R Z5275 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2247,Z6402,Z2247,Z2247⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7246 u92 92) u116 116),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4509,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1635 96),Z5555,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2486,Z6618,Z2486,Z2486⟩,⟨Z3420,(R (R Z7442 u92 92) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3696,(R Z7666 u64 64),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5978,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2744 117),(R Z6900 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z334,Z3880,(R (R Z7832 u64 64) u116 116),Z334⟩,⟨Z1205,Z5108,Z1205,Z1205⟩,⟨Z2068,(R Z6230 u64 64),Z2068,Z2068⟩,⟨(R u57 Z2920 57),(R Z7094 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4185,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1450,Z5333,Z1450,Z1450⟩,⟨(R Z2316 u46 46),(R Z6478 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3233 u64 64),(R (R Z7289 u46 46) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4602,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R Z5664 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6666 u116 116),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3483,(R Z7477 u116 116),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3735,(R Z7707 u92 92),(R u68 Z164 68)⟩,⟨Z1108,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1108,Z1108⟩,⟨Z1961,Z6030,Z1961,Z1961⟩,⟨(R u53 Z2761 53),(R Z6958 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4068 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),Z5164,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2152,Z6302,Z2152,Z2152⟩,⟨(R u121 Z2944 121),Z7146,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4276 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1507,Z5382,Z1507,Z1507⟩,⟨(R u78 Z2384 78),(R Z6522 u92 92),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3307 124),(R Z7382 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z901,Z4690,Z901,Z901⟩,⟨Z1736,(R Z5756 u106 106),Z1736,Z1736⟩,⟨(R Z2607 u116 116),(R (R Z6710 u64 64) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3540,(R Z7513 u92 92),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R Z7576 u116 116),(R u65 Z24 65)⟩,⟨Z970,(R (R Z4916 u15 15) u79 79),Z970,Z970⟩,⟨Z1815,Z5812,Z1815,Z1815⟩,⟨(R Z2665 u123 123),(R Z6789 u46 46),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z206 65),Z3789,(R Z7747 u64 64),(R u65 Z206 65)⟩,⟨Z1146,(R (R Z5036 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u103 Z2012 103),(R Z6126 u92 92),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2821 53),(R Z7018 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z436,(R (R Z4105 u15 15) u79 79),Z436,Z436⟩,⟨Z1310,Z5206,Z1310,Z1310⟩,⟨Z2222,(R Z6348 u64 64),Z2222,Z2222⟩,⟨(R u124 (R (R Z3101 u92 92) u123 123) 124),Z7212,(R u124 (R (R Z3101 u92 92) u123 123) 124),(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩⟩,⟨⟨(R u78 Z694 78),Z4419,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1568,Z5525,Z1568,Z1568⟩,⟨Z2461,(R Z6568 u64 64),Z2461,Z2461⟩,⟨Z3376,Z7424,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,(R (R Z7639 u46 46) u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4938 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),Z5862,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R Z6847 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3841,(R Z7801 u116 116),(R u78 Z263 78)⟩,⟨Z1176,Z5065,Z1176,Z1176⟩,⟨Z2044,(R Z6190 u92 92),Z2044,Z2044⟩,⟨Z2899,(R Z7071 u92 92),Z2899,Z2899⟩⟩,⟨⟨(R u91 Z535 91),Z4134,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z5294,(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨(R Z2266 u60 60),Z6422,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3183 u46 46),(R Z7256 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4560 u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1642 96),Z5562,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2492,Z6630,Z2492,Z2492⟩,⟨Z3427,(R Z7457 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3713,(R Z7677 u64 64),(R u4 Z150 4)⟩,⟨Z1079,(R (R Z4973 u15 15) u79 79),Z1079,Z1079⟩,⟨Z1931,Z5990,Z1931,Z1931⟩,⟨(R u117 Z2749 117),(R Z6916 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3884,(R (R Z7838 u46 46) u116 116),(R u4 Z341 4)⟩,⟨(R u96 Z1210 96),Z5134,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2086 57),Z6253,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),(R Z7114 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4198,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1471,(R Z5353 u106 106),Z1471,Z1471⟩,⟨Z2325,(R Z6489 u64 64),Z2325,Z2325⟩,⟨Z3247,Z7301,Z3247,Z3247⟩⟩,⟨⟨Z864,Z4630,Z864,Z864⟩,⟨(R u65 Z1694 65),Z5685,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6676 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,(R Z7483 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3741,(R Z7712 u92 92),(R u68 Z168 68)⟩,⟨Z1116,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1116,Z1116⟩,⟨Z1965,Z6050,Z1965,Z1965⟩,⟨(R u117 Z2781 117),Z6972,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),Z5171,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2162 u46 46),Z6309,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2952 57),(R Z7162 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z645,Z4288,Z645,Z645⟩,⟨(R (R Z1526 u14 14) u32 32),Z5393,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u78 Z2394 78),Z6537,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3317,(R Z7392 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z911,Z4706,Z911,Z911⟩,⟨Z1761,(R Z5768 u106 106),Z1761,Z1761⟩,⟨Z2611,Z6721,Z2611,Z2611⟩,⟨Z3548,(R (R Z7520 u92 92) u116 116),Z3548,Z3548⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29313 ok29313)
