import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s29688 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 15637749927) (lf 1135006070465789980) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 1116994970223067194) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 6493947546356924235790) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 1369121227842846736) (lf 1080987063388209180) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 101553901350691461298487368) (lf 9371981930616901648462) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9372026984762097385646) (lf 114359142055956) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117110136283283) (lf 1035926877187244037) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136297) (lf 8855473078959908634670) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106587207) (lf 9372026976508780085344) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 990895282449776666) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214813711) (lf 1080980467862077524) (lf 2214813711) (lf 2214813711)) (node (lf 139650796044462) (lf 1008908577555300406) (lf 139650796044462) (lf 139650796044462)) (node (lf 138553297895628) (lf 5682236762817187397644) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326217) (lf 114361826410556) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3293529) (lf 1597587) (lf 1597587)) (node (lf 1400971) (lf 954865381221548060) (lf 1400971) (lf 1400971)) (node (lf 927853687049044106) (lf 927853679464792140) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175145161) (lf 7010555459613533536270) (lf 16175145161) (lf 16175145161))) (node (node (lf 5301985295) (lf 9060139036) (lf 5301985295) (lf 5301985295)) (node (lf 16174686353) (lf 810743596478529582) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353737) (lf 1144030862041104468) (lf 132506252353737) (lf 132506252353737)) (node (lf 958515) (lf 87970996813846) (lf 958515) (lf 958515))) (node (node (lf 1253401) (lf 6040240133) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 837768492777685044) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108004270019068054) (lf 1130512367651176462) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905641107641) (lf 7010609512704666730528) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 188431) (lf 138547525812314) (lf 188431) (lf 188431)) (node (lf 103366442483872) (lf 116554273030198) (lf 103366442483872) (lf 103366442483872)) (node (lf 745551) (lf 5903651734897633214476) (lf 745551) (lf 745551)) (node (lf 3440925) (lf 990906280519008326) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1237127) (lf 3260777) (lf 1237127) (lf 1237127)) (node (lf 96768433094796) (lf 1135019264605519900) (lf 96768433094796) (lf 96768433094796)) (node (lf 990906280989769868) (lf 9371909871923351961676) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 109412288176133264657432618) (lf 7010438369321756573716) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436088337) (lf 139647037456412) (lf 5436088337) (lf 5436088337)) (node (lf 31339638464533) (lf 7896044228741662457902) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 1144031961552732246) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 990896381692985366) (lf 2056371) (lf 2056371))) (node (node (lf 12416393365) (lf 963872583899070522) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 9371873829932193398836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103972048137830297449857048) (lf 138003474497562) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1711436586065756268) (lf 96768163708966) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10773132748219717271556) (lf 1135039056553410672) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13758963909) (lf 1035951066443415606) (lf 13758963909) (lf 13758963909)) (node (lf 1013430876934635680) (lf 96766418878476) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3309873))) (node (node (node (lf 1646725) (lf 3473779) (lf 1646725) (lf 1646725)) (node (lf 105015240155303) (lf 1135023662652096540) (lf 105015240155303) (lf 105015240155303)) (node (lf 113813078204559) (lf 8265105228598277226574) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735143) (lf 90169885884436) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 1035923578652311557) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 954858784554647598) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330785941) (lf 1135030259721961562) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549813) (lf 87971265249306) (lf 16980549813) (lf 16980549813))) (node (node (lf 12483518602) (lf 1144026463994478599) (lf 12483518602) (lf 12483518602)) (node (lf 2072765) (lf 1116991671688183860) (lf 2072765) (lf 2072765)) (node (lf 136904298930329) (lf 138003474776124) (lf 136904298930329) (lf 136904298930329)) (node (lf 140204511772862) (lf 118759067680816) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1035923583082487942) (lf 1008901980485435420) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489772093574) (lf 8486430117691059191866) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16376168612) (lf 7010429358823966933006) (lf 16376168612) (lf 16376168612)) (lf 3440955)))) (node (node (node (node (lf 548883) (lf 3490125) (lf 548883) (lf 548883)) (node (lf 12416589993) (lf 113254932594716) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 8855446063959214129210) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642281) (lf 84671925010446) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450159) (lf 1117019159478976540) (lf 1450159) (lf 1450159)) (node (lf 101553901350691461164236816) (lf 9298276019115222040654) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992432) (lf 5903651740395191353366) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7822230218758660702340) (lf 1080962875676033076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11511308765289750265880) (lf 9372062977818008420398) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 48934106488855) (lf 9298240003512342544486) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050661371723990) (lf 108861986488346) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 4228128791) (lf 117656804606038) (lf 4228128791) (lf 4228128791)) (node (lf 12819308721) (lf 1144016568389681206) (lf 12819308721) (lf 12819308721)) (node (lf 8523620443) (lf 5682263784414951669772) (lf 8523620443) (lf 8523620443)) (node (lf 3178773) (lf 127555966140476) (lf 3178773) (lf 3178773)))) (node (node (node (lf 172037) (lf 3440987) (lf 172037) (lf 172037)) (node (lf 12550758563) (lf 1080966172666970140) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386380) (lf 8265096220299510841420) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136905372803241) (lf 101164599672846) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927820697673220230) (lf 113258757996572) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3959873587) (lf 9297969756748374245422) (lf 3959873587) (lf 3959873587)) (node (lf 8855378520966094717072) (lf 9298167936022699835476) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811091) (lf 91269531746326) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 126452897726518) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 9371783757939645825076) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777753) (lf 1130488178931875862) (lf 1777753) (lf 1777753)) (node (lf 1121531563521802424) (lf 103364830920736) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6509830173) (lf 1117015861816655968) (lf 6509830173) (lf 6509830173)) (node (lf 14161584323) (lf 1008923970718318646) (lf 14161584323) (lf 14161584323)) (node (lf 1040471) (lf 990876589812301836) (lf 1040471) (lf 1040471)) (node (lf 3211553) (lf 8560262142076933308496) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335879) (lf 3539307) (lf 335879) (lf 335879)) (node (lf 1433647) (lf 113255738097692) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 9298167931624653324364) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056395) (lf 6789095454835348815892) (lf 2056395) (lf 2056395))) (node (node (lf 11879456911) (lf 810743599498428462) (lf 11879456911) (lf 11879456911)) (node (lf 93091568007182266614972436) (lf 9150422825756193669166) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1744981) (lf 9371954913417183887446) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 990906277297782806) (lf 8389599349) (lf 8389599349))) (node (node (lf 14564139161) (lf 1080966174076698682) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860085) (lf 8486457135990288580660) (lf 68723570860085) (lf 68723570860085)) (node (lf 119311441764505) (lf 138003474546720) (lf 119311441764505) (lf 119311441764505)) (node (lf 14020088513050675347516) (lf 990895283255083046) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12148088997) (lf 1144050653250650119) (lf 12148088997) (lf 12148088997)) (node (lf 1630279) (lf 1144037459110920246) (lf 1630279) (lf 1630279)) (node (lf 1013430876934635680) (lf 7969840193544191967244) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3424565))) (node (node (node (lf 1384601) (lf 3375481) (lf 1384601) (lf 1384601)) (node (lf 131403519221903) (lf 1035945568885194780) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 1008919572671840334) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735087) (lf 7010555462912068419604) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 1116988374025961518) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 8265105211006091182126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771141) (lf 1144040757645852762) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523817079) (lf 91269800181786) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888236557) (lf 1035941173053407310) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 9150593965840568942644) (lf 69823216705591) (lf 69823216705591)) (node (lf 9150562459341049888920) (lf 1130522266477199422) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3195139) (lf 103366441533496) (lf 3195139) (lf 3195139))) (node (node (lf 3288670247) (lf 1135002771930857500) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 954865381624414266) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 5903633721598635327502) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244349)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 3154468899) (lf 123151745204252) (lf 3154468899) (lf 3154468899)) (node (lf 5302231115) (lf 9371981919621785370682) (lf 5302231115) (lf 5302231115)) (node (lf 16175145191) (lf 7010483402019495477262) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000833945388945089052676) (lf 116557158711303) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702673) (lf 1144046255204073500) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573321) (lf 8265105231896812109908) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191877809) (lf 7010456384819777716246) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3691192343) (lf 1144013270325116980) (lf 3691192343) (lf 3691192343)) (node (lf 16711622837) (lf 954862082686631988) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748119) (lf 9372063014101892137072) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164312) (lf 14765211674) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 516129) (lf 1144031961552699397) (lf 516129) (lf 516129)) (node (lf 12685090977) (lf 1144026463994478646) (lf 12685090977) (lf 12685090977)) (node (lf 794711) (lf 7010429357724455305228) (lf 794711) (lf 794711)) (node (lf 3293461) (lf 118760007204926) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 12684976293) (lf 927853678659469340) (lf 12684976293) (lf 12684976293)) (node (lf 121509793849541) (lf 9298113888429124780108) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007725) (lf 107761669537806) (lf 1007725) (lf 1007725))) (node (node (lf 1140973581) (lf 123151744991237) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 963865983540707374) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 9372026969911710318676) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 7010591492808599076886) (lf 2023669) (lf 2023669))) (node (node (lf 3825475609) (lf 136348502523958) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559963) (lf 8265060178308352278580) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882121) (lf 10067140630) (lf 66526426882121) (lf 66526426882121)) (node (lf 1024123) (lf 118757993938976) (lf 1024123) (lf 1024123))) (node (node (lf 123156108083344) (lf 1144037459715145824) (lf 123156108083344) (lf 123156108083344)) (node (lf 1613893) (lf 1135024762163740726) (lf 1613893) (lf 1613893)) (node (lf 6510288929) (lf 7010483400919983849484) (lf 6510288929) (lf 6510288929)) (node (lf 3260709) (lf 14765719640) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869320014184452) (lf 3441009) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 1117005965339246620) (lf 34637770711055) (lf 34637770711055)) (node (lf 43435743043599) (lf 9372062994310682837068) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389533805) (lf 84672327663636) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940557) (lf 837765197262700590) (lf 14026940557) (lf 14026940557)) (node (lf 103915996995749) (lf 7896125293534955274286) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308436063486623812) (lf 9298239994716249522262) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566517) (lf 127553416003606) (lf 8389566517) (lf 8389566517))) (node (node (lf 6107144219) (lf 1135009369605242938) (lf 6107144219) (lf 6107144219)) (node (lf 12685107381) (lf 8486466143189543338036) (lf 12685107381) (lf 12685107381)) (node (lf 136903762043081) (lf 11140882470) (lf 136903762043081) (lf 136903762043081)) (node (lf 1139548161054572732) (lf 108862791794726) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 30239724216359) (lf 1144052852877934716) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 1144050653250650166) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443580613) (lf 990899679556829196) (lf 16443580613) (lf 16443580613)) (lf 3424567))) (node (node (node (lf 1138699) (lf 3473785) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 1144031961552699420) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 1144027563506221134) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 990893083023835156) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 1144009971790233646) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 1080959575597465646) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206549) (lf 1135043453861691482) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523800679) (lf 6936804518712649908250) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537051025421) (lf 1135020364855738446) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309039) (lf 9371981916323250487348) (lf 4228309039) (lf 4228309039)) (node (lf 123709890928845) (lf 16845946950) (lf 123709890928845) (lf 123709890928845)) (node (lf 3514795) (lf 118759604551736) (lf 3514795) (lf 3514795))) (node (node (lf 3825541157) (lf 927840484519739420) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 8265105217603160948794) (lf 5973286981) (lf 5973286981)) (node (lf 135805324288167) (lf 6936651389728249266190) (lf 135805324288167) (lf 135805324288167)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 3959775243) (lf 138546787041308) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 9372062984415078187066) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404841) (lf 90169483231246) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13758505101) (lf 98964972404764) (lf 13758505101) (lf 13758505101)) (node (lf 1450129) (lf 810743594062610478) (lf 1450129) (lf 1450129)) (node (lf 123709085556937) (lf 1035944469373599828) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507124760752) (lf 6789122477532624715798) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 83573018345606) (lf 112159112134710) (lf 83573018345606) (lf 83573018345606)) (node (lf 16711622809) (lf 1035926877187260468) (lf 16711622809) (lf 16711622809)) (node (lf 118211661586583) (lf 1130485979371716622) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 91270202834976) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4228079631) (lf 126452897726554) (lf 4228079631) (lf 4228079631)) (node (lf 104466222612656) (lf 1080977167783411766) (lf 104466222612656) (lf 104466222612656)) (node (lf 6107619407) (lf 6124994649384040972300) (lf 6107619407) (lf 6107619407)) (node (lf 3227927) (lf 7969930296323065118788) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3424615) (lf 188423) (lf 188423)) (node (lf 11879620749) (lf 1008918473160097820) (lf 11879620749) (lf 11879620749)) (node (lf 121510062301325) (lf 8486466156383682871372) (lf 121510062301325) (lf 121510062301325)) (node (lf 909355) (lf 114358739402766) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 131950455947292) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 1135002771930923054) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 1035945568885227606) (lf 6107586627) (lf 6107586627)) (node (lf 2056439) (lf 7969840199041750106134) (lf 2056439) (lf 2056439))) (node (node (lf 10805780631) (lf 918836587625283642) (lf 10805780631) (lf 10805780631)) (node (lf 102816351084699) (lf 927840485325258804) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769417) (lf 1130506870898262042) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072827) (lf 7010609514903689986084) (lf 2072827) (lf 2072827))) (node (node (lf 12013838499) (lf 1135033558256893957) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 131948912263222) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890961569) (lf 90169349013516) (lf 123709890961569) (lf 123709890961569)) (lf 3457327))) (node (node (node (lf 1646727) (lf 3539313) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122137102) (lf 1008922871206674460) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 8486457150283939741774) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211047) (lf 7674566191972782178324) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 954858787440328750) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 8265069182209072152622) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486509076) (lf 9372081014206750490710) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712114389) (lf 7010483408616565243930) (lf 16712114389) (lf 16712114389))) (node (node (lf 6107389979) (lf 954875280114745420) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021045) (lf 9371909858729212428340) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709622493337) (lf 1130507972423172152) (lf 123709622493337) (lf 123709622493337)) (node (lf 14093884496544902529086) (lf 101166881374256) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 127005338427555) (lf 927837185984806940) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023109831) (lf 8265060181606887161914) (lf 127008023109831) (lf 127008023109831)) (node (lf 16376463556) (lf 127552744914956) (lf 16376463556) (lf 16376463556)) (lf 3277113))) (node (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 136347495645212) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434513) (lf 9298167932724164952142) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 990895282047123476) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980732527781374738436) (lf 837768495797583924) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730988573316399126) (lf 8855446057362144362542) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9002984002601856041108) (lf 9298194964217533874272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798647) (lf 7010609509406131847194) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537050976269) (lf 1035944469373550597) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819325103) (lf 9372080995515052818484) (lf 12819325103) (lf 12819325103)) (node (lf 1135030266232471756) (lf 16846094424) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3211529) (lf 107764756545596) (lf 3211529) (lf 3211529))) (node (node (lf 7046897705) (lf 1008905279020367900) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 9371909862027747311674) (lf 7047159881) (lf 7047159881)) (node (lf 1108016365787996326) (lf 82472901722126) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3293509))))) (node (node (node (node (node (lf 155655) (lf 3375437) (lf 155655) (lf 155655)) (node (lf 11879653541) (lf 1144013269854748700) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 1135009369000984634) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 6789095451536813932558) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 1369155862660497448) (lf 1117015860944044060) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 101553310987325458780586000) (lf 9150666037728258162766) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 118757188632596) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 1035926879268028468) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524279136281) (lf 9298239972726016966702) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106587159) (lf 9298276029010826690656) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783975) (lf 103364428267546) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228128795) (lf 1117009263874179079) (lf 4228128795) (lf 4228128795)) (node (lf 12819341497) (lf 1080966172666970166) (lf 12819341497) (lf 12819341497)) (node (lf 1135030266232471756) (lf 6124958620587021942796) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3195149) (lf 118759872987196) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3342681) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 963872580610506780) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 9371873843126332932172) (lf 1679437) (lf 1679437)) (node (lf 16712016073) (lf 7674638246268285353998) (lf 16712016073) (lf 16712016073))) (node (node (lf 113811198713999) (lf 102258473926661) (lf 113811198713999) (lf 113811198713999)) (node (lf 1466419) (lf 8264952088618760306734) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 8486511196778003169364) (lf 132506252353681) (lf 132506252353681)) (node (lf 974947) (lf 90170020102166) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 8926216246) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 8264979113515059462196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076770979996205891734) (lf 16845488142) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136904835801273) (lf 7674692299359418548256) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 516119) (lf 139646903238746) (lf 516119) (lf 516119)) (node (lf 4765294659) (lf 1008922871206674486) (lf 4765294659) (lf 4765294659)) (node (lf 1040475) (lf 6789095450437302304780) (lf 1040475) (lf 1040475)) (node (lf 3473693) (lf 114362497499206) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1368199) (lf 3309929) (lf 1368199) (lf 1368199)) (node (lf 103365905563788) (lf 1144026463994478620) (lf 103365905563788) (lf 103365905563788)) (node (lf 990904631520952460) (lf 1080976068271882316) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056431) (lf 990874391325884436) (lf 2056431) (lf 2056431))) (node (node (lf 5436219409) (lf 810743593928343557) (lf 5436219409) (lf 5436219409)) (node (lf 33538661720085) (lf 837765194242801710) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 8855446079352376918102) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 104463671476246) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 102263507599418) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 7896161325630509187124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622509781) (lf 10335576090) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020088513050675347516) (lf 6936804525309719674918) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1315079681179164676) (lf 1144046255673950320) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 14295834821) (lf 1080987063388209206) (lf 14295834821) (lf 14295834821)) (node (lf 123709823844512) (lf 6936804511016068513804) (lf 123709823844512) (lf 123709823844512)) (lf 3326257))) (node (node (node (lf 1253521) (lf 3506547) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 1144030862041055260) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 8855401038958056620110) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927759) (lf 6789149498030877360148) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 1080959575597105157) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 8265096203806836424750) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510599237829) (lf 1144037459110920282) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007253) (lf 90170288537626) (lf 2007253) (lf 2007253))) (node (node (lf 102264984453258) (lf 963883579015348302) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564735) (lf 1135006070466101300) (lf 1564735) (lf 1564735)) (node (lf 9150593986187843240136) (lf 12617277500) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 140204511707326) (lf 14765391920) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1035923583015338118) (lf 1035923578652311580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489704943750) (lf 8855364999165921312826) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 990873291411587086) (lf 1892455) (lf 1892455)) (lf 3473723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 116553870131228) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 9150593969139103825978) (lf 15638077641) (lf 15638077641)) (node (lf 13282160193960348811304) (lf 6125039686479826386958) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 1135033558256893980) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573325) (lf 9372062995410194464846) (lf 123709085573325) (lf 123709085573325)) (node (lf 111225344864161882050265136) (lf 6125012669280108625942) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 954862087049461892) (lf 1116991672560844852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511308765289616048152) (lf 9372080992216517935150) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 5839052823) (lf 9372026979807314968678) (lf 5839052823) (lf 5839052823)) (node (lf 2039929) (lf 990906277566218266) (lf 2039929) (lf 2039929))) (node (node (lf 270359) (lf 1080981567239487574) (lf 270359) (lf 270359)) (node (lf 12819308705) (lf 954875276826345526) (lf 12819308705) (lf 12819308705)) (node (lf 794715) (lf 5903624713299868942348) (lf 794715) (lf 794715)) (node (lf 3195157) (lf 107764890763326) (lf 3195157) (lf 3195157)))) (node (node (node (lf 303109) (lf 3473755) (lf 303109) (lf 303109)) (node (lf 12550758539) (lf 1116994970222805020) (lf 12550758539) (lf 12550758539)) (node (lf 12249124496039062568972) (lf 8486457149184428113996) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9150666052579047833768) (lf 7010609502809062080526) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7600842263877932630150) (lf 116557158711324) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3691405347) (lf 9371756733043346669614) (lf 3691405347) (lf 3691405347)) (node (lf 8855446076609906966672) (lf 9371954912317672259668) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811059) (lf 7010555464011580047382) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 131950321729590) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124557991190806554) (lf 7822338320538517733428) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287348821) (lf 1130494776001740822) (lf 53332287348821) (lf 53332287348821)) (node (lf 9187586568371679461560) (lf 104464342564896) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10625756950164750401552) (lf 1117015860944044039) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624729795) (lf 1035945568885194806) (lf 13624729795) (lf 13624729795)) (node (lf 1040463) (lf 84671790792716) (lf 1040463) (lf 1040463)) (node (lf 3244321) (lf 118761215164496) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598023) (lf 3285391) (lf 598023) (lf 598023)) (node (lf 34637904994343) (lf 1008919572671741980) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436465223) (lf 8855473095452583051340) (lf 5436465223) (lf 5436465223)) (node (lf 2056363) (lf 6936669407425293664276) (lf 2056363) (lf 2056363))) (node (node (lf 14026940559) (lf 95666437537838) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 9297996778346138517550) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369429) (lf 9298194958719975735382) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131093) (lf 114359276273686) (lf 8121131093) (lf 8121131093))) (node (node (lf 7969822190145161576596) (lf 1080966174210916410) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570860061) (lf 8855392017465150701620) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709622509769) (lf 10738229280) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436585663037500) (lf 103365233573926) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1384613) (lf 1144052852273938437) (lf 1384613) (lf 1384613)) (node (lf 56630151028807) (lf 1144040757645852726) (lf 56630151028807) (lf 56630151028807)) (node (lf 843875) (lf 990895281510252556) (lf 843875) (lf 843875)) (lf 3506485))) (node (node (node (lf 1646745) (lf 3408249) (lf 1646745) (lf 1646745)) (node (lf 105015105904807) (lf 1080981565829988380) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071971074416656526) (lf 1080977167783510094) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7449731119) (lf 96766955749396) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 1116988374160179246) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 8855401021365870575662) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307415701) (lf 1117024657037197402) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147495) (lf 6936768489915630878746) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477275) (lf 1080977169327194190) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228341807) (lf 9298167918430513791028) (lf 4228341807) (lf 4228341807)) (node (lf 9150593986187843141784) (lf 12751495230) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3260675) (lf 104465953177656) (lf 3260675) (lf 3260675))) (node (node (lf 3825541159) (lf 1144009971319816220) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 8265096210403906191418) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 6124994650483552600078) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277117)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 126450682740764) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 9298239979323086733370) (lf 6107537483) (lf 6107537483)) (node (lf 16712016103) (lf 7674566188674247294990) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887797105876965343236) (lf 136348368306183) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686383) (lf 1135043453861691420) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353743) (lf 9298122900026426048596) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506789224625) (lf 7674539171474529533974) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5838921751) (lf 1144013269854748679) (lf 5838921751) (lf 5838921751)) (node (lf 136901614280873) (lf 963869282075590708) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804250415303) (lf 9372081028500401651824) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164280) (lf 127553684439066) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812127759) (lf 1144031961552699399) (lf 1812127759) (lf 1812127759)) (node (lf 12685025441) (lf 963883575726948406) (lf 12685025441) (lf 12685025441)) (node (lf 8523620431) (lf 7231790286609372577804) (lf 8523620431) (lf 8523620431)) (node (lf 3326229) (lf 14765506622) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 11476967565) (lf 954875276826345500) (lf 11476967565) (lf 11476967565)) (node (lf 121509793849485) (lf 9371900864724097204300) (lf 121509793849485) (lf 121509793849485)) (node (lf 893003) (lf 990900779202691086) (lf 893003) (lf 893003))) (node (node (lf 2214731791) (lf 123154362794012) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 95663551856686) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 9298276022413756923988) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 101165136543766) (lf 2056437) (lf 2056437))) (node (node (lf 5972959257) (lf 138547391594550) (lf 5972959257) (lf 5972959257)) (node (lf 103916399648923) (lf 9298077846437966217268) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426882073) (lf 16845553686) (lf 66526426882073) (lf 66526426882073)) (node (lf 1040507) (lf 14765260832) (lf 1040507) (lf 1040507))) (node (node (lf 1335331) (lf 1080990361923141637) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 1144031961552699446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510223393) (lf 7969714092754625363980) (lf 6510223393) (lf 6510223393)) (node (lf 3309863) (lf 15571058792) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187975) (lf 3457393) (lf 1187975) (lf 1187975)) (node (lf 91276186993368266130636814) (lf 1135020364117164060) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5302181903) (lf 9372081008709192351820) (lf 5302181903) (lf 5302181903)) (node (lf 7584194637) (lf 6789122476433113088020) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879587985) (lf 918829990421299246) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995733) (lf 7822347324439237607470) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544182333624451366932) (lf 9372026971011221946454) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852433461) (lf 6125039693076896153626) (lf 7852433461) (lf 7852433461))) (node (node (lf 32437539397643) (lf 1135009369739460666) (lf 32437539397643) (lf 32437539397643)) (node (lf 1548475) (lf 8855401024664405458996) (lf 1548475) (lf 1548475)) (node (lf 136903762043033) (lf 16845684774) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104999932092) (lf 114360350015526) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 56628540203047) (lf 810743593928343580) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486189767) (lf 1144052852273938486) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443580581) (lf 114358605185036) (lf 16443580581) (lf 16443580581)) (lf 3473719))) (node (node (node (lf 1006739467) (lf 3539321) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 123151745499164) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412365) (lf 8486511193479468286030) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194287) (lf 101165002326036) (lf 16175194287) (lf 16175194287))) (node (node (lf 46731190509587) (lf 98964972421172) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307581975) (lf 1135002771931217966) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406084) (lf 1144050653250650202) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800663) (lf 7010591495007622332442) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888187405) (lf 1144027563506122757) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216672815) (lf 9298239976024551850036) (lf 69823216672815) (lf 69823216672815)) (node (lf 139103322218709) (lf 13959454800) (lf 139103322218709) (lf 139103322218709)) (node (lf 3547567) (lf 14765457464) (lf 3547567) (lf 3547567))) (node (node (lf 7046766629) (lf 954862082686615580) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 8486466146488078221370) (lf 7047028805) (lf 7047028805)) (node (lf 128108608413863) (lf 7010438366023221690382) (lf 128108608413863) (lf 128108608413863)) (lf 3195205)))) (node (node (node (node (lf 1335435) (lf 3211609) (lf 1335435) (lf 1335435)) (node (lf 1433771) (lf 139646432886812) (lf 1433771) (lf 1433771)) (node (lf 13758980235) (lf 9372080998813587701818) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 6936723447322287325198) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918813498284261508) (lf 98959536390151) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1974449) (lf 6862999539014284247086) (lf 1974449) (lf 1974449)) (node (lf 132506252353741) (lf 1080980466318393428) (lf 132506252353741) (lf 132506252353741)) (node (lf 132506722107568) (lf 6936696430122569564182) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 963853893275631750) (lf 113258623778870) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1116994424494424216) (lf 1080962874132054068) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 135804116066455) (lf 1130488178395004942) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775325369) (lf 7674638256163890004000) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 221199) (lf 131950321729626) (lf 221199) (lf 221199)) (node (lf 104466222612640) (lf 1117005965339246646) (lf 104466222612640) (lf 104466222612640)) (node (lf 8523571287) (lf 7010438364923710062604) (lf 8523571287) (lf 8523571287)) (node (lf 3277079) (lf 8560226106682844512324) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (node (lf 12685025421) (lf 1035940071326973980) (lf 12685025421) (lf 12685025421)) (node (lf 121509793800333) (lf 8855401037858544992332) (lf 121509793800333) (lf 121509793800333)) (node (lf 811083) (lf 118756785979406) (lf 811083) (lf 811083))) (node (node (lf 3288473613) (lf 136348502523932) (lf 3288473613) (lf 3288473613)) (node (lf 33538661834773) (lf 1144009971319881774) (lf 33538661834773) (lf 33538661834773)) (node (lf 6107586579) (lf 1080981565830021206) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 990895282181341206) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 927843786745823290) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 8855364995867386429492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103971162662587912732344344) (lf 1130507970409906202) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089211) (lf 103365099356196) (lf 2089211) (lf 2089211))) (node (node (lf 11476983971) (lf 1135033558995271782) (lf 11476983971) (lf 11476983971)) (node (lf 13758931139) (lf 136347495645238) (lf 13758931139) (lf 13758931139)) (node (lf 123709890896033) (lf 7010510422517748121612) (lf 123709890896033) (lf 123709890896033)) (lf 3522863))) (node (node (node (lf 1187973) (lf 3359091) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 1035944469373550620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967751) (lf 8855392031758801862734) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523751535) (lf 990879888884105236) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111379) (lf 954858787574546478) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 9150512897748741242926) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237843) (lf 1035951066443415642) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712114357) (lf 7674566195271317061658) (lf 16712114357) (lf 16712114357))) (node (node (lf 102264984453258) (lf 1035940071326973957) (lf 102264984453258) (lf 102264984453258)) (node (lf 16980091067) (lf 1008905279020679220) (lf 16980091067) (lf 16980091067)) (node (lf 136903762026697) (lf 1130512370469748792) (lf 136903762026697) (lf 136903762026697)) (node (lf 140204310388927) (lf 103365904662576) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 783718705347707014) (lf 954858784151683100) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7896134315035445444742) (lf 7822347331036307374138) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16376463524) (lf 5682263785514463297550) (lf 16376463524) (lf 16376463524)) (lf 3309881))) (node (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 138546787336220) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418185) (lf 9371954909019137376334) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718415) (lf 103364025614356) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840614172431630340) (lf 927840488210939956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 9150593962542034059310) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 9371981940512506298464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 7231970438291049119770) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478020867438799962132) (lf 1035944471454072916) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 17114325179) (lf 927843783054671926) (lf 17114325179) (lf 17114325179)) (node (lf 123160135106764) (lf 1802339) (lf 123160135106764) (lf 123160135106764)) (node (lf 3227913) (lf 7969885255928744820796) (lf 3227913) (lf 3227913))) (node (node (lf 11342766245) (lf 1035926877187244060) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 1008908577555562554) (lf 13490512069) (lf 13490512069)) (node (lf 1071984270166769830) (lf 5903651735997144842254) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3211591))))) (node (node (node (node (node (lf 548871) (lf 3440973) (lf 548871) (lf 548871)) (node (lf 12416524453) (lf 102258474139676) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 1144016568389943354) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243913) (lf 7010456380421731205134) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 1135030259721961500) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901350691461298487312) (lf 9298239990318203011150) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129454063665) (lf 14765162516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 810731505810817156) (lf 1035926879402246196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 9372026949020989390894) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5973401671) (lf 9372063005305799114848) (lf 5973401671) (lf 5973401671)) (node (lf 17114783959) (lf 104463939911706) (lf 17114783959) (lf 17114783959))) (node (node (lf 270363) (lf 1135023663256404052) (lf 270363) (lf 270363)) (node (lf 12819341489) (lf 1116994970222805046) (lf 12819341489) (lf 12819341489)) (node (lf 6510305367) (lf 7010402336126691033100) (lf 6510305367) (lf 6510305367)) (node (lf 3244301) (lf 1044956072446328892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 102260621656092) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 7896161338824648720460) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016041) (lf 96766553096206) (lf 16712016041) (lf 16712016041))) (node (node (lf 113811198697611) (lf 102258473926663) (lf 113811198697611) (lf 113811198697611)) (node (lf 3691421747) (lf 8486313017503677579310) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906966728) (lf 8855446078252865290324) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974931) (lf 6494001593950499291158) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 126450682740741) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 8855274923874838855732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108004270018969750) (lf 675621314609987604) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1121531563521933528) (lf 7969840204539308245024) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 516111) (lf 139647037456474) (lf 516111) (lf 516111)) (node (lf 13356277955) (lf 1080980466318344246) (lf 13356277955) (lf 13356277955)) (node (lf 8523538511) (lf 6936669403027247153164) (lf 8523538511) (lf 8523538511)) (node (lf 3490077) (lf 14765572166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (node (lf 103365502861452) (lf 954876376337989660) (lf 103365502861452) (lf 103365502861452)) (node (lf 990906280989720716) (lf 1135019264605634636) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1958091) (lf 82473304375316) (lf 1958091) (lf 1958091))) (node (node (lf 9731956877) (lf 810743599364210734) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 8264979110216524578862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 9150593984532266614870) (lf 14430134419) (lf 14430134419)) (node (lf 1126035163149123762) (lf 990900779739562006) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 12416458905) (lf 102263641817146) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 954862083089530932) (lf 1548349) (lf 1548349)) (node (lf 119311441764553) (lf 16845586458) (lf 119311441764553) (lf 119311441764553)) (node (lf 1711436586065756220) (lf 101166210285606) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12148056227) (lf 1144046255808168048) (lf 12148056227) (lf 12148056227)) (node (lf 14295867589) (lf 1117015860944044086) (lf 14295867589) (lf 14295867589)) (node (lf 123709823778976) (lf 101164465455116) (lf 123709823778976) (lf 123709823778976)) (lf 3375413))) (node (node (node (lf 1384593) (lf 3539315) (lf 1384593) (lf 1384593)) (node (lf 131403519221927) (lf 117653784674332) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074416656582) (lf 9298122896727891165262) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7449927727) (lf 6936723450620822208532) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 1080959577006932014) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 8855392014166615818286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007239381) (lf 1080990361923141722) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007221) (lf 6789149501329412243482) (lf 2007221) (lf 2007221))) (node (node (lf 102264984453258) (lf 113258758094926) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638576148527) (lf 1144013269855060020) (lf 34638576148527) (lf 34638576148527)) (node (lf 8265118743802991411352) (lf 12617474108) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1148555360443678910) (lf 7010609525898806263864) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1384489) (lf 1080959575597105180) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 9298086856935755857978) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 81373390077966) (lf 57731273252903) (lf 57731273252903)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 117653515976732) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 9298167921729048674362) (lf 15638143177) (lf 15638143177)) (node (lf 13282196222757367775272) (lf 6493974567954688507918) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 1144040757645852700) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595533) (lf 9372081009808703979598) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510795824) (lf 6493947550754970746902) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 954862087250813060) (lf 1116991671687872519) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622761) (lf 837768490630168628) (lf 12416622761) (lf 12416622761)) (node (lf 103367511405016791359471638) (lf 9372063008604333998182) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66528440164409) (lf 114359544709146) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 4228128783) (lf 1080981567373705302) (lf 4228128783) (lf 4228128783)) (node (lf 12819243169) (lf 963882476215304246) (lf 12819243169) (lf 12819243169)) (node (lf 6510272591) (lf 6789068428839538032652) (lf 6510272591) (lf 6510272591)) (node (lf 3227925) (lf 108864402407486) (lf 3227925) (lf 3227925)))) (node (node (node (lf 565253) (lf 3490139) (lf 565253) (lf 565253)) (node (lf 11879669925) (lf 1135009369000722460) (lf 11879669925) (lf 11879669925)) (node (lf 121510062301387) (lf 8855392030659290234956) (lf 121510062301387) (lf 121510062301387)) (node (lf 909421) (lf 103363622961166) (lf 909421) (lf 909421))) (node (node (lf 927837190414786694) (lf 117656804573212) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550840499) (lf 837765192095285294) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906933904) (lf 9150666041026793046100) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 679987) (lf 96767089967126) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 131950455947318) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559987) (lf 7896125296833490157620) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526426882133) (lf 1130500273559961622) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531562716496056) (lf 990906277968871456) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15100813465) (lf 1117015861950873696) (lf 15100813465) (lf 15100813465)) (node (lf 14161600707) (lf 1080981565829988406) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 6789122472035066576908) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 14765654096) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598033) (lf 3375473) (lf 598033) (lf 598033)) (node (lf 26941189316623) (lf 1035941170838618140) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 9371981929517390020684) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 7674539170375017906196) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 95666571755566) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740197) (lf 9371783754641110941742) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 9371981935014948159574) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131061) (lf 118757322850326) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 1116994971095728186) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 9371900851529957670964) (lf 68723570810909) (lf 68723570810909)) (node (lf 136904298930391) (lf 16845635616) (lf 136904298930391) (lf 136904298930391)) (node (lf 139105000128732) (lf 990896382766727206) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1482917) (lf 1144052852743716988) (lf 1482917) (lf 1482917)) (node (lf 56630687948871) (lf 1135039055815114806) (lf 56630687948871) (lf 56630687948871)) (node (lf 811075) (lf 103363488743436) (lf 811075) (lf 811075)) (lf 3522869))) (node (node (node (lf 1646761) (lf 3424633) (lf 1646761) (lf 1646761)) (node (lf 96218744414351) (lf 1117010363385823260) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071971074416623758) (lf 1117005965339344974) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175194343) (lf 6936804515414115024916) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 1135002772535476270) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930791) (lf 9371909855430677545006) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771093) (lf 1135039055815114842) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147479) (lf 7010555466210603302938) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 1117005965339246599) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705583) (lf 9371954894725486215220) (lf 69823216705583) (lf 69823216705583)) (node (lf 9150593986187708924056) (lf 16845881406) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3416479) (lf 107764488110136) (lf 3416479) (lf 3416479))) (node (node (lf 7046766631) (lf 98959670804508) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 8855392020763685584954) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777095) (lf 6493929531958414721038) (lf 131407277777095) (lf 131407277777095)) (lf 3309885)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 3154468875) (lf 131948911968284) (lf 3154468875) (lf 3154468875)) (node (lf 6107553867) (lf 9372026955618059157562) (lf 6107553867) (lf 6107553867)) (node (lf 15638257865) (lf 990879888481452046) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887797112474236461060) (lf 95666437472284) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1450153) (lf 1144050653250650140) (lf 1450153) (lf 1450153)) (node (lf 123709085573265) (lf 9371909876321398472788) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507124957392) (lf 990876590483390486) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 84023517546404981246148614) (lf 102263507337270) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136901614280857) (lf 98962086740020) (lf 136901614280857) (lf 136901614280857)) (node (lf 119311441649815) (lf 9372081032898448162936) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 90170691190816) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228079639) (lf 1144031962157006934) (lf 4228079639) (lf 4228079639)) (node (lf 12416589985) (lf 113255738097718) (lf 12416589985) (lf 12416589985)) (node (lf 794703) (lf 990873291277369356) (lf 794703) (lf 794703)) (node (lf 3162391) (lf 127556100358206) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1613957) (lf 3359079) (lf 1613957) (lf 1613957)) (node (lf 12684976269) (lf 963882476215304220) (lf 12684976269) (lf 12684976269)) (node (lf 121510062301381) (lf 963882476483821644) (lf 121510062301381) (lf 121510062301381)) (node (lf 892971) (lf 108861181181966) (lf 892971) (lf 892971))) (node (node (lf 3288473615) (lf 126450682527749) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 1008901980485500974) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 9372081013107238862932) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 7010609507207108591638) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 138547525812278) (lf 5973155865) (lf 5973155865)) (node (lf 103916399583387) (lf 9371864822732938641460) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769429) (lf 1130491477735243802) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007707) (lf 127554087092256) (lf 1007707) (lf 1007707))) (node (node (lf 2617548835) (lf 1117019160351539302) (lf 2617548835) (lf 2617548835)) (node (lf 11953868501719538221060) (lf 123151745499190) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 53332287299617) (lf 990879888347234316) (lf 53332287299617) (lf 53332287299617)) (lf 3408175))) (node (node (node (lf 1253511) (lf 3482023) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 1144027563506122780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364581849158054887438) (lf 954876376740692046) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389501005) (lf 6936696429023057936404) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027071633) (lf 927837189676056622) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 7896134300734210031662) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486623764) (lf 9298276023513268551766) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980582645) (lf 6789122479731647971354) (lf 16980582645) (lf 16980582645))) (node (node (lf 50031738724379) (lf 1144016568860000314) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091067) (lf 9150548929844295155764) (lf 16980091067) (lf 16980091067)) (node (lf 123709622493385) (lf 1130512369932877872) (lf 123709622493385) (lf 123709622493385)) (node (lf 1139548161054572732) (lf 14765309990) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88858040197222780681601030) (lf 95661135872028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 7822338323837052616762) (lf 127008023060679) (lf 127008023060679)) (node (lf 15637979301) (lf 118756651761676) (lf 15637979301) (lf 15637979301)) (lf 3522871))) (node (node (node (lf 1812045835) (lf 3187075) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 126450683035676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 8855446074954330406990) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 7010609506107596963860) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801187861) (lf 98965106638900) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 1144009971320176686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 1144052852273938522) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800631) (lf 990893083426488346) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537319477269) (lf 1144027564110495822) (lf 33537319477269) (lf 33537319477269)) (node (lf 8523341879) (lf 9372026952319524274228) (lf 8523341879) (lf 8523341879)) (node (lf 139103322218701) (lf 16846028880) (lf 139103322218701) (lf 139103322218701)) (node (lf 3383707) (lf 990896384243122236) (lf 3383707) (lf 3383707))) (node (node (lf 3825606697) (lf 963869282075574300) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 8855401027962940342330) (lf 5973352521) (lf 5973352521)) (node (lf 135805189808295) (lf 7305586271203111387150) (lf 135805189808295) (lf 135805189808295)) (lf 3227973)))) (node (node (node (node (lf 1597579) (lf 3227993) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 918836583665713180) (lf 1400995) (lf 1400995)) (node (lf 13893198019) (lf 7822347340931912024140) (lf 13893198019) (lf 13893198019)) (node (lf 136904835915945) (lf 7010510423617259749390) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 98965106622492) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 7822230230848925761582) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556881) (lf 1117009263874228308) (lf 123709085556881) (lf 123709085556881)) (node (lf 974965) (lf 7010483406417541988374) (lf 974965) (lf 974965))) (node (node (lf 117657945956486) (lf 116557158711350) (lf 117657945956486) (lf 117657945956486)) (node (lf 1531963) (lf 1144013269854765108) (lf 1531963) (lf 1531963)) (node (lf 1108004270019068102) (lf 1130491476929937422) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905641238745) (lf 96767761055776) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 516123) (lf 136348368306266) (lf 516123) (lf 516123)) (node (lf 104466222547104) (lf 1135020364117164086) (lf 104466222547104) (lf 104466222547104)) (node (lf 745559) (lf 990874390789013516) (lf 745559) (lf 745559)) (node (lf 3293463) (lf 8560262135479863541828) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3539303) (lf 581639) (lf 581639)) (node (lf 12684927117) (lf 1080976068271767580) (lf 12684927117) (lf 12684927117)) (node (lf 990906280989769924) (lf 9150548943038434689100) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 811051) (lf 14765113358) (lf 811051) (lf 811051))) (node (node (lf 5435957261) (lf 138547525812252) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286629) (lf 7600896323561772761134) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430150867) (lf 1117010363385856086) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 103364159832086) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 927843786880041018) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 9150512901047276126260) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103972048106303450790821912) (lf 1130517866014703642) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056379) (lf 104464611000356) (lf 2056379) (lf 2056379))) (node (node (lf 12013854883) (lf 1144040757645852677) (lf 12013854883) (lf 12013854883)) (node (lf 14295802051) (lf 138546787336246) (lf 14295802051) (lf 14295802051)) (node (lf 123709622460577) (lf 91268860657676) (lf 123709622460577) (lf 123709622460577)) (lf 3211569))) (node (node (node (lf 1253509) (lf 3391859) (lf 1253509) (lf 1253509)) (node (lf 105015240155307) (lf 1080980466318344220) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858267791) (lf 9371900865823608832078) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 87970862596116) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 963865986829303854) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 9298086850338686091310) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 1080987063388209242) (lf 119311307530437) (lf 119311307530437)) (node (lf 2072821) (lf 7969714100451206758426) (lf 2072821) (lf 2072821))) (node (node (lf 10403070090) (lf 1080976069681348684) (lf 10403070090) (lf 10403070090)) (node (lf 1548469) (lf 1035926877187555380) (lf 1548469) (lf 1548469)) (node (lf 136903762026649) (lf 12348842040) (lf 136903762026649) (lf 136903762026649)) (node (lf 140204511772910) (lf 104465416306736) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 8486285992611741450374) (lf 963865983540641820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 927843783860142138) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15570862244) (lf 5903624714399380570126) (lf 15570862244) (lf 15570862244)) (lf 3359035))) (node (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 139646433181724) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 9150621001731984375886) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718383) (lf 104463537258516) (lf 17114718383) (lf 17114718383))) (node (node (lf 83418980840616371656237060) (lf 954862085975212084) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772813353) (lf 9298167915131978907694) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834291348) (lf 9150666047623862812768) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114800375) (lf 7674692296060883664922) (lf 17114800375) (lf 17114800375))) (node (node (lf 10478020865789331144716) (lf 1035944471588290644) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325167) (lf 963872580610506806) (lf 17114325167) (lf 17114325167)) (node (lf 138553499295956) (lf 2056412) (lf 138553499295956) (lf 138553499295956)) (node (lf 3260681) (lf 990900782289698876) (lf 3260681) (lf 3260681))) (node (node (lf 11879653543) (lf 1080962874132037660) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 1035930175722438714) (lf 14027399367) (lf 14027399367)) (node (lf 1108013067185733798) (lf 6051225688587089690638) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3227975))))) (node (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 112155286749212) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 8486511182484352008250) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642313) (lf 990876589946519566) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 1369155862660448272) (lf 1144037459110920220) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 101553901350691461298454544) (lf 9372026966613175435342) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510992464) (lf 127553281785876) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954846693886673028) (lf 1080962875541815348) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94300641405253634983526424) (lf 9298276001523035996206) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 5973401623) (lf 9372081019704308629600) (lf 5973401623) (lf 5973401623)) (node (lf 16577781975) (lf 107762474844186) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214780943) (lf 117656670388310) (lf 2214780943) (lf 2214780943)) (node (lf 12819341473) (lf 1135009369000722486) (lf 12819341473) (lf 12819341473)) (node (lf 6510305359) (lf 78074720927756) (lf 6510305359) (lf 6510305359)) (node (lf 3260685) (lf 14765490236) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106501) (lf 3391835) (lf 106501) (lf 106501)) (node (lf 11745452171) (lf 1008908577555300380) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386436) (lf 954875277229064268) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136905372803273) (lf 7010591488410552565774) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 783705509597364358) (lf 102263641554972) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959857203) (lf 9150395804158429397038) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 9150593983432754987092) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974899) (lf 6936723451720333836310) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 126452763508790) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 9297996781644673400884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1108003719927611542) (lf 16845537300) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1121531563521933496) (lf 990895282852429856) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1318945) (lf 1080987064797626464) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 117653784674358) (lf 13624713411) (lf 13624713411)) (node (lf 712783) (lf 7969687071156861091852) (lf 712783) (lf 712783)) (node (lf 3522845) (lf 127556637229126) (lf 3522845) (lf 3522845)))) (node (node (node (lf 204807) (lf 3457387) (lf 204807) (lf 204807)) (node (lf 103365905514636) (lf 963883575726948380) (lf 103365905514636) (lf 103365905514636)) (node (lf 1695823) (lf 1144026463994593356) (lf 1695823) (lf 1695823)) (node (lf 1958059) (lf 5903651739295679725588) (lf 1958059) (lf 1958059))) (node (node (lf 10805715087) (lf 810743593928343559) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337364) (lf 8855274920576303972398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 963886882651390098) (lf 9298167937122211463254) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2007157) (lf 108861718052886) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 1008908580172857402) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504349) (lf 8265096207105371308084) (lf 33539064504349) (lf 33539064504349)) (node (lf 136903762043093) (lf 1130517866417356832) (lf 136903762043093) (lf 136903762043093)) (node (lf 1711436586065690684) (lf 7010609516003201613862) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1351843) (lf 1135043454465704056) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 1135030259721961526) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709555343520) (lf 7010609501709550452748) (lf 123709555343520) (lf 123709555343520)) (lf 3391797))) (node (node (node (lf 1646737) (lf 3252619) (lf 1646737) (lf 1646737)) (node (lf 105015240155279) (lf 1008923970718318620) (lf 105015240155279) (lf 105015240155279)) (node (lf 936862535504150670) (lf 9371909873022863589454) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523735119) (lf 7010510426915794632724) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 1080959575597105159) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 963865983809404974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510599237781) (lf 1135033558256894042) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443416757) (lf 7010510430214329516058) (lf 16443416757) (lf 16443416757))) (node (node (lf 18143888236565) (lf 1035941170838618117) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341815) (lf 8486511179185817124916) (lf 4228341815) (lf 4228341815)) (node (lf 9150593986187843240088) (lf 16845865020) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3162371) (lf 990895284463042616) (lf 3162371) (lf 3162371))) (node (node (lf 2751782949) (lf 1116988373152940060) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 9371873833230728282170) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 5682272792713718054926) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 6040240156) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9371954898024021098554) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 6789122473134578204686) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9887580933094851559428) (lf 3473791) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702697) (lf 1135039055815114780) (lf 11879702697) (lf 11879702697)) (node (lf 114912858316945) (lf 963886874530332756) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192074449) (lf 6936669408524805292054) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 1135006071070359604) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 927840484519755828) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748167) (lf 9372081023002843512934) (lf 119311441748167) (lf 119311441748167)) (node (lf 66527500640313) (lf 118757591285786) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 270351) (lf 1117010363385823239) (lf 270351) (lf 270351)) (node (lf 12685090993) (lf 112156226453558) (lf 12685090993) (lf 12685090993)) (node (lf 8523620439) (lf 6936642381429482881036) (lf 8523620439) (lf 8523620439)) (node (lf 3277077) (lf 114361960628286) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155205) (lf 3539291) (lf 1155205) (lf 1155205)) (node (lf 11879669901) (lf 1144016568389681180) (lf 11879669901) (lf 11879669901)) (node (lf 114912724082829) (lf 9150539935839179931724) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 104463134605326) (lf 893027) (lf 893027))) (node (node (lf 927837190347636870) (lf 9060433948) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12148170915) (lf 927837185984872494) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609772716176) (lf 9298239993616737894484) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 111830139851395718072385586) (lf 6936804516513626652694) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 136348368306230) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559979) (lf 918833286070501428) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769431) (lf 1130512368188047382) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121530463204868280) (lf 114359947362336) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15100813457) (lf 1144037459580928096) (lf 15100813457) (lf 15100813457)) (node (lf 945866985711370435) (lf 1117010363385823286) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 6510288977) (lf 6936696424625011425292) (lf 6510288977) (lf 6510288977)) (node (lf 3227941) (lf 127557308317776) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598057) (lf 3408241) (lf 598057) (lf 598057)) (node (lf 34637904994319) (lf 1080977167783411740) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465167) (lf 9372026965513663807564) (lf 5436465167) (lf 5436465167)) (node (lf 137454927036586) (lf 990876590349172756) (lf 137454927036586) (lf 137454927036586))) (node (node (lf 11879456909) (lf 837765197128482862) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 7822338317239982850094) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610133) (lf 9150666042126304673878) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566549) (lf 14765178902) (lf 8389566549) (lf 8389566549))) (node (node (lf 3959660571) (lf 1116994971229945914) (lf 3959660571) (lf 3959660571)) (node (lf 1423171021246464028) (lf 963869282344288308) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 123709622509721) (lf 1130512369261789222) (lf 123709622509721) (lf 123709622509721)) (node (lf 139105000128700) (lf 104464745218086) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1368103) (lf 1144052852273938439) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 1144046255204073526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811043) (lf 104463000387596) (lf 811043) (lf 811043)) (lf 3408183))) (node (node (node (lf 7379454317793767374980) (lf 3449251) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 1135024762163740700) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071970524325265550) (lf 1135020364117262414) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114734831) (lf 7010591491709087449108) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 1135002772669693998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 1008901980485795886) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330671253) (lf 1144046255204073562) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 96767358402586) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537051025429) (lf 1117005966346223694) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341883) (lf 9298194940028278063156) (lf 8523341883) (lf 8523341883)) (node (lf 12765696388194831515674) (lf 16845930564) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3482023) (lf 114361557975096) (lf 3482023) (lf 3482023))) (node (node (lf 3288670245) (lf 918833285130780700) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 963872580879171642) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777063) (lf 6789077437138304417806) (lf 131407277777063) (lf 131407277777063)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 3959775267) (lf 136347495350300) (lf 3959775267) (lf 3959775267)) (node (lf 13893214411) (lf 9298276008120105762874) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803303) (lf 87970459942926) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13758472331) (lf 95666571690012) (lf 13758472331) (lf 13758472331)) (node (lf 16174686377) (lf 1144052852273938460) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595473) (lf 1008922871206723668) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507124957360) (lf 84672461881366) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 118207768879251) (lf 102263641554998) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622825) (lf 1008905279020384308) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415255) (lf 16845471756) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775456473) (lf 6789149504627947126816) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 221207) (lf 126450683035653) (lf 221207) (lf 221207)) (node (lf 855787295642878112) (lf 1008919572671742006) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1040481) (lf 81373255860236) (lf 1040481) (lf 1040481)) (node (lf 3211543) (lf 990900782826569796) (lf 3211543) (lf 3211543)))) (node (node (node (lf 122887) (lf 3408231) (lf 122887) (lf 122887)) (node (lf 12685025445) (lf 112156226453532) (lf 12685025445) (lf 12685025445)) (node (lf 114912724033677) (lf 8265105227498765598796) (lf 114912724033677) (lf 114912724033677)) (node (lf 909411) (lf 990906276760911886) (lf 909411) (lf 909411))) (node (node (lf 5435957263) (lf 126452897726492) (lf 5435957263) (lf 5435957263)) (node (lf 837768498751226002) (lf 1080959575597170734) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107619411) (lf 1008923970718351446) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 7305757412386998288406) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 139646903238710) (lf 10268893333) (lf 10268893333)) (node (lf 105015911211163) (lf 7822347327737772490804) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865737) (lf 828747000475746330) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007675) (lf 7010591500505180471332) (lf 1007675) (lf 1007675))) (node (node (lf 11208532131) (lf 1117019160485757030) (lf 11208532131) (lf 11208532131)) (node (lf 11953868503918762827780) (lf 126450683035702) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 123709890961617) (lf 87970325725196) (lf 123709890961617) (lf 123709890961617)) (lf 3440943))) (node (node (node (lf 1384583) (lf 3506545) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 116554273030172) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300615) (lf 8265096221399022469198) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 7010483405318030360596) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 927837189810274350) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447573) (lf 927837186790375470) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308434414017740820) (lf 9372062999808240975958) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2040053) (lf 6936696432321592819738) (lf 2040053) (lf 2040053))) (node (node (lf 3959644179) (lf 1144016568994218042) (lf 3959644179) (lf 3959644179)) (node (lf 12685107381) (lf 9298122882434240004148) (lf 12685107381) (lf 12685107381)) (node (lf 136904298930389) (lf 16845766704) (lf 136904298930389) (lf 136904298930389)) (node (lf 2089087) (lf 127554489745446) (lf 2089087) (lf 2089087))) (node (node (lf 88859811084653856798556166) (lf 837765192095219740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 7896125300132025040954) (lf 127008023044291) (lf 127008023044291)) (node (lf 16443285669) (lf 14765096972) (lf 16443285669) (lf 16443285669)) (lf 3211577))) (node (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 131948912263196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192783) (lf 9150593980134220103758) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 7674692292762348781588) (lf 16040911055) (lf 16040911055))) (node (node (lf 83417800140907063963435012) (lf 837768495663366196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 8486511175887282241582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 9150621011627589025888) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798679) (lf 101165404979226) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537319477261) (lf 1008922873824018516) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523341871) (lf 9372062981116543303732) (lf 8523341871) (lf 8523341871)) (node (lf 139103053717709) (lf 14496325720) (lf 139103053717709) (lf 139103053717709)) (node (lf 3178761) (lf 104466221613116) (lf 3178761) (lf 3178761))) (node (node (lf 7046832169) (lf 98962086723612) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 9298122885732774887482) (lf 7047094345) (lf 7047094345)) (node (lf 1108016365787996358) (lf 990874390923231246) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3260741)))) (node (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 1532075) (lf 927843783054671900) (lf 1532075) (lf 1532075)) (node (lf 13893197963) (lf 7896134317226884448332) (lf 13893197963) (lf 13893197963)) (node (lf 16712081641) (lf 91268994875406) (lf 16712081641) (lf 16712081641))) (node (node (lf 3154255887) (lf 8925921308) (lf 3154255887) (lf 3154255887)) (node (lf 16174686377) (lf 7896017207143898185774) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579089) (lf 1135023662652145748) (lf 132505178579089) (lf 132505178579089)) (node (lf 958547) (lf 990879889018322966) (lf 958547) (lf 958547))) (node (node (lf 117657878806662) (lf 117656670355510) (lf 117657878806662) (lf 117657878806662)) (node (lf 34638710399003) (lf 7600896326860307644468) (lf 34638710399003) (lf 34638710399003)) (node (lf 972895731106496662) (lf 1130494775464869902) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905641238713) (lf 101165807632416) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4228046863) (lf 138547391594586) (lf 4228046863) (lf 4228046863)) (node (lf 104465954111648) (lf 1144027563506122806) (lf 104465954111648) (lf 104465954111648)) (node (lf 8523571279) (lf 82472767504396) (lf 8523571279) (lf 8523571279)) (node (lf 3375389) (lf 14765555780) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1171591) (lf 3178857) (lf 1171591) (lf 1171591)) (node (lf 103365905563812) (lf 1117004865827602460) (lf 103365905563812) (lf 103365905563812)) (node (lf 936861435992506508) (lf 9298122895628379537484) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 614443) (lf 127552879132686) (lf 614443) (lf 614443))) (node (node (lf 3288604689) (lf 139646903238684) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286613) (lf 7822257252446690033710) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916739) (lf 1135024762163773526) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 7969849206241004863510) (lf 2056403) (lf 2056403))) (node (node (lf 10805780629) (lf 954865384510095418) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150619963546) (lf 9298086853637220974644) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103972048137830297584074776) (lf 1130522264061280282) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072701) (lf 14765293604) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1135039056419192944) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 139646433181750) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709823844560) (lf 7010555458514021908492) (lf 123709823844560) (lf 123709823844560)) (lf 3244337))) (node (node (node (lf 1384581) (lf 3424627) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 1117009263874179100) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 963883575995449422) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210991) (lf 7010501419716539875348) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 95666437832750) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 9371873826633658515502) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530389) (lf 1117015860944044122) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549845) (lf 990879889286758426) (lf 16980549845) (lf 16980549845))) (node (node (lf 12483518610) (lf 1144026463994478597) (lf 12483518610) (lf 12483518610)) (node (lf 16980091061) (lf 1080962874132348980) (lf 16980091061) (lf 16980091061)) (node (lf 136904298930377) (lf 16845832248) (lf 136904298930377) (lf 136904298930377)) (node (lf 1148555360443678910) (lf 114361021104176) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1035920284480454790) (lf 95663551791132) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466154191170060422) (lf 8265069188806141919290) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134155989450916) (lf 6124985643284297842702) (lf 134155989450916) (lf 134155989450916)) (lf 3391803))) (node (node (node (lf 10403045515) (lf 3441021) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 1035951066443415580) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 9298194954321929224270) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040714415) (lf 107762072190996) (lf 16040714415) (lf 16040714415))) (node (node (lf 117108257235091) (lf 954862082686615559) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279136309) (lf 9371954891426951331886) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761367) (lf 9298240000213807661152) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 7969840201240773361690) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214813719) (lf 1080980467727859796) (lf 2214813719) (lf 2214813719)) (node (lf 140200551866543) (lf 102260621656118) (lf 140200551866543) (lf 140200551866543)) (node (lf 138553499295948) (lf 16846225512) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293449) (lf 108864268189756) (lf 3293449) (lf 3293449))) (node (node (lf 12416524455) (lf 1116991671687872540) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 1080966172667232314) (lf 14564270279) (lf 14564270279)) (node (lf 1108016365720617126) (lf 6125012664882062114830) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p29688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36dc0b68ee0a04f19c424986989b5f185c33686968eb31d0c81387589b4b1f746d7816d1dad1f760b381731b491d263a487dca17f143c36250bd856e1b1285dc73704260d9419150b98f8a0b12853c31106ba0b7a851c0351a6542763238698a12f1ee43f14fe59fca1aba81cc6650df2074c81c82589a33346402850058ce2124c34a475f8cde1d7a6adc6470481355633790a49aa719cc14986969a671b5c30f85d891bb23740178033214e192c69986930481353e2a3851c9a67190c68f4d2f8aae13e268bcd751ade109468b4d2d8cc2179a3bdc8670ef60142695c487212e014246ec64311ba347e14d86988f5b01443d681c098c304ec037479590ea1e5243ec56100dd217643e885d0d5d237685390a31a3e1ae43598c610e521a4c7f68d791aae1afc35c864b0c86010401f8043008a34cc6918d5304f235c4291824d0a122372690c81b0f1721dc3c54d1f8946127c68f47838f0640141434d1f8afe35f268cd0ab0ef11eae3d581aa98c334642518497093e31842a3909c9a331c8c34986290c96190c85c8561092615348599001008200fc02182791a3e34846968d191a5e093422988d69a4300fc6a78d2b1a41353e68f8d4f1a57142c6954d4f8086190c325803f04f2355485d8d5a9a571cec4b189950b3e262268fc043007e010468f8d2b1a9e142c2298962a17342e42ae90bd00dd42e684e848d217242f6321803f0c96010c13c80411abe355c6998d231aa642ee178824d119942e6037855318c31cec85c8c610b0a161c2c48c6698c3318463d8599199131862cd859f18c142e639d90b919c631a42d28cb6a1731cec85c8cc10b1a31c285cc58f0b26317a85bc13d023142d61ef846ea1671584858c4a300dd42be43787d090bf21bc42f86ae8f8f21f43e3481d90ce2072856c83b0fc542ae43b8782a153051c069806ea14f190c852c29b0d2d428e35c86430d66189c34a84090e49428606a806ea13f0a6c1d0509d8af235f23d6c7ad0ef1426e7e487ce8bdf01442f7881ea12f425c3bd448987ea04cc2da85410912426640e909790ce20323d7c8670f5d4256065806e82c30524037415f82c200640af42a185420a7c03744fd851a19cc13d44f589ea1ad427e5093856a0acc82348458e7619f442247e78fce1fc441750918e761c0c33a875ea10b1bec842502b8e7240aa40bc86f102d423e0a4820901ae01ba7f7c73702aa3fba846c7f10fcd422e1448276a05f1f4c41dc8551075221e39b8369205d1d6644387dd0e661d643538322a1133f7c43c5087819202a2842c11305f1420e1e685e6a10301fc0ae507f891a11a283ec417087941ee203806ea0f317bc0285077840e18aa3edc8310fb541a62a19068a0eb1cf41bf8762a0e719cc34c4847908e1902838c66f0eb941be339827690f71c143ae476d8eda21ea836c73d044a0de419f506b878a10f2834c4bd0a41419e35b86c309ed419619d86bd0ec920964448824a0c7019c03581b0a0c319bc3b1505f81ca05722b3c0e5023d158e2b1806b0acd417625f84c10049416e39e837b0ec5416639e870506f61d82292c73d06f61d9228fc5250d76147a82bc6690e661bd41b987589e9b074c7a650558ce2193a829c41f083a0092828c7330e821dbc827c7330de219843ac45eb8b9617aa826c67707b21c1c2ff504b882e40423a5c6cf0e9521161bf875e905b08040fd85da8eeb1dd442286408ee31dc441650498ab201ba413c87d104d411e20d841900494116010815ca08720e444650419102201e42a88068ea715d43a9503f8d1240f643d887d109d40ee32d87df8e661d623ddcf2b1cfa05cc6e7476fa04e221a228c5cb0fbe1f8c3b6876f0f6a20dc423825b0bd6114432047738ee61eea81cc5e9206f1edc41cc86f107140d61098254a0670d843a750318c8220ac42a8846a05f0aa4191502d84260aa4195502b8ae61b7c3a65029904a409e44488788f7321543dc477d8086076c33c8ffa86130c2402887d90bdf212c3be42e9874a0f72132c0430bde09940ee42df85be1adc1745025808607f413081da81c7038c07086c4a0470ab419d502180621b6436d810ca03f1af4361851ca03b00c40a0806ea03717cc2009002a0331b9417150178086086c10e81dca02b07f40fd823ea0270fec1fe843ca0231cf410f864ea01f105c32750038086400a806c04303fe01ba805c0df020940260fa8304a00f037c0a08104a00b21dc3de500383be008c1ef5001808a10040374fff9e6a1a1479747ad90ee1eb27fdc1fb1ff53ff61c58f4e9ff7010c0db81de9ff309847fbc04303fa07827fac73b0dfa3fc27f9c49900dd1d263ba88790e913fc633e837d0ebd3fbe19486ad0add1d3e39c86dd0e9d3fb618b831900dd3fae205806e9fd33f9c3a488790eea1f7442d83230c7a1aba7f3c62f0c6a1abc1918fe590be21bc3f04fe381ba042a7f0c0630ac93f7e44487dc89571ccc15486f506563f2c3ac44a5894a019c2554fdd8e7a087c1a9833e9fb70d841214fd98e721b7c1b0874e9faf0ab41734fd586220b8a7e9c4050e493f460ac832a8ea31ce43a84fcf839a3f361e285e09f97222c7e4c87d0fbd3f1e15383229f8b1ce43a74fc3880e18aa7e0c23f07120b827dfc6010e253ef636486550e853eee15483289f731cd40ac83269f6f222444347558dbe1d527dac3ab07c5) (ReplayFast.packedGroup 6 0x157c30d8724a30f12f4279518582fe3b0a8c1c37d2121460610081da975b038c167810497332ee48c08bad173146062d08bb8975b16742d18bad224a2f3a8bfc3c908c945f61a68742a2f71b3c89a51798dba1d328b7c83310d13f4e3118fd2a1af1c042a8806d00d6019c36c84bd21ae4004203916ea2ef0f042ec5175907621928b9c07f014d45c636c855b0e5145be27c852301ba04628b6c76d10d545ae0729169827604628b3c4950b8d439e38090e7027604648b2d08322c700841ee5161835e3fb28afc20d0c55088e13d827d0446077a3e0c7c10ef145760a08104a2b7089419d5159854e0c928abc07f015d45561e284f922a7038c08242858ef21f041425151839a0b828a7d0290e851dae08a87950ed5453637185d8a2971b742ec51498e02154c8a3c6d70e5145162b883c5097a150c37184f2a0d7122c20b857120d5450e03f9086a28301fc054513f8916105c232513d8dfa1d72148c291051e01ba89dc37d227319f43b151378af61d3289ac6550e8144ce3719131878a1762897c7051fe144ae109912aa25b0d543a7512b86961d0c894d089064d449e06580aca24b19ec43d51238aee1d32890c0d50361447e0508e3ca23b385c0c48df8861307d4184511385320a54037510181ce046287ec3dd219b008408c50b581ca0462859c6cb0a6a1c42143c7790f820a1a841c51f0a3a131408c50658a5e1c4281cc213065540b6105862a9fdf1bf47f4c67b0eb93f9e06480ac88cf19142334fd1874a0f7a7ddc4e30ad13b96296871088a319ac2284d2b807a34aa696c7311fd1222601f911285170a2c87e4877802642d243ac4a1216521be2098fee90db18c47f348678b9640e2244c0c10911219637b908290c71cec83248618e6e3f42255c3690955216e2e5910090ab1aec86647dd82ea1f72429c7371dc9212e2e58d2c90830d94816410d805e0432193c737064d03de01480f68bcf172c2f341c1805607021d9c02d07650ed601683b48127009c049408f804e023a048c027012102560138094822b00e408a40fb805203ea0ebc03b03ad075601d81d481fb00a407e43b7805a0eda0e1c02b038503e601480f8906b1cdc7dd43cf807a0f3a2f4c5cb0bd11dfe444877e9067222441a400b9096002a3fbc84b0fed1ec642587b08f0f212c3c347ff909621023fec84b0ffd1fd643387f48f33219c3cc478d90ce1e323f8c8670ff91f563f887d48f9b1fc43e647a78fe21e9a40ac8331029202641988088f4b20cc3d2484790aa211a421c85510a5208e437886c8f9321bc3e4481390de204a3f7c7ef1045203e3f7880e90031fbc40048319062210a3f6c8310fd91f0641887c08f6720c43d9476990ee1da23f9c8770fe51d9e43a87668d5f2194357484990c61aba3c0c8610d5d1dfe42d86ae8c83212432040518f0201423bcc77f00a11dde3bc80508ed71ddc028400b8ed6002a3b4c76900150c8e39b832286571cdc19543258e6e0c92194c73706511d0639887408e8f1cc43a34fbd8e623ef22b7c7350add115e0228456a1f300fc87c50b7808242da3afc73b0ebd421e01f9086a1c3123487048dd8e72237288dc21b09f9418639d9060a0e31cec83850758cfa41d243dc73b10f509960fe82648efb07ec3be47558e721d52174c04505d1159e02085668ea71ce43a950238e7a408a803c031200d406e100901aa01700c48054ff18e763fc20edc04303b5077602181dc83bf010c0ef41e38086078a1efc04507bd0f8e02283e287bb01141ee43db808a0f6a1f0c04507c13ed60228fb48ec31cec3b047638e761d8a3aec73b0eb91d9639d876483c3010c0f043438e7a0d0a04dc02f0135042e018810a820f00c4083410580620412055c03f015502be01f80ae9fc700c47f1411b8082046a08fc041023d0476020811c815b00fc05640a7807e029a054c03f0151042601881088233010408c5119806204321e3c035078d0cee39e833a867b1cf419e433f8e7a0cfa1a0c73d06811d3639c874ca1ff00fc87f50f58e6243d288bc37b02bd1d9e3b3800a9a57030c6955115a12e096a695c3e91a55444e05380810106193a888cee91e32060470f510f9eae1a147a9510d83a6442e3018f56a21314bc7665107845608a436291058986131401251039e523e042da8f829efb008400c84209e933df42f28f48a20319842f450ff8196116487c50fd8436032c068827921f73fec120445788ae0eac1ee50f9810602a287bc03f008609e287ac7350e6e300a879c6d70c3e1c92878c5a319c1439e87390ef808a147a876c6d90aba1ca2871ce2f049a3d3a7e9c6d71fa61762697d0e31a5d43ae38085210d6a1ca2874c7010db2151c39450b5803a107c85a50e78e02147c29083ad07b9439625e84f8a1c7164c2c48c6e9a5f31e42cf8ce08e5f1b64697472d8e5a1ac4397487d8abe21f26d4c16702e636a2870c67121bf105c23550dd9dbe3a7c0c98e14a1b7004c00a815ca1b319c42468698a1af1b642ad87248e931cc43a449a382aa268a86ac5cb0cca1be40e985e8a1a700bc01990d1868a433e14d82468eb31cc43ac50cd8d6a144439450cb806600bc86447438e621d0a864c29b218f087c12047d190de1f4417b4fc79e7639ec1608f689e2f19c4249846c8e8b1cc43a24ee584263f1a731cee51cc6059c78b50c584fe0952861ce5d2183)) (q (ReplayFast.packedGroup 6 0x2a9e91b89d2954b20b40db81da953f08fc12282990135232636192c923460d02463c48b20f91cbe328872f118e1d1c3a0834b0d9e2afa463c72f22a2194442d8345069a0d2c54d8ac50dce07343a086c91592155c18886db11871af4170485b8ca21d1a397c6510e5e0d143a347bf855a3f5c1708141020d1cbe8a886510e8247bc363869d0d421b3c7e08aa3153a2a9c46488c5043e1cbc11f85e10bb609141058299078a0f0c04d907b1fda01e487686bd06811cbe2ab872f0d7a1b0c15a87290e4a45742ea84f88e5f087c54c85570cb648fc1a083630fbe2234857872f0e5a1c9417d870105ee044c54f472f8cb61f7c44788431076071c46288c71186232432886010c2617543438689154a09fc061904310b6090c1f481e900f20a0482e87bf0e5e1dec090900aa5e7073411f51518ca2454497c92f30e8e1d041a286c70d922a9c5648fc1855a087c7e04aa78d921b4455352f9a2a219443a086c913cd4bde7db87dea2a34544328858913be4bcc56141c5848e090c0e2822100494bce1a58746a2a319448a887410da2162455051518ca21d1c9798345055a1b648a852f58b12277a979c65125ca1d1c3a086c70da22a74156834522a30c448a852f18ca21d02977c6d106921d0a976c65125d71b443a052e98bca3eca973c3c509f548a639e9228a5cb1b3c3a0483da1aa074c3eac83d0faa0be2971c4a5095e032c23752818e3a1c5c3624117803e006408b9280a5c3038c96152df8582070238dc13b0e421c6c96ec11b25b703a407386c4a5b301dc062809b251a029c96bc4170cfe48ba96ac01f23794b4e27392c2a53704f494d52d1899a4b3e06c80faa59b191421f52cb8866193a964c2b304520d02963c0f7060a4b163ed8790a58704fc08352c1827607fc18d52bfa01e0f1a95ec68f0c9d11b62db869888cf119c23652bb8c5601a42b552b980c615aa95bc0d109594ad620083e0a1bf19ec86f52b38c8a1102958c1470ad54abe036806509594ab6391862aa557039485b52a981ce0d0281fc651207d4a9e089926d1d994a96326823e885f10bc32744e9825e0364284811489bb137427486c4a54720ec3c052a181d61b1294fc2d502094a760fd81da800f03dc003808ea537145408d529981be041a94bc72306354a5606d816d01f14a4e03c809aa52302140ae528f89ce041a946c077018a02a2351c6a30d564a2e3ef8fcb9f960c8a944c07b01a2026a81fd03f0e8149a68299268a0f700d483d52878dce417427c52858c5a1f7a78dc77f10d138361548d2c890b02d40598f1a8903030405b8e0c809b12040268484a50745b43a25281a20a1482821c6f1209e410c425527f8d7a1b0c2904fd187f63f4293ec823111949ee0da81c0a4f30dd45cc52778286446293ac21f067d49ce0a3856500ce06c2938c3552492087c35b8340a4df0ad41a0526d82720472935c0c7015949a633b864ea4cf0ebc012526580f20572931c1931c2149863e482c6a4bf0a9492ec0f5058d496e1a182b5023d49663648744a4af0cf419f86bd0c8e1d9292ac4130855131e07684c7003a0572883d1070675494e32a8746a4a3039408d524f854a0bda926c6470685492e37386c4a4930d847e252478cee1c1c1ec85f6a48b03d45485243854a217a920c34910a548fe1a991aea47b1b847e251cd86f60d548e68fc4a4771bac42f523981a606c291bc6e106be3f1291ac36b04262182919c635065148c610d827aa45f086c327522d8dfa155c392522b839a0b9a914c2ad220e408a913c3330d8942160e99084a44b0284208825b0ee61902911c6e522a14886122843b0bc144062a386d9097a1c0487485210d8a0c64880521fa20e0d0290ec54d2421472e3b087630d7a472a90dc48b2433105c8cec6772339464637285d8a1cf1b5c8c850d7a1d2151c86b90e6a42f1bf43b052158dfe1b6a8f8c37923e1484e1bc82890739484638086daa2fb1b448be520f8e8a47bc1a28b5f055a087c3728fc1839a3f0419d520d8dea1bbc688520b854a1b448fd52098dfa1b6a903c6550e851b6e36d83110e514816323919aa40704dc08c5201839a176a8ffd04321a947f637c902f83a6435481782f4a3f7172c37c885ea3f30ab419e51f7869a2dd28fac3671829435e03090d6a3e708ac19f4fcf8dc63f3a8f8c225233547be1a691ed8da21d128f5c0a10cd6095a8f4d01121260cea656c6c90d9e32b28f3c77f10f147963548846a3c7074c7a751e18d9244d27eac6db1fa9477e3268242a3bb0aa419251db83523b828ecc13d0239475e1b381591e094756066843ea3a7474c5b983471825474e1a6834b164947460ff81e0a39f019403481b0a39b1ac435b87652397191c19d51c9897a13da8e3c3b909e5471603184aea387053c19251c1855a0b8a8dfc33102bd46f609c8118a3771e2c3bb51b9839a17828dbc0630ad946d61bd91a4a36718cc3a051b18cfe193a8d7c21f067546b615686c4a357222c8d4c76d0e81469e04080aea34b087c8cd51a3845641728d0c1c5047d467e0a2806ea3231bfc8c8519d87b211928cdc351204544c63099130a3330ea41e351978e0619d43ae515b86f2456a8cac3110e4d1fc63f8880ca327006c15b51918c26463e2fb85fd0cf220b48c781da8edf1dbc3a1518f836e176a8c6c74321120c92895c14f2255462e2ba874ca313) (ReplayFast.packedGroup 6 0x1f6c1824d2181f2348429d528f82864a3a7f0c0671fc13fae25e85470db213e26c4c0d71fd51f763ee8d8902d6363a99cc4e71a45025621280bd01294a6e15f812d01ed480683c878f01f1406e062900980ee029a801c033005e09127f1c075011d348e09b80dd020d272603481c9223126ae06580770872026a3d6c1b50f59263e3bd87770f0a001e3c580069307004c029809a92db211c3f18328921b04fc88c48ff864a22660bd87a50fc9224e06f810a808f04dc02348919fbe1f12418c01901351ffe05f82868ffb0ca43fbc63f0add0a7614e86988fe320c43bc471b913222740374297852e083434b46e1896e47ea306c141223117d64458fc9064917be3e082808bc7034425345d787fe1c922e8c4e724ed1506205869301ae12b229ec65b0dd21f7a28dc6e52401000e01c80031bf103ee2f7853a80971fc424140498ef21f6c80440058ffa207a001cd23007a00ec71a8e1f01f617cc2fa800500061c9439385150e35000e691803b1c3e00f471a80fb0bea001496d8003253638ea001c0030076387c9608e291a4600f471a80fb0bea001496d85f31c7e178c02580490e1e18343ff881f0a7a150408d42cf858206f60828de4827706f415b40fb8076387c01e8e351a4603ec0ef801f037a001428c900302350016371800481f700ec70f8ffb1c3200f471a806d00d203ec71d851507be008408d40fb8076387c0ff8e29040238fc03480030a521c3c396890d05823794023c0dd0209000e01e8e351a46001400186e70a364b6c08c803b1c3e348c01e8e35000a1b9c0018519037a1454034896d03bd000e01d8e1f007a38d400182cf027604f48018e291c7617cc3878e3e8007001415c84c90006011c16781030a82379440d878b01f50b3e16780050dce00ec70f803d1c6a348c9a14541800a1324023804b027204f470b8e3b0b62150229ec005099200f471a8047009613fc28a853d1c750b3e167803d1c6a0ffc1fd806b000a1b9c27c84bd0982046a167c06b000a1b9c01e8e351a4603742e88e29059e4ce22e8c005007a38d41ff806d00d6019c3738892876b0ffc2b44005939200f471a89830a2a38ec4c78de5000a38c436b86e50ba2175c71f4005931e37944d5803d1c6a260c28a8e3b09fe272401d8e1f099a224400288ff076a01042d885af1c2e38e409c80d500de40340fd8e2905823862002c4cd09fe0014001804700960ae437080fb0f1e1e4c3fb87ef076614ec21185ad0b0638f24c7c98f139126ae01e8e351306145471d84ff13920ff41fd8e391c6216bc1da84cd1bca263e3728fe2876b0014023804b0a760ed43fb881e9307260c035811c93074d1471d803d1c6a00ec70f901b1c7e4d1c08d8139026e04ec6f28e290e5a1c3c4c1898f099a14ac7188e3d13560e941e384350b8d4d1e4e480dd1bca1b5c37285d7939200ec70f92c11c521c3c4c1890d099a0b0471885d71c314d1601e8e35139204f41ff86d70ad1272601d8e1f007a38d469189c9027a14541ff93438236008496d85f507bd4cfe96d8118912700ec70f803d1c6a348c44981df003e06f499cc5190235224e71d803b1c3e00f471a80411a4617cc2fa93391c7e4b6c387811b11260f5403745198a32146c36249c98076387c01e8e351a464cfc28c851b0d8a4b6c0de896d03be01a408c496d807a38d4691851b25b638ec01d8e1f07b217cc99c91971c7e25b438791691c5125b64e485ab12d94cfe01d8e1f007a38d499f85f51a464d0696d811ea67f00ec70f803d1c6a3f447fd901b0bbd400e035806920054cf60ff81dea677037409b811aa67317cc2fa8724a2471b7c8915337856608a419d51818bfe46042fb53358bc2081c2ec45258dfa1492999c0cf01ae10fa8eac0d523a94cc60639172a6271a4432749d393a6279498989dd265e27ac2cd89dea65f0dec830532d8d360e54396532b9fda01bc314872ca6531bd43ef5327882e12348ce53258e0e48a2991c66d0c2e1a52990c70724954c7e27c843b09ed48f6337852486b30d6491e524b897a492a983c2a10d354be624d8694a05304e408d4aa7a05215ba4e9d30313d6274c98689e293a74c4c4ee89df260627ac4e98599260d274e98189eb2626277455389e70cb24be44f4905b0eb6274a98ec6ed0a5e4c6e3a09319a2da1c42553c9df26262a9c4ee53178e0a1d8298ac5e70e220f24294851ca6274c0c4f587050ec24c0c1bd89eaa6230f6492393010a4e17fc85b8201261f007c0ed52f9a6064be2986c37b212145d609d811c93a7194498189eb13a6465c3b191cb13c619ec1a285cb0c0627648ba8742a61720cc43c5175a2ea2202984c88110861a1a983cfe913b14c161bd9216a607168c4ef530187b21c1c28e47ab8ef61eaa97fc6010d0d4bf636f8fc4a5f715dc3aa52f9a39a27aa97ac88d10461c427e6c6e31f991ef605d8281011e42ac3de47c78f8e21aa8d1c7df0c720c8a8a8c7c91046217c16384cb0e2941f6389882310a13f06337887a957f49f43ef4aa78b3616644f58fef13b12786152877e93a7274c4f48aa713c240ac55f89da93a7277c55389e10d9e276c36489e70aae1b444e9831121d248244ee859b13d52a9e55389e925ea27ac36489e70da2274c36789db062243a44ee8fef0b1a2762553caa713ce3f042ca89d89f834bd47f789ea954f1b345534abf8da6))) (q (q (ReplayFast.packedGroup 6 0x38560bc8f269a57112c6954e0f9c2a068474f4df18316063c6f84def9bde3a640d08e0e9bdf062c0c78deea837050494c5419843e0ab41ab8340a82f074c41554158c061a22a09c48b08d550463018866a81f089419f540d896a104c2b7540b80f6026aa04ca9f00f20912a03c6450879501637f85f8a08b0074822540380a2203c24154018dae184c2ed53ff952a29c49fec6ed0a5a1c529fdc601037e176a9fcc14302110f5e02283d7004940c6818856e906720cc42653f784ee09d433f9140a7eb090c9b18274a7e712d42b753f184864d8c9185245a48a2dd29f7ccf31916166466b53eda03e42dc29353eb85664f6c1a1516fa66a18ac2ec482b8dd6196430185e922de1c4a3e9c735096a2172320c4130c82211c846882b10dd095610982a903a60bd412a87b90fa5230e35888c2a34308748d053e9844a408a9f3ce2922ea37e29f2c08106810b8e0c08e2c826f45d408e813705c53fce24e8ff2a7c7087c11f53e1a7b64b224b6c2130cca25b29efc6b11f8925b639b896ca7bb1bf43b253db8036007c0ae53d98d6241c283ed07d0d114f5e00d821d153d4eee1b9939724fa14f23b7c76f0fbd42c625090b0a7734bbc8449240a7670a9c1a391c2a72f0bfc3778712a44b19ac91248378b9620da90fc73d243d441e39e9106a2ab1b8c8aa50178ca2405a653c651194d4dfe35b923ea58f04b4963411780ba045a901c0dd24054aee20692ba907b1be441e46a38c6e1a8a994c65b2651428602090a0a573082495c5349825a4d22900c3fb24014b4609492d0a5bf07c496f52ad841a4ab28c4c6ff2311484e1a992129f7710147dd535d88024eea94bc14726b949ee20d9396801f040400751e9841a4a5a8dcc20126fd129e2de84a6890b079c93d40b7816e1212240c0c3090144c636b913090971bc442548418e6e2102086c13f0219275e4e989d680ef031403b51ab827e4a62001c0370005416e37291b888af0ff422b477d836e1df2174c3fb05d1405e8d593289a430ac49dc4ca78ede4ca2614c21f0cfa0dfc8f44865a7b632aa431c12f1a411e0684688850e8918b637e9070885f40cc6548651194a10bc655866f0c5a416c5f5463186f6218a316c62d0fc640cc6548651194a0a6c2178cab0cde4d9c65386970c22328c37586c90c6218bc31a90fb27ae1e0419183632766324425b8c968c5b40cc6548651194a0a6c2178cab0cde1a5c3088ca30caa30a486c8c570c0218bc316883b10ca3f04648442fa06632a43288ca5053610bc80b8beb21f64f5c9ec93d527b71bd45d153d986c60db45718673043609da9ebc2a9174543ee1a58a58a02f40cc6548651194a1954614873d043e403c62b859f192d2a963f38328885f10bc8198ca8885f194432a8ca518520a6c5528cab0e7619bc34b86990402184480b842f21f52a965528ba2a7ab18b431a928a954b1944652837527aa329c30f86d7279a354c55253d597461bd431687df039e2e8c447888d107642bc9ea8b47054a0bfc17a53d5839e18b491b8ca90ca2329428d86010c2217a465153d3881a15b20b0c20902c10b760a0911905ba0b6a2efc6e30bbd4f46204856880ef01dc94693cf8cfe029a002c5050b5e4f3c002853aa79f141422583ce8ef700e4094877aa79b1b5c2ed53cb8a9a147a9e4c107223207249ac53c7819245ca9e2c6470c9a11ba9e1c0d108724a4a9e0c2c116b54efe137864ea77b191c11f4d89841636229ddc5ed08b60f729c2c0d127094ee61578024a53b06dc94e500f8ce2403a9dbc891058d4ed632a8413084d428609c90a0a1370aa417c909b06454ece382875ea35b1cf48d653b1855e0ac482950e1882e438412fc25f275f032444453ad8822109a9d5d17d054a479a9d4c6b50d761ca242ac51f0e02215428e53a787fa0f72633d3a718ce168466053a78b4e167463853a58e7619f432752b9840a0e44123427d80ce4ae213ac27d0c8e09d212bc65f04ad4e8e2e586590ee94e8610d828904854e7e15683511fa94e760639140a7370d1c19253998ca24bba9cbc097272b088404444ab842612aa9c9d079103e14fa1d3c3c726e60e9c232539181821eaa950c0ed2541024603980b101214e3e119864ea71b10bc04d538b87fe01ba9c4c0c726b14e1e1fe845d07b54e1621b809aa70716e40a3856ca50f10349c0400f80320054007801f250d4e060a3934aa52f052494b537f8be6077a9bec16d26dd4dee20083dea6f3033421d809aa6ef0524391840d0ad14dd6066809aa6e70e941fd83c6a6e310142b2536f80ea02429b6c70520114dae106806ea6d31f6c3ce53678c3e1a5a9b2c3f30eed1ea61ff83da83571ea40d5536380ee031404d5361840e40029afc67b0ec54d7620485bd0ad54d6e06f928ea6b3003c00a806e837306e415b5357801a004c0375351a6a2041a16dc0e3020d0b3616d82cd0d89001e8558006a58b4b1407e5355897a15b2253c40901aa129a41bc85d106e17aa9a9c10526a340840715201874a3f441ed86770bf101f616b915c80f701ec03e864e8eab00a490045738ae61d529a7c13d24a14d3625e8526a69700bc066806e88b3116422f864e8fe70f9c1d183cf07661fcc3fd50098cf61d92231c467082e1194959867f201109a623084630c9d097e12f82690c9d4d2606d82c101ed4d1e034806b0be618aa9a2c7792687) (ReplayFast.packedGroup 6 0xc841ac80938642024c8d292608127535c19094d929b6024c19c814d1fb9212617f82a5069a497219cc6cb099215e437783211892222ca638aa328fe274a049d4db29b2535c25a87350dde0c8436584c901260ce42be8f931af60dcc55189d315f219449d543398dde2bf41b994c71ad639a444640938dde535ca6d809306421b2c91f8fdd0e7a053419c900f1091024ea6d94d929ae2dac57e82a506e650a40498cf8a9b7535c37783210d9613242be8d7b29b60d4c19054db844a12d439a873d20da456c0a682a310be20a443f859f0ade18cc20787410c9e19fc63c54d9a34a0c82424c59f10922b6444594c6a9af0c84264857d14e646945ad947f85fe51faa6ac145036149863658d07150e2db417f82a523de03d41a6926110fd531e1b99492a9830a6c9f14321a0660c82a33c52d0d96519aa52c289298d463e2ec9373231d522e2d18bb4a457168c66e46a385fe0da415486e90e6e523c35191509f87416c915851b039a3f0c00e8065041652929f8c28927e1513e91b836105360e741cc814506360a5e10293bd052d46ce0e987e1215e0bd281bc0f50efe40da603c67f0e7248ba5e1c6030dde20e4411944905da1c4a5e0c5a317f50c86365948b180e46cca278bc7176a41845e186510e8221fc43c882321222f0430183211dca2e5c9b68ba8a89f522c1b38c06a36746cc1b78bc8a3671b2c37783691a0e338ca6084b505521cdc43f887910be209431d91b327e520d6a278834a9a718446a954c1a9562a1a603d4d320c23034a698bfb17021cc4a608c06a9a72e04a458375181d534630194cf908242b486a54cd869651428d4d1a910d5532e32d90169c3b074c0508e1c8eeb084c3ba54c99ff609da912c21303a64892a63c21b25e5522e264948aa98b05543fbc7f70655530e5fd82a91769024e68380930b364c9c6634c07896a1b2c6068c090ca21d0443f923b180d530636582a9181a3024328874110fe208ca609443180d530636582a9181219443a0888110760baca248c07a122301a81bc7c5058d096e81b825aa97f074ca2452858e62217442f888b10fe4a12a5ec36705520564a1154bb8c06179aa5cc29b21b13c6e36584b31e3552de73d88931e0551a62599468a6eb01e49ba54678efe20444349466a0e70a4c839528b86da19a4109928a8beb053c1b785f50fbd52d630886968eeb19ac20887748e1b05647dc87e5211a1dc4442870c9fcb0a6c1ce470d8e8618cc9f9463f896a03d436582a702aa0d1c386856f0c7e18ec7f28328a967191c12154b190fe204c26a5285a50a1d021ebc3d7295f0eec1d754ad9f6e3f7c8d151b382aa2a1a424c8270eda46cc9f9482fa2521d12024c1f500911c3615386cb105220bc3b888130f92423426a82c706521c3431e8848a9570d2c3a2478186921e02a54c36b277125b62e5896ca94f031c05454a58136091aa51cf831f121c3c7b454a18dba176aa4fc7050d89527616886c4a93700cc01882e6a9330f6438386772301525e35e8764996f16a465b54959d0a3ec42668f9e8e6712d4357c7330d5d1aae39b8fc90d55524e33487de9d9b3cc4766817f1e1d524632d86510edd4bde97b8878a91f1f84a4746af8d461abc42f908d291f22348d15429a09e50a444546a38c7a1a8aa46d48d0b56168c634548d99c6168463d548b8afa3e4a3c0c78110a55226716818f1e5134be7c18f79099a39ea049cd2f1a0d01ce03980b10125521e339922ea90b10142b654838802147aa40c5210a3e130c1ee50e1a1c24362a3fc0f51ee61834742547d9e663a140b98dd69cd32dac7348bc6912322449d9547b9c5a068475e547997f651de2d08bdea8eb0cd432746ab8d562172a39c48d281b105c21f4c49896a209c3b6940d0ade46cc6244da182f23682a38c3d72301278637789e09e371bb478d8ee4a8df00d401985e0a8db1c1428e546b818e2222a13c4b3284d48ee2e5923aa8d314b4a33cee528b3516426854658f9a2212a31c6110a35518611c82de81df0114882851901dd514615486cf28a1517e1fc9392a8571b3c39884b328551aae31e86ab064551462599450a8bb05640a78a7ca8b701ac25454598c02515e1d885d8a8ab1bfc2fb5453807600dc12c4321904a19443989413082a0c849d154518df634b2a27c16709a9513602180450bfd505632c94149c1b1bbc70651518dde4542a25c413085145461529150a893196430186eb0bd1511e06d80f6a88b00a401684d6a887180c3758712a8831974344542b8b9650aa85ec0631061008e0108023217950fe23a93aca87b1bac2f347e78fce0c9a772c6cb1dc950ee2b7863f064d4ff636593fca8531b2ca1454338cba50caa1cc07902c550de0aa940c8ffb20947ef87fca86b19fc2324ee58dda3b92a19c4750d0d50c67b3860d1cf150be412856ea85b508c9fac7e10ade18ec42f4a9f839a48ac00e8a9ea7e3086c9fa93f10efa08faa15c6f710bd50a62e586eb0fa517e633a87030bf1509e29684d4a84b425c8f554238e6e20a4417885f211a18f419551518d964542a10c405078d504e25a84150add0ea61d4922aa77f105c9df9412a83f00cc0178246a83b053c0ac8a7aa487073c2fc4165803a0592915d05b0a36101c1e34f27882e11020b2c02102c93a7e372922a9cd31bbc9214dbf9cd23bb40b68dbe9d3339e46e581731e4d)) (q (ReplayFast.packedGroup 6 0x50a453d814f04f2267ca1481d709565294579499fa852267c1b4853d14f6222c7e493b2933f50a45b142c78d92532a14bc155273509e613c899f058e0d2c2d18a7684f3168c4cf8279058e0d2c539427983ae0a5c33982930436409c11f8243251a09e45f88ffa852f0b1c1a4834b0d92075c3ab831d0536507c870829705f61bbc45789f713be0c3ca6390b1111a1a6c4118fbe933f267ca1485a319d9267e2d1942919c250a40eb83690eae0c7469b888b1f9229ec4cf93b7068e341c5b14d37a8521bbca638d3715e5513e1a58a56a86f0a6c81354318c8a110aa16c6cd272d468e0aa91a2a853075c3a75427892617128d1c7370d9612d48d15423880a13ea9ffc49b081a1014a0392f8a7eb040c03753d5861e42c29dbc369283a4772933c29b048e4ef493352f7843608fa933c23f2512347a0ebc59706c2075c1a282c70b460d745b14821893641ca357c67f04ed1a8e25e85430a3e148435887070a070ba427c42c78dde1b242bd41d78d9a075a0f6c4bd0a864c020ebc3450dde0da415486af291e208c85787c925161a8c17f9397058e0b1438a82f705ea07b406c812307f2140c0da853b10c620843d981d70cc217d2399c3d90a4d1a8e1ae8361068a1b2c1b486ef05521ccc36592670d462d8a951cb4f286e2cb2934d2690b364a162d28a48a4d329942cf8a46a4cf1bbc2bd4fdb8d960aa47ed48539a3e1a5c30c90b08af70aa41b493d50e8615ec4295261843609e292fd2210292170a927c6450d2d490e1a38aa8a4570194031831aa443170c9e885c487ab1c1c1ea851c845b08b4327512982e236da870c381073140561d090250735400e24d869a9a6f0a4c81385ce9343172c95190d4933f29ec4d0899f035a06bc0af814f1e0a35141c683810ce6347ca43821b092642c487c901504f1341e1b4875714f626844cf814f02be341c782830f061a0e0485890729a0f0e841cd8293070133e62d48cbe97b332fc5ec8b62895719a425545cf8b5631ba155c5cf05561dfa1ebd105208e0f5c0124c0f8c9609ea5e4c6cb0e16280c17f93fe96db087c1214b318e0e1482551c6e50f7d024e551836101252a8e26b8bb5012613245089237162e03d42d18bc9239a2e040aa8347296d1efe36594688127135c04987bf06f62e041be8ab504262f1c1b186cb14220d2ca55814f22511efe26b87be910f0bfc9274853a7aa1dba31bc4b50c6d15ee43c86391fbe221a26bc4d7225a2cc404984d706f6338c5438151099215f42bd835107060cc45b682ff1de915ee598809309ae0dec264857d19c62a1c0a888530dca3c440e6857a90a72cc404984d706f6341c264857d150e2db417f80f5069a50c226bcb310dde024c1b186cb181e0df40af8aa30dba3f1491b83832442214c5fd84d71646054439a84b50f8a0bfc69b89e09547024c36583630dde2cc4607837d24422a8c4298cf906ba400a67cc09306c61b2c25a8cf917530d2c7064aa38d96024c1b186ef16622ea4607485385521cdc377809306c61b2c55190e105fe03d41a393b710a548865138a73096a1fda607cc0f150e338c39b82a9096a05548d1d42327ea5312424c6cb10912b161098c489547024c1b186cb158a2a8c15491a29783053c8c64b31966244b459892371781463e383918e89af289c365834506be135c59151e7837e5282870c2a916b62a8c25a8155285a21025e0c09306c61b2c5e082a91ad643848d1c2ff068e03d444882c6a1e33f7c9d950e18b462d6a6b5c5a314e52f6617f93fc96632cc4878809306c61b2ca65922a9663024c5ec837921c21b2c6b58b3121e135ae37788791f6e531c2d18aee966344d43a28a39068a0d3410f829b25e62cc25ecc5a319c24384377809306c61b2c5ec88791f6e3f7c5398bfb298635aa5ecd1350e8a28e41a58bd8a1c3168c670809321c20de437786cb15de29cca63888b0eda1d148f7834516b60734a6050e18126400c1c290d90b5631a2734d3d51cd1400e2648bfb19c215f4539815f0696053c7804fdb85fe03d41a382c69cd31dbc31c8c489ad70d2c8d14cfb8ce24382084c015021133e615484b50e6a1b2c57e92350fc248ec8cb8cf88fef0aa439a8159297a4fd43fb4ca781ce047a63dc349154531263a4832297e319b4a5a4ba997f651e4892859d17e12bfe6bb91e68c6f4a14317863725ee1d024d7c65b194d0c8633a87032485024e0498321135e2f1c8e687be935f26bc0498bb529b22c5c50880f523de21fc409875117524db42d08b96935f024c3dfd48b17911d46365942681270c841a9809289af0bfc92f40938126472c1904339a566110c20184ac8213015408442c98c7620949f9409386421cf4365870b01260d5499b82c9135e26c419c8b6d05fe087c91f8fdd289e4dfc15a814d1a022a1c3a88aff282e33ec9348c7b19c603d415286ef0d9612d4413941310d620a49cb88130c02515c26b4751a47e0ad4361944f043e0d5499b873d1cd115ee15682e701be1efa164c3390642024c1aa93370e7a1c2c264944f043e48fc7ee937f05461b0c15a87511cd215ec3a8814d043e1bbc36592211ad606fc62486ef0d96223444587c9104e2d6c53982ff01ea0b22734c75120064fc41448fdb012e4b2c21d84330bb219e48b780590802499a6b5caf919ba531c4458827904e12d42b7863b0fa531261ba853c8673) (ReplayFast.packedGroup 6 0x96c37782a908aa0b241a58e0d06c6424465c4455a32e29a2155c6cb0e6e217c42e877f10fe21ac40894ab0e8219445518bc114d5054e15581530b9603cc12d86ef08aa1354296919716de1f1c54544d58e6e2d5c537863f197d11560a980f31af6096c264870b08aa14b46bb913b232e13540348149027a07846ae8d3105e2354226acfbb0ad210348a5445582a603cc15585cb04b61bbc8cb873719722d4431f8a688557054c2e580f304b61bbc15482ab0a5a35dc8cb92371516053c0898d43269e34c2155c5cb246e29bc665909106c6468c65f415384b61b2c26486ef0e160aa439b885d0efe21ac40882ab09ae158c29a90b309a211540a993d70b0a2f620a9c3b10c02452c0a9445584b60aac26b85350e1613242b192370afa3ec2155c2a90d961cdc377885d10d6217c40580f305563c6c9fe860105fe13542ba919716de180c5b9866f200a4be46a98695167e2ccc5548471082202841e6866308a915d639b82a90dde4f5a26ac73705520aac78d84518c02146a155c2a90d961cdc377877f0f8a2174435885f1052096c155923708a23f6c36e918b254511464fa874f05fe4e5c1a2860123ce0b12155c6ef06ce1fdc65f41538dde0aa439b8b5705fe1c544358d7710b903ce12d81d7236e114434186cb03ae1bbc15487370aea1f4c3e6918115ea21fc43c88131046217c8fd8fdf0556511426a84d10e2a1c4431e85cd07620fcc18086010c1620fc2ec86e51406244c1a580f30652054c3b34af5a26a52ac52147cd8fa611440eb8af520662a5c3e687c70b962de4a318d0e95eb096c0eb8a7119b21f1ca4547d388a2096c36581d705521cdc2968a710fa63364a55834b10fe38348fd8365199a534c57647d383ae096c2968a710dde1cdc91b8b590c7e33023e6c1d70d961bbc39b852d05522174a33886b0dca43822bac6cb0fa615d48c086ef055211440eb87cd05922bd23e6cbc1140515d62ba8aff03ae1f3426b858519e91f360eb84511f7e33d22bacaff0fa6114412d86cb0992075c377870b05521cdc91b857509ae158c6bb885d10d62f242c287cc8aeb114491b825b0d96075c37782a90e6e20843a98575068a35ec42f885d0efe1f8443587c520922f247ed8aaa95ff1f4c228825b0d9613240eb86ef0e160aa439b8a710f8e2d645d48563246e336457f94aa9753075c410923715da33641b28ba88fa7114412d81d70dde0aa429a852d012629c44108aed06ca468c660445184b6075c8db86cb03ae1bbc154873708a2217c3e9887f2765114622884d70a6a1c2c12d84c90ac635da3e9c45109ae14d436581d70dde0aa439b885d10d61c5417f87d316f23f0e3728fc28fa70aa436587370dde1dfc408885d10d61f4c36e87be8fa7114426b85350e16096c26485630d96075c37782a90e6e29c43e98cd915fe4eca3e9c7d319813f0e29a86cb10ba3f0a3e9c73702aa1f4a9ebc6dd28cd20d61a58834a7671d04a5586511521143601e80390a190cae1b3832a904f0aa41b3817f0655114622886cb03ae096c9eb8cc114fa14b4a5587c710fe2d94372881310461efa228c1d70d961bbc15487372766516467a8a9702aa18fc4138b7910d61142a2cc25b03ae51e46608a7d0a5a5162a3cc1d704b646dca3c548ba46e2d629d9c1d704b646dc36586ef285242ec67a51b7896a12cc6604bc185360d7482d81cd25e64ef48678221270a347a597c6110bb92a7e1a583671781224603391b690e7018c25444518d9613241ae8a9e84b721cc7e084c9063a096c22888910afa057c0a78f109123096c22884d70a6a1f1c9eb8873246e44942ca8b3888a3096c9eb88730e0a1b2c18e8ff10ec221ec8cb912506c6195c0af946927661bbc39b92372916053c788857511222a845ae8b39165e084c42081d30ca61142a45cb5f112322447ed425ba7ae29dc9eb825b10e551fe2ca8a4884b71c147f891250ec221ec8cb89df14920d8c32b825b14e951e636586ef217534de2d08a5290e7075c9eb8a7d0d9621cc69b4af583ae1b2c439d4790f9b075c365923716ca0d1c7ed87c50f9a3f7c4399049272e2bd43008d529a6f075c9eb8a7d0d9634dca3cccf528d30d2ca5588791fbe470e1548367238534de69b81d727ae29f426b853528b31f1c91b8b648f8f1b2c37782ff1fb61f1c38a4d3783ae4f5c67793d703ae1b2ca148a7d099248dc5b28fdb0f9a21cc36e8d37272d50a61b08752a7eb0d945554fbf83ae1bbc154882127ea2a5c7df8b0aa7eb12d436581d70dde0aa439b85750ea648dc6bd834510be1f8482489eb0c7e2aaa7dfc36523451f4e25a8fbf105215bc36e863b0fa54f5e37786cb276f12d485d42c982aa12d439b94ab10fe21e4164885ea76733b46738c6f15e6096e05094bf0426074c12d539b8e761c1436285272507407c8c7c13d267d3efe36e85350d96204c4118fbe8fa714d425a86cb0fa63f0a8c0c6ef05fe0d249418714a1c31c5417f8b78a1770d9c3fb5049855242ea7e1c77f10d620447dfd459216534de3008603231e33a2399c7070e6512ae2558cfe953f1c2c0e6851b20b62a7c7e193d70c024dcc323821b0e26460417d88c29a0f08740ed499f8a5e324a373c65b0d0d12ae2c48cec83af165c0eb43bf86d2532a163c6e309f613dc1e1904883af168c0eb42798dce13cc27b83bf27e9075e1b48279058e)))) (q (q (q (ReplayFast.packedGroup 6 0x34444a3805500b225148158568928b255c49e894b1289255e49c8d11128e011401f84670b6e45e24a5c94b0b3e255a4a5c94f008a00fc02b805919d63f0442f862b1296180c71f84531f4d24e66888947008a00fc29489531272425c49e8dc70a9a253c4a286c90b3e255c6758fc110be2f844a54dc7807e011468889471272425c6e3893ca12f122c2334939927234444a3803f008a24f423385bd0b6e01047dcce3d1d9e061c79949399f72252c49c805300b2111c2548475008a00fc83fce3908a63e8a81bc6c917c13ee66888947206e3ee44ab5037807e011468889471e2e24f42cf89449f7300fc0228f17127a3f046e3c5a7128134464a28045007e344449c85890b0e255c49e867b082e11ba688c045007e344423385871279344621185ad00aa014c02c84af0b0a16244a089570e0a18b49aa8c829a0b19c4022803f082e41fa681cdd31e1a05b47404ceb8cea1c0ca264cdf87fe10242324ccf869a33f2165c34d23de51941654ccb80664d82641c041008a149a5f9c6bd27d91ffe022938a872f48ac1cb47d5855a2fca31cc1f50ffd0a5e153829684b309642d18cea84b333ac6888259190644942ce8cce84b31684675425384b218e412945eb8faa17aa3acc6690eb131de919917c98171cd425a86d3206d2da60b98dc69507029c8b991f28bff17fc66f46e18226426a305c6f90c1517fe370922282771c1c1ec86770e661b142ff92db027526b610991eb212e3ee2370c6e10b4231da370c6e11a06332c92446e18dc2302c5418b6906920a9c0ac91ed10f23f7c2d183251a0a0d8c4d651ed8dc2302c5418b69069247b2845c8790e8d2a0e54186e1181605541a5835d0e7e057c780857f1f9e15f2804d08d110a1d1a193c213064d3f2e32a944a85ab0b5427d4fc39f8621e23acc75920121a847e550098fbe1a743ac4d4b86d24ca267ec6510e85331632893b89853086c6624bc5841a0c6a57dc6e5253a076c0ff82e0935b40243828d4a8dc31b848968d029353042c449926e8dc32f144d689a906a61b841b1837506e2341457d8c2927e11b861a98a8319be2f148fd8b69043e1b8467e92230c6319bc31846e1854a1b443988651299645f4682887f06f61b848044cf78caa45f2662c67d21151b863828703198a1b8467b52238b463412804c5a1201231da74fc35728320ab474f92231f9e506a8fdd1a523f6168c66f51fb86f634128f3c6e5055a526c992425b882e096a8d9c37b26d946c65ce85a11779468e2ca8b9c97ef2fdc5d84bcd979a03cc6094bf781e62fda0f3c03b03cd4646050811327cd2a7e1548a9ea0cb1bb4832518b85361a6a8c0c14f065132362d08c8ca2c71bac98a515186a2057a895c36b2255452e3dc9034979f2f3c0798c14a1c31654638508f81e62e325eecb9503ae2f727edcae70b4a2b5a7e1cfb720ad3efe5f581d717453eee2d58c549e37168c2d48c8e9c2b19c42324e0d8a6a024a429c66d283e214a6bdc1d7143135de952843c9ae747c44e94d5d8de629b2193c36b064d32f665e85a318d932f62d2859f197935560af929316d935462c085be9a97162c2ce8cc48b9b0a6c1ae85cc9a874ef434c47d98f621f62353c34b029e1dbc353918c8a5714ac66a4d3186e6532a665c6b11fd132e606b84a88af71bd42bd4c118cee4c425fec14d28312fce1a8833c8ecb19f43b24be18dd61944301931a97b31944a24930b0e812f260939344975328940798a0e96df155c5abc6d90e512d4620091628fe31b5c3f84aa38c3e1a6a3f8c66f0dfa2a8a307c7f10c1d2cce33d846495ff119457ac3ff07bd2aa614d82429547187c9b390f31fa61a54847872693df1b8c1e28445266a3fca42fc85f13de30424fdc40b26d527be4f78be10b422ff24f7d12517e616745fe49138926171a439c14700de0ffc204846690bf168c5fe43d187a2119a42ec4e3259920fe25e85470a411eb6235841d26f5079e0f387ac906b047408c870125b520a609f900a86870ad41a148178032018c082400587d60012408c2252361202e0df85de8fef104c42347d3900e4ed23e6c1731c291f1e11493ea822f015408b47c586ba52923bfc40d25591d9e36c922c8eab1b449d54153861a054a3a4c28925ed198e09587548c7f1d248e1463da09242b4a5f460b855246cc82445cd87421a6418693d48aeb4f7c3b0452d84265094920450d89361a6226bc4050ad10b2610994252091096e246846482a7081c16f40f382a603cc25984b504b61b2ca348a64855701ac439415382a603cc25984b504b6299407984b3096a1aa412d8737169e0bfc1a391510fc2470a0a9c25b01e612cc25a9237197d03ce079825b0d961324377870b0552054c15582c909ae158c29a91811aee1b2c39b885f10ba21fc43594ab0e8242cc32886011aaa27f2164c2ab02a603cc36586ef05521cdc286887f10f2204c42f91fb1fbe18f46bd82c90a5a46046bb85b9232e352c41a89fa8a1b44d4a5587450e820d2432889ef13fa134624d84558cde347a155c6cb0dde0aa40a982ab09ae14d422a862f0e8221fc409882309a242cc1d884d58c02464222ac7371f850aae0a9825b0d961bbc15485ad055618f42e5862f0e8221fc43c8813102e208c7ef94451af60b24296850d27fa3b946bb84d106060c042dc85b707e6352c6b9883527210b26365815301e6) (ReplayFast.packedGroup 6 0xc632a92ea805f193421f400d8062003443789c303ba21e47ef802f006600d430085dc805f1b7401889cd0da23954478865f207e00bc4aa82a70692084c19489a3117d0776018886f13861b744e6800d0da2333c45f402f84fe00bc01990c681571944a54405b8ca200461b293b8801b227c72a88c50062244402d800d0022017c7f480ab11f6465c0ee8903014223cc0e98e1e913f21bc4838e55118a00c4488801100be018438186fd03ba240c485862b221a23ca437d0a312360d4c437891b068a227a455d08d110a33da44fc6dd113e0a9446786cd1156232ca698984919f3954474894d209242b44a448cb8da20a9417f86ef1156534c72a8033006a24fc46c88d30bba0d944bd8601205d22ae37786dd21ea3954019803501e6233c4a188d30bba217c25a86011341227e01894bd125e24dc48a892329a6234ca3786d1054e247449386b1096a1bac3af83631a5921be017803311e6428c48590c911ee03cc47e46418e6a1902018c6dd00611bce0b68eee8063429c01889c710de00c44df86f3006600d482d85e10bba243c3638601277624ca44ac2a7251521be0178033219e00c41b0886f2146271a437c031005e00cc43790c912a121be37483450de600c494582a706ba243a379ce5500621b7447643bf8daa4922122c3490bbd00c6122886f0062395437988cf077e232a379c2450de521be363946e8eb3180481f4245805e00cc10f835304891bcea6980310de624fc48a86cf1a611bce018865106da177c1a594d3115600c432d86cf202e227a2efc36d0eb1017623e8fac80631bcc01889070da2235489a88791f6e39544729057125500c6379805d12fe1b9401894d710dd00c6379803104b21b9402e897f11aa00cc01a89a70bbe261a018c6f300ba25fc01880351fd621be4c5859b13351bce49d802f0066434402e88df112a19a443788d50caa1dbc37486f30dea247c4978031006a3fac48e48df8da223f244ac86f11aa395446286d10caa00bc01990c90536434c4678241054e083c624486f91aa195472a802f006624641b688c506924bbc14d8879048220947ef820f112a21bc46f49199caa00bc01989192192233a48cc3732196245246ac05d12ba2354a69895891ab00bc01a9473133a23541b690cb1231235672a88d4933b3954019803529a623642ee88d30c0225ec827888f1076435448e495d80ba00cc4bf8fcd12b924ee1ae891a8eb3084c3ac491b805e00cc86748d591aa167c46f49199276167c4a148fda9a623f202ec05d133a428c72a802f0066232c49786690dd224643ef836d2192245248cc02f006a222c3b6917b123624624cec05d1255252601980350bba234c30090d51369234e0198035165d017601780331292392c851805d133a075c864894280bb017c02e831b1caa00bc01a85890b3e2f847eb88e9118a235417f849328e63db46e28f6f084a234a7ebc6f50d9e00bc01983730c6e0a9415490c911ed392e4a486f50d9e3954472899b120e0dcc15286369293392c3728031005e00cca7081d706ba3f5c8678948a9c300bc019825906ba433aa6fc57d0889537632d8375202d536e3729194a14f00cc01a90a6a9b305a40b38d96923751cc491859f1235535e0188035097a150c27c506585fe0a94162476b80721daa4c3c6e9006200d436491e110fe208c38890650a5213e425e8589130d177e30085dea9a700cc01a86e30bc1531e35884f8a98b065c6f454c38d8613eaa60c6b10d7613ea931c6c309f13a7676c92631d39429e36b85e09cab086c017803305120902725c0310066429a6c7cd8f1caa05a472554bd8dba24ca98ec6c9263952de2a685c2a96b194482846dd8dba51baa55c5a90b56258aa52c5a30b562592a50c35302b50a061268280a9371a141fb828485b749dc37282daa91f137c27686c4a9172f8452c54799af62a4aa34d24710bd1d76358875ca8cb28943589465145e3fa42d08a1ea8cf518c51154658b462892a31c59b14495166a168a04a8974fd451754258b0e2892a0fc59f14494fd62c48a24a7e341c451453ed802a04129f5c50b0fe54f9e0a393df8b7206c29ebc13f03614f5613380a6879f0e8c1e741ab87da41e207ec0fd0f1606aa984c0c926114ece106907aa7570fd424190990a754e5e28480faa723024c5a3538b941a075c511501d841a40729bdc0cd269d4dae532858714cd4d862de9354a4a304e4928535581aa4d3e0a381b0a66b03340d848cd85e62332992c4e70af94c5606381b0a62314ec706853ea61701d405d808ea613099c8b947d9860e1f640e0503d8d1240f467e52f982aa33ba97bca2f02a23012956c20103bd4a969518b7916520d2c50152a3a5460d341a38c1aa5472a5c1a48a2e84ab1be4332836504a949be2849392a48b0b5c3065233a23245742b88830a45b4fd4594522997a62c741a48b88a44700648ae51fb86ba0e828f9c2a706920b128f7c89123db10242564d119a2217fa84dd245196132d65bc8a9701ea32d284ac6470d2d3e9e372949b2451371e5468a950c062a42688c0931955320e204909497c3024c2ff43a7880e0e9a4abc5470e49252e32a86c90c064c2489a49478c4e18a403749459e6605cc0b48e8525323c4249ec6b10d6a320a49cc9391a22251c022803f128a15344a0894b0b4e24f24a5c6d508ce16dc3a649459272)) (q (ReplayFast.packedGroup 6 0xddc54d4f398da20d242bd4e759e723d941608e749faf3a1493b8fb096d32da473a4fc38a5240da667c4230b01251e0d781ad199e251c2af85bd1ed9333e0d781ad199e251c250932c9f7f128c25088f10e5a1a4c1cf4fbd81423822430c1d30cca0dc410982a9222a2182280c6ed1072208c91d85e70a021c427d3cd110b162efa6c8ce5702ee36427c2c2ff0dde1c527b7c1db03fe08043934f498e6a40c274fc8f121d1374603591c485cb081c10682e49a33508c27b4c11a45a0da41b98a9a97fb08241028246954f0b8415781da954b036494d407b81a208cc03d938c937b009c05d9078922b0d2448a49b98dae1b124cec351133926ce0fb949a932f0e6410182e092f31b5c39349678d5a0c923f3c3550ea510563f3941280c3105403094130c6a2a92417c155105d256e2098aa72269240607882fb203122d620584ae8be317c47fd47f78e6a1fda408c419075d1ff67a48f848f470dec90285248f431c042a690f28da71b642ab86338dfa1ca22bbc0d1095115be20184a888571b5c2a687010e4a1ca43118625063215bc022842b138515be380854d210510ae608916686b71c8c1d0432786960c9a1acc49b231505364cb88b5102226e40a6817d868a1d3a0a6c02700520d6431a8633029a217c0aa817d0f3e20947ef856f0d5a0ca20a6c8111372009c014835b24e23f140a686c70dbe05f44bc87a1096a204ca224359902226e43d1842b12f215dc42f86d306b224022bbc6a10d3e009c014815502fa1ff43cf442b8f461a7c013802d0aee256c209842b100620940a8856e8aef20444dc92fb0aee009c01689b28f4720444dc8027005a00a40a8817d0f461e84403881324aa256c4b3897925f615dc4d9c3c51f9a08f46e84967896a51121abc21f06ae50640e68e9f28110b2e36882a70595204640889670b42265a470c37b0ec1177614d85dd0c3e072c34d88751bee0c643964811804e00b4470881112b619547de899690232044a5c89b2924b009c016865524a923864cb88b5069a0d2c480885f234a0dec7b748119022256c5fe899690231a0c408885f1a32265a408cfa7082e204447090111d3e19ec48089bd116a0d344928373135d3e9e3688e9f12012ff63418d1910be1944013802d082610ac4018807104a220489a869f0da215bc5fe89009a3326cc3288fa7201234627d3c34b1169346668c88e113661944013802d1f4e256c7dec4130e8e41042154fa7a5ae1cec7b7c5a3137934668248924990702ec0f48d19261500360068c82928f00344a347ff801a1ffa4f7c00d13dd1fc600687f09edb00349834873801a21ca2e6c00d0b9909e60068278858f003416343d7801a0f5a72ac00d28e103be00680ee9c9700347f94df7801a42c26c4c00d2141353e00693b09a4300346904d2d801a3622667c00d2655232600688c898c3003490f4c49801a441a614c00d22090a460068290982300348b04bf3801a444a43ec00d10f92f6600690a890eb003443a4b2f801a424a150c00d054127ee006905293c3003482349cd801a41724e3c00d2019270e0069000804b0034012406f801a01ba4dfc73d02bd26d60949396838b1b941c3838d071626d47ea894d05be1af415886db0e4e051c1038627038a4d5c0ad41c5801a014c0668165038926d606f89b502b90a1e0138286936b0e341c3807901be10869488242810f021c21049b1a85a249c43449ad8e76527a4d3c6bb0d7e1ad49a049a3a23a067c0c68ea090a70a6c429491b81be246a4d0c371210923a60a388e885b7050c16d499d855a3e9a4cdc36b1359262e3618bf283cf00ac0f3498781263efa4c2c6cf276d25fe367912a89bf1afc26f48118e7a20424bdc6d123e5257609c81b092b31b4466749578d922f62305c3650c152476091891c91f7036c47d48df8196237a1e7c3e7079d136615684d892ab03249ea495186fa30a24a6c6e52381252637291ac85c31b9417042e78dca0b9a4a1c29b127f0d4c9f1493b8cfe4efa3aac7310ea918de36786368673191419c470d8d9e1c3249bc6cd277504de3728136926713fc953492f8e0e3042495c6d324b91e063688780924f1b344f049238ca650fa48fc00d081a082c854491d81b203da48dc13f201647c40ad491992323cac0d28e16923306440c78e2e905f0d2c41749158eda3f2415392ef0c6a0c8a488cfc32269243e1a591c2921700341e284c120ba411c04b8442864f053c19349079d9e064c71e4903830237da462c17f1d9d1f0625e854711890a060f487c1050123f64d889a50b0e25d247dc16f25350b9637282e491ef110c2208403019612b2479c171261523c60068fec91db00344fd48e9a0c615aa472c143291e0b6a46fc45d0151236625e87011a9d235639e82ad2641234e03380650c55233e00686bb0e4a4ea4106919e91971b243678c9c918b1b6427b44df8286137c16d4321904642bc37782ff285a0bd43008320917f07a41fa8135018603ea44fc7010db2255a437c289246209d43be93bc8fcb39ec0b98dcc89b31b941ab82e089a7136434f84d28ee31f948468771110a15bc31987468dbb089413b4161801a01bc0b0820b0e4d177630f93cc83bb00340208c6080c31b3c8a793f280bf465c42f40358d9240fa019d04921123ef2006c00d006a416a006c86f001a465c019803500be0184853862b0bb9) (ReplayFast.packedGroup 6 0x362e6c58f328037006c05742b7a0ba3c2c0b38e80802f01bc9ac8017056e26e230ec61d00dd3c2e7ff8f1c9d933c2c0bf8ec88837106c22053f3883602229f8c15f0fb93b1601c8ec4a7ab138c959520593c248149b853cd9a42406274ac18b1d91393e0b98472966719ec66f8b329beb00e46fa4da980ce018c2b44da1881a18ac03485689b2b381c74a4d8fa3da10fa6c5cda91c9e05a46ca47dd8fba363c6c58da11c8d4efe6d181731c914e361a3834d170d0b4e47282d327194eee7e894c0a76f27e45428349144d27fe5498a2b069227fa74cce99048d4ec637184eb1d32178294fc22f0c9d3a660a180e3253e239273bc43d013528e673b81671df91f3651c87cd1cb528e674c817702ea36523e6c7cd1b6911ce3418a3908e611dc518539787fe0f82118c2310c9d4e360a19152a6fb424433e94c89e871b8c2ed4eaf9d5e3d941798f42a6e300944e683aea58b1b4467e5077881a41da74ec40d1d39364e014802d004e364a6fac03d1be92cce1ef8b32a297119c1ff8e929bd30524102831a9bcf379c6f44eed8d6e530a744c1851d1100de01c80369d3b18ac10385e09d2719ec2358467083a0f7a744c18b1d2502de05f80b69bd33a746f48dfb033e3a22709c0b70186384a6f5c2bf258900de01d80371bd53aae32f914a9d1b3aac776819f1d193aae0cc81931d554da678e8e25030e3ab2996cf1d02fe3ab2995c9a31c5e3cac0c38ec29ee304b40978f708257030409553218f1e1e1c9be50c7807e431a6f9c1931bb9379e6f48df3031a06246f3530b86ce2aea983c1c9061a0b7a104c20304120b7a711ce39030e3b2a240c03f018a01ba095c0b31c7102de05b84811c4503f609580fca5f710342b5503d8ca21b2481e52ef880e0e9430983dca5d7192422052d79e1a3cbc0bf8ecaa58b04b4962830a9c2702d470952a78c5633ac03743fb808a0fec037529b863a0d3a6fac0371be94a2e06c8114936b00e44da52719da2061c71f41ab807a06aa824c2712539377e125824f1bbd3b7636b85d88fe71fcc76e4d758b0a29f26b8c3ff0a2a04f42b54d6f828e4dc23f9c7f30e7641223f9cd750e7216b49388d7d0afe15f421184c909fe16bc6bc851509c635c46b7844b0fe54a165ee8c6c932f0c344cb52718b5a35f435f86b90a4249540d8925d8c921ce42be857f09c6475292ac6bf0d7204e40a38520a1c3162c8704edd9aea16cc6a64db39b6605c476e523b9e8a07a47ac4f37857e0b0c79b5231a8f228b2916c13d0ffd487e0fe81da860b4da41824be18b2e2f84748c5a3192d369615a898a8fbb363c0bb87dc86070c0c17b81290e29362e0b781711b15363e6d28d8e9be73a4476c81871c0937a66f98199030606546f44df39d3a06040bf8df2a3ff47fc0cd94c4a3ff37ec0d08e88a3c331cc5ef8ad90c162e5a8cecfad1bae10947cf4d4f889e112c71a46f38de637023b2c1d7152118de0798a4485ab0ab416a923714590b5615691ff144e28143b28a2f0dea229c8b082d510f23edc81d87df209e28a4333885f143e353c249919d28cd0b561568a050eca28bc37a916105460b54510863714490b568f082ad23fe289c36186b70ae23f341e282d4a3c30ab450e82ad22f628848ff8a270d7a487c8f08a2aa43f0c445b75205877200928ffc2ad28961d9615691f3143e1d94a128a26a3e71af47f44765855a1af43b2910b9fd2287a3b2c76522160df44eb510b855a1af49f891970d060ab4502885f03a6092415781e3088e0ac435b85a71446262c90e8a2b233e442a3b2c76513ae0ab45029161055e525c33a885f03c6478a8e2c1d312ad47063b692f0a32b1af435b9194a35b0d8c90b519f88020ba48b7519393b227742cc89dea30328245068599141d45868b0918106de462e1b38a1aa30345848b383630ecb1af43b2516786d60d9c4ea5161855a1af4502837106ea275c7f88a2e9f7f1bec25b90ba90eb3efc25084a310ea23c414f839ea0232784808514f8b8616fc476c14501aa23b2895c6e5293944768ff9056a22b12f42a284f8a227037c932400d807e0032886c3f903f21c3c9c9408580fe021413d498f8052263a883c43b2525441696d90288acb051c2b250f597320bfc12c50a78b3a29da00dc01b214d434e1b28a1a9c0f043c86e817f030e381a868cc730b42336a865c2a705522c72864d3a909f1431e064806ea1633974728817f1c89428695090a099c71bf465b4cc99992289c0a88bfa9993053c0ac8a72996f412465b8cc90b3a338a856d3f5144d42a606380c9073d429e00c82b6a147162c2cb8a7c9133010c100806e835306a40a78899230142868c981629e43032c8b9837902bd395e24a849100dd32de2d18cb69b63168c6c8c5ab1491317e62f8a7c96d32da46d88f2102f2395a5b4cb6902ea364262fd28514c911f663385a30b5616a462f447388fa11cc5274a39950228e423a8a4aa127315c2d08c96a1130c4446182df05b61b6a842c37313ad20fe380883ea0bb3bbc78690538d0a3c4a558c58f156141262cb85910b163302823c19d2083068c74b502f8e0240ba818c5b30b623eaa817d4830e49405e1ba837715312e261b583771711175e5668375155907860f089c70dfe186c2eb85f6a01b4d5c9ac8162a01328442c48a0e97032e042c58b7ea0032e241528b289fe709bc87f864e9fdb))) (q (q (ReplayFast.packedGroup 6 0x5c6ad85630b72110257fc37b06a6472a3d5c6b10ec11816163913b002e356c2b18d971b1e465c2e2848b272e37d4910812124be16b4341935928fa2bfc9388def1d0e18140fc94bd0f55365e0a3929726d215a26c7c5c50916449a6adc2c70d06005c8cb9359226534662b885c495ff00a40138d96858f476489d873b058e19ec57f93af1a311816303860515110ce60c2833895ff465c00b913b058e13ec3418aff11ee363c24a8d1922e6231268cd197002e44ec16384fb094e4d7a57fd197002e44ec16384fb26be0dec33d914b2276465c39d868302be4b5c469888889f719ec94b914b018e029c00e841f15fd0b1e6ad82c71c6e1106253932a858f356c0a380d327be356c1c691970726472c0a38683197238dc9cb8017058e15a4202815f09f50b1e6ad838d0ec21aec1c991970d62472c0698683197238dc9cb80171a324ac40af86831a3240b42208d4f0bb60b4410188a9058d356e8cb913b002e1a0c6ad85631b5236840568e4f1cb623dc3424e5ba442516c2e24e4f802e356c2b18683232e3684711d29706b5356e8cb913b002e1a0c6ad8e4f11a6388c05684a786f6129a727ce4f09c64532727cd5b2276393c1bd8e5b224e129a743cea10342385a72dd2d722ae1a12727cd5b2276005c3418761073a0e7c35886bb029234642b585c50952449c915835102be379a6add197002e1a0c94b88e90b723ecc83b8d5b070e091a6adcd5b0ec532e62048cb89c6f511489c8fe69b6b3fcc4444d8f8812457a6b7c0bb017a3d7a221c4430ec11f963f28f2891ef10242db915e90bb3a1c78546d5a1865364a478e508acb032c25444fba33a11046a782d11461110e3b186bd2499110676581a11c71046e6cf81731c89006e32886531481005e7f78443242e51141bd80170d0644f400d811b0882129e0af8f2c888744f4a5980170d063fbc89e801b0886485c1c1913d0c8e1bf412084538baa25e2221c645286210fc2db8fe123d9046e37e873b027a046c07480e71371110632284411fc235bc6c744418b7216f495943af82ee05d46cb401ba42e445c00b8fef0d06006c36a83af0882110c2af8cb90b021712221c3af00361b5400b8fef0d0612942bc8d8b1b6a11cc8ec8ec888830ebc00b801b0e3a1b547f78ff5088247642c085c5224e240a220c683094a51ba1d7c01b002e1c7490b838d075d0ee62298e36875f3fbc253856506b716e47d9401b877e006a19cc18b1d2d0cb69df816902ce363200dc01b002e160200dc01b0abe44f43238fef0d060ce419685c50952035c121432d803615847fa8fef0dfa1cec935832c8673006c2b0855f1fde1bf439d86830672171425480cb25ba240a19cc387242d0cb696e944a85a33c44742816d1bad006e00b8ff51fde3f841688fc50b06006a168c0171dbe3fbc90b91d91c9d006e8ec9273015a240a00bd13d232e3fbc9cb86fd0e761a0c36c855d0aae006c1ad8017055a057c22086c30c8a191c19684e3087e0ebc8f6800d05a10cb6322864708860ce447b83b905a3014c9f98d20802f1b642ae855700361cec37e913d06b61b0c16893050d063fbc220855b0c8a191c19684e3002e4ccc121444180ca1102196c645078a110a168c73b0dfa44f436c801b06b60cb41688fcc88834abc42e432d8dfa485c89e801b0e761b641ad8441065a1cec8504441a42e1cec37e913d0db2006c2ae86450c8e3fbc7fa8387070a0e0c22092dd224e09043be90b1222246021adc4dd293d006e00d9117242d006e00d8557077e15fa00dc55d242e1b6400d84fb0982046c2ab8fef0d06129472794c5120651141ad401b8aae157436c8fef242e1bf439d84dd00364b7418891951c9e175416f4e4f8d0612941c38f331cb63a5200dd1d90dfa1cec26e85571fde1a0c2528ff5242e006c72794c5a27a155c2ae8647298706c4069824280370dec1c3801b120537c66f88f2885cf34841735369880a1112938d2711e693a1e6ec81731d01388e848840d205a3a1a342cf0b24e24da43428e22a97b02cc05c8d86a93f1b1426d9430a93b0acc0124e239c463cbaa4bd2b3259a138c2be4e4f9e66375c7d68e4f1d09135e27584d6a6b310346d0862b040e3f328ffc8a90b4222ba888d1ff1bde44449ac82f1030237e2860c16702ea3c0a7ffc57d1f650ade785905d056e059c7ff50b1a162525c86044418882138c21f549b82da05bc6e65497a162059ca47c1731b55217642e8338a9073b4475686851d95384e3428f94816f02dc70951d58c8a035406691d4a8f30bcc1788f6aa7ab3b0c75482ed1d6547569ea91d4a8e30c4417045658aca0efc206946f8af23ecaa25c9071e210d6e1ad8fb2a88b099c7f3543f9e663e1c0b58f10a84b033c0b05423803a2bd296bcf0b20ba05fc96b8e070d0a3b428c2d1851dc23a840ca8f2aa82713b41694dd99b8237643428dd2a813139c7d95185a30a3c140c48e96a30b060c8c24e819d0239aa8afcdd10ad53a1e848915f073d3a0674386851d014fd695d8fb2a65b309c2d08c1c9f673eb47b186851f653cb68ff932d26b112be20484ae9dbf0efc2c14e5b88e6362c94689029b6b3cb476f8e5b1b6a05b423953599c12061c74b532d830205fc6fc50dd81920582462c8c51e653ffe73586851d0d381e9968eee918b23147884d959e5e3a040b38f0c92073654703890321b9) (ReplayFast.packedGroup 6 0x4d3c063838721c137d60c58f0a938f039403c94a09207138ca424325866a151c1df857c85470a8c16a916106490cd63418903066a457c20681470ada12f44e3934f11a61c1c88b49c78d06240c19a915f081a051c2b6934f11a61c1c4e383351206457c9a780c726aa10340a3856d097a4dec47b944b1ae2119c6fa515f866a240c3418e0122a24f4c0a4915ea30304f419c515fa37e0e7a743c35302bd09f613e8e86a2a312f48df9117073e1c1c3bf51178dc6363a4e3cd7d28250cd64e3937b066a271c8618e00a19735140ce8d6c938f271c8658549222e45448908fb2a2a3480ca3e51179206271c6b885172196152488b838722424d3c3b080c708ce181452a85971495445e7d991170d06365c892907ea22f271c8658549216a36ea888d1512015271e4e38fb2a1c306840d18e2e938f0cd4865854922410cd67d990cb0a92151419c815f237e0cd41cf8919019645cc4e393f6a1973ecc48184090ada051c0a4839f027a46fc19c50c381ca49927ffcf3303163b3a481cfff12061c742a98d7d1069428e7c98ecf033e38f27ffd0a312061c8c1cf85530362031c6ad490392060efc2a38ffea1633c2c0c2905ca1470e1c1df89030aa6151c3808fff0e3a35f499f91bf118942868508a4b0b4229ca850c58b28fd41fe85190019ad62a1a169c2d311c93e860a0923285a71adc169435ba3a20d6a7afc5b924b93d0e86590009dbf048c96743b9819a0ee2764c123251539561ae93069c4304fc99a4419883252ba12dc67104b5137e35d84de81df007c077428180760a02353c36f0d4d26ce06189b28fb307c43ec494b8cb2252a688c7071ca9240e2a985511206010468880cb11e23882762cf11033a3e4a760cf5d033a3bba727cd4d030a3512710d121073e3c84700cf33030a3c42688c9030a2a34442a98e231c9e44841cf91bf1b7537b67108ded032a3802481cd110e02154c890890308ba149c2628ec09207154c89089029c1f0cc41cf49039206057c1988e0e9d8342044624e0f9c1e06440c58ec09cb73c6475481871c3d36861bb836f0bad34463418d111b2e1c046d0876106f6396a6d0cd7d0e02151c16d86831a22154495b8da09c27384c7c74e4f8e42393a6c7cd8f02bd3a76a46859721c13a560378d2105c9396e0af8dba9c9f154c41a4e37807a3b12711c6430c9211ba312c6d70c4a1c9a6facfad05a211ca6ddcf111e66060471e4d118812035425649878bfe261c6884da1a8fa35826cbc0cb23d9363e39e92269ac335846c78a550b1229226c7c5870b2629f26b0ca871496167c5394d41849a36ea65ec6d90e4d32e620687170ad1301e05e932085a71b0416948f78dc64b9a43bd26914e229f42cc8a5490634a3480d9363082e301a342ccbd27dd1596463936289f7283c0eb8a24894f35840b58d4086b74a740f182af05c109be0dd823e802f1a0c8cb801702864cec1378fef26be19ec1ad85631b5236849e885692296337c20f80a704ce3ecc9ad85b925ad0ce619c8ee1032e3a82231c0cb22e50d6e137801709ce4d7c1bd815f06b64cec46244379e66375c0b48f1086b709bc7f79197227613ea137c0172676050c137835b08c6158c21b922126b6129a21bc35b04de118c71b80172356158c2dc843688c7005c2758683232e09bc1ad8463229911067d68ecf1f4a3e7c22593ea877320c4961435b84de005c0a183b90ac64f4434191971b420d6c910935b26764b5a1adc26f002e050c1dc8683232e36849e8835b0ac50ee61dc801722260ee400b84e7251a10de99d944a82c701e406f81628773005c27384eb267644ec1dc9431088a1d8c893837b02be512a1dcc01709ce050c341844107724cec21b944a8883005c27684eb04de465c3418e9d2812005a21bd00b236a057a1dcc4090ac90b1e1dc8fa084df1bf400b873b27620b6a12ec3110741005e8ec8017058e09bc21b86850866097480d84408d0b10dc00b91970d061a147f788f7229644ec80d4685802e09bc0679293058e129e71b8f2c88c710348164437802e09bc06782c7232e129c21b8d8f08c63fa221bc4a7002e09bc06782c70e761a148cb8683086d1a1633d940a84bb44e412e93a4886f32e42e28563257608e47a1427d831e062c6fc426f858e005c34184a704fa388c8cb873b0d0610dc9468077018a406c9af826f25964a4c96b8df509c6368221bd1970d063cb4342807926b2234c04d427d894e005c6cb8d8f1fd210dc6c7867b1b2e102400b84a7058e09f48cb873b25b221da6c7c017251a356a231c463086f10dc24594c10ac5118e2e28d8f08c5388e21c88f69beb368483b84e50bc1365e25382c7232e1a0c2e293f490ef21dc04d483783a620da253cfef002e4a3490b84a7058f0b1c1c69217002e23a41c9838d239616e40af913b2036512a163c683058e465c6fa93591b2d37d689d82c7002e406c066929311d216e4a254d979c4623a2163cd97227a191434180171fde0b1c90b8387019a051c0d885b9087a37d42ea93bc9beb485c37e838b12f1365e00b913d242e0e1c3418fef058e03340a38983036221f49de85b9040e3eca6c7d3bb0ac5356e71e8d4f83423b3a606c1c70bc12dae606834716d518166a7907e858f10242de92b684fb09f406885c4802f47641638017232e44ec6ad85631b52181405680a70cf6508c89f46058c0a)) (q (ReplayFast.packedGroup 6 0x267c29a852a933f267c6594ec780d6018c25648f39d8e23ca3dec1f50f793b1e8188ec691e740c47984783817607d43c188f29dcf101c44c4ed184ce0e0246fc8df003a4e1a45ac24b03d217ba38fc0d70d2622d238cc71f0e321b12763c5af1e5d03de09780f683333b8470b81991e553a3610f8aa89ccf1cf41448e11a3be52cc9174dff8da253725b5d3b716d64edc1a5834d164514267d88ecf0a123e926fac6bb09e537b61ba836f1409379e79981751d0933fe8b38cfe96072c0c12c4ddfa71629b267fc9d706ee33fa6c1d2791b0530461a38be4971330445c492a29b5f4a8c594834b16f127f68e989fd151e0d245144b89979e0cd41a48b889b0747d45cc4b8997122ab26bdc37117113506101806e8baf4c2c2eb4c11a02e304458e4cff86e2286a27ec22506f213f265ac6db0d7a3f5263bd2a31405316e34983a0925728b44958a92979f0dbc1bb8aca89cb27a49218aca862b0c54272421d843a00925d2cf330b623ec25a5c1010206009415091a0963719548c64b03979e32c240ac81515292716322869884bf19c4246825f21b11d9612c8a290eca28524bcc097240924ae6bd8a9691fb23f4495824b049e360a495cd411b0923f647e816d049b0934125824f1bfd0936702824d1dcd23f66ef8e67049a378240aca63145e03cc50d47cb9d8e3b442f28ea88f4f37e41268ea888d30fa41f78f9683531034204869a8047008c2a985510f4e06a212fc25f08d11e9e1c983850542010401f90db1bcd06a60d4828f19ba168c680879fa24a10523bac03f008a119a312c5530aa22fca2f1cfa525d23d520d4c3530bc61c040d4875f070a008a0d4c1a90bc7178c14d80228bc70a3c2a885530046165c4e28bf28b071b445a344e5862601ba271c6131db9134e050886086c30dc47a641a9a24a3fd41df8547051e0d140d484d309c506a60d48cae8047008c3809071004644942a3828f06c2138e652859518b50d861b0802320b2134e1478ff5068a12ac6048cdd15f2084c1b5870c8957449424fc58b0b2a31aa20acc750b4233721b0c023077e1c041479071224a33fc2ca8c8483532c0c6098c8519da084c1b581590829008e1a9835d06c2151c2a887010352237436b8d332332008ca104361835243641b0855109561a6c24f84d3294a23c2269c70112f112ae30f81a886c30d4c1b083bf0a8e1c040d488dd05b6154c2a8834509a612ac2c1861f0d361a5c89086710bc6362c0b283c71a6512ae2a885530352436438088fd0955134e2a385530aa2298c51784e309a6290a271cdaf151a172c36787310caa1d0c43c861f0d2e354c33889eb0eea2952269c8c10e0212ae30f869b093e23c4312806e86c30d741df85470a5232d425541a986a60d740d48547051e0d1493b836109a62d2c2718bec89a70efc367879f09a61b3c2bd84e514291e7e5928a2909cb03d42be8e8489c71b442bd8ba489a715ec58d44ab8afa3f5a1b0c3bf051e12aa0d4c353051e151c5488701182a4be41ae8a9119620efc689834521362dd40d481a7054e05ec3cf87a71fbe221463b41a9854e0d1429481a906c20e7c17d872112561f2c40a945709a50d861c1897883530a9c1df8d131a021c8c1cf83610c6a06a21b0c36322fa43c443c411b82363a82147c361051d106e01f90dc864b0bbc739428f864a0e3c1c98385051e15142a4841b09c600fc854829122e615fc7998f9303063c42271c57f1e663e4c0c68e3c88370c9414785490a8a139401f8bf2851f0c941c28393051e160c7c9858303223cca147c28f064a138c11d857d1e4d0a3e192838507260e3c20d823b1bea42a498b908722863f9c1478ded0b0610dc6b04df5864a0e141c989189bdb15142a493568837138c272841b080a151494694de88370c9427184e5007e421c7f3928d052215242be841a89cb138c2728545080a0c9411d94de89cb0c941c2839326560c9409e804117e5138e27284e306aa057a271c4e3064a0e4c6f685490afa3ffa6f6c4e5064a10241c2839321b60a446c7d3c71231139619283930672138e192813d008210245f944af8336384219ac36706e6175a192c4e3066a438425e854709ca0c942578683269e234c3838d8e89c70cd487084bd0a8e0c942578683070e4d3c469870706c215fc272934f1ebe1b14063805326f6051c89084e323aa00bc7e6864f22562cbc0dc80e7033d371e871824b049e387a6b8c1a3034a37e268ece7d1b9e05b478246f38de639aa0cfc9c7033e06540cc8df8833f38240cf8e96938f38bc76181931e09240e7468dec864b1a0c25790e122a20ce428b833521c213941928d71097a393c481489194aa294450f81d7141121764fd94348bef105c87c45b38b6634d40cd8d1c8b6706140c78d1a895f16cc2fb8549224217dc2a4833509ca16cc341885d095e032c4484903a5b6262c3624891912246fc48c48918672145c727933e90bb44cc2fbc3350b661a0c2048325112215b409e814923de4e0c2fb885d237e4caa42ec5b308120cd41929383230215b22fbc45f0afa1ce46da839e8b670cd42d983610afd16ce6fa85b326f6271c85845b39bea145c1928d71066a04f448192cd0bee21ec6ec93391d0214442d984e51b1e41740b6907e8b6722449a786831e162174a4585970b66371c7d7511782da4172870c33506c215f26fad4831bea) (q (ReplayFast.packedGroup 6 0x274e2d185a914c9211642289d299f3168c67c51ef9416075c51051c394560da450b4e678cb252ea5e1cd4b1786217a6d0c7571b4139361bc91f106a63934733518b9e5a51148c24e9b9d3606140c58e8e9df3147428f87071df242d285ecc1923862f4276ccb9f10922d0259fcb9d167e0bfc6444e05a5e21b3c3648a5e9abb1ba46ae44af830638142578ed89c0b06140c78e049f6b267c36a4f4da31628ba793c6b71e99267e9b18f2d023a42f408f48d991b243a20c1c363030521762a1899e87973ed41e547758eea217243ac94710e927be2b889ee826f329c09b4f0181323c9a204c4091e0132ce0458cb286570aa41954e6786a6399a746c3531d1907860ff81e0a32313fc8c843038dde0c0a641c027190526d61f589b4a1931b6486451ed80aa4fb2011c54d0045475610382e0a38f506c3944d49802a015408344a7894e35228ccc15f2522408a8cac66f0d31462699d86d49fdb480c36a4fa9a7aa0bbc818426b84d60e02785c019023d06664e684f6831b3c2c91d4183833206340c18e089df301ac034862a9db73d3ca3c8ec29ca7394c7d48edb1cb936ce035806d06352f3e6d78bcf09c9205e05788170159369e7158eb503263be25e7c36d179e0d347f6416b851e005a0b4c1691b6605dc0b58da6a3030e341c287dc84bf51cc20b8fd104bd45867a38c92a0271ac48095151939a3b1a793c48f1e4e13bca06512b819a5352817d22f1111370e13781da9b1b36346e148cf8e02147c7398521008a40bc46748d9907e227c46c840103b944a695c831aa22b12f49a690c18ffe148255fc6e9157e1c5285fcfeb25de236284cd31f0afd39fe014802d1cfd40c61798f449e8f3d1c8948ee09e8f05ac0bb8daa9d5f4f0c6db4ea79d4e3abc75a82f11e8d3ea6860816f1dc13e762a5854f17e536de3f283af875e36dc0bc8e5c9f3752f46598db69e0312f41fe84030a3a1ac488a4edb82d63942763c3c50dc613e2741cec7020937567878dd502da3a0a724ce851e2205bc7c34d4d824e3b6a693cd271a8a059c6a649139b8e3d747a082511c491a8ea3c8f4e845f150c48986a2819f033c1174da39e0245826c6cd8d02e205e47244d8d9b1a05bc6d14ea79d5e0bbc1768ea69f331b6498f422f845e502a7b3ce7323911ece3d98b0a9e6f148473986c318c1042e3808047107e042a792c42527553c0625e810a8a4712f42914d118456344277acccb0a3d2f360fa8bcc9cf31cf4a3a4c11a062304473c4e738d621ad42904dcb9b9639cc7804e719ece39c40b78ef49e470bfc5d04edb85de1daa719c513217d0b1e71982c69cdf44ac5b04e338896113c7194e638e1e517a1f9cedb1cde3ea41f98f98933f12f4a63906891a7267c2f988d2979b07a47314a39979a28e276dc3f51db505a679281691dfd3b6e1f783f71f3939be1f883f91f35397e1fa84832132454272cc5530aa201ba30ec61b0c3928e651c8f229c9b0e5c9494dc980ae015418d416982d23722657cf371cbe0af4737426f836e09ba5e6cbcd02d605d47264bcd9db605bc72c4ae5979a32ba55bcac715ca03cc55b4503897a140ca365167a72217fa8b0c0470ba214828afc3f501f5042e88c810b24ee045a8a8c3f50a7d39e68188b3e85030fc405a8280845f08bc9654e7382da39e2218c4f7086213e26e2ce731dee05b46e25143827e454a5a4c58719752c665a4885f01e62c62895cb45164203cc58a511797aa3f960eb8b8a9f0b087c1a98fe524ea4dd45544cd58d9a3e125a6ccd517fd1ece3d98aca95372d340798b1c89cb13941a6834b153543e636b862322ed3ae6282850b1d713b7631183c31db943c610281dca1c71bec31d50e18d924bc27f2c3531fc90eb61d687a88cf324445ca427b8cf209ea86ec6c921b90e5e14c8396a1bb2ddc3688d149fb732740eb8ba099ab075c5dc4ad59fb6167c2cd8ad499273ca46e681691e052fde66a8bf7192533f63728cfca11f348c36a503d9bae3e1c0bc8e8487a719dc1e9861b28a9404e35d84f89ef7423c6124d198d921c4267ec3150e512c1e1ae8bf304b9211e2458d188f672ae40eb8b068bcf1ba4a49444984fe1a5a1e5d01307c107562e587310ca21b2430186eb19fa40f4440887f1076210c41194490bce1a1ca21871103d20f2c23c8449026a1de442380fb0f66084c10b80f303a93ade7bd85071d6d42c60e69400a1532f8c2cc8bfea1371b9490a918904ba15845f9472f8696194481d85df11161db43975087876218048a65031869a0d2c58f4fd786962c8212dd4731fa2096a190c2a506413f560aa896792ce50ea280c6bd247d0baea2182eb0a013ebe33a85249f2f20cc3434f5f8cee50127a6c6bd0e5118ee368834d0e861d5443c863b285d12fe25f91c69e633e0c2838ebc9e5f0efc4c34dad8ce60a349b346dd91161db41a5885a8b071b3c2c1467d8cfa1b72196c32d1b593b56364931924b1394e73d8f2902ce3c0a6f3c6d1135d1d2e1a586510e95260e68289829b5b394c6d6816d1da9337e6f38f868d2b19c43ba864519be3db2322c6450d2939b663a8cc30b323372709c6430c9211aa4fdc9fb26e1370e6e18e6d02da3bc26ecce131eb936fe74091171bb106567c98ecf032a3c4247ec8fd1b7d3a6e76b81971d353c2e0f581f51e8132cea5e80b11c2d267e2009347113114d611580888a57) (ReplayFast.packedGroup 6 0x160400585c702aa128c250849306a6484c4a1829b0f4a0e846aa90f11e5905560aa887702962c14107c5a114a9055623889d3029607b45828a4315222a544a58a8c8017171c0aa848b0016168c64641558b46002c646800b041e314c2c085c708e2111c24982290fee07b460d8d131a1e196468a86eb0b9613fc32981550826273c4e58bd306ce534458587c516f236bc14b86cd0c821f8c85d82170432201c41d84bb09721da421386a90ff60f3a114c5c7092a12442c08e9f0fed083e2d1800b0b8e083c2498c8c841f002c646800b0b02171c2388c53092212541148d151a26194c209873512c212f40f68aed17a6343c5bc86590c060bfc21486e321ca0ec421388051006202441c93a310ae512486a820f0d16073c585827f06f21aba214d2030a3e11746f790071e5908a674f89608017168c2e3800b0872126c24c849d091615c4114815f0daa348c19c4229887210b411443af8e0233f2114cc67022e07741148f4711260eba114c85b10fe1f2462e85a11db2322a0eed1f103ba449c13e41dd9a46248418681dc822f1cf447887010e5a43ac42a82110bda18743278117044a08a46884211a29243f20a5c73d2201002e2d1800b0422052c21486c90b422e7c6118be70caa2a7a214c5a1191508460a5800b0b02171c2d1849302be132423885ad02a210a425e93010c7e19444558f431b5e437466688791fbe42f477082110322252c8c6885e8c7f305412c8c4f17320d2c36486550c7d22ae32888ab0d921d04108887912963f7c42f890f179522ae3288c1918a22f44686834b08260aa44b687c5161110a60a8859d17f2335c5d98c4106961b2415483671635052e2c0814b124a05ee41f889f240642fa0a5c5a3001605442e385810922125474f8493029605ec6208c4f166a2e4432890e282f716745fc8bb316b222ac487414b892212544788e9f160e0d7409b814a801716042e3800b02f6168c21447d38942128c3e98948885324942c084710b5a255c4b991f50caa104c2d08b41011745f444088070852022c746497389fe16042648ccd1102201c2d08c231916321c4b98655082610a4046808b19021c1c1a98da31b6d255e25e84ff0b5a23544a48957094612843e9c7d312b70c341878df692af47d426485a11916321c4b9808d190105ee0bd8925021642fc44f49258b46319a0bdc31112ae1cb2005c5a30b8e124c2c08491092a002c74f84bd15da33344408807088e11c42d68925189e05ec1d893b4924b12f427f84c90ca20844209892512b610a41a6808b13260d4c649917329112bb624a849112921f4c186830f1cad1f4e1a889210742230c0818d408017171c2c085a302a2124c23885ad15da16746208cd319ae19543648741001622041d887d2999b43749788c4f19ee2dd2576c495092223c43968b6f0c021bfc4ab859d16b231045d98ccd19ee220441d90d524262bb24abc95706a209740818d2ca10b47bc52f485b8e8a216c6564ad3957a2b6c55780f315a51ab63568258a0a34bc4907447b88f61ab4572447b8ca211ea7e5c1d31cb53efe43f87c910922efa62ec5a118b934262d18d091c9b16a465d4d09919653745d3c5a9174d198632d86611a11352e1b394cc9a174bc497686cf168933e63a08e05195933663288655147932d61b49084960b168c5824c4d8d9253725d6c5a314e92dfe37486f5142d18263048a94969b168c53d4b058eee29da572c2591776300436ec6dd1a95264e1a98e4d20d92646572825892c333e43fb46a799de167466944b18962310a34ec34b0d4e1a7435085f492430d444a642c5977624845d3808d0589257e1ba93288423168c62891f5088e08442ce8c4092b72ddc5a08b59011a4c045b8495786a232d245fca4714123efc50f488382a25074601485d997e169c637481f94460d244fa480b8322413a3fbccd90b3a33d23d2d363234e3f9c121414b8206052a356cb4d19dd11fe36492f110f23edc43f8b7f180a2f0ca65408d8d924bc443f88231102210c328903712ae252ca0a9443007607a423f808c8d4b104c328873125e2256c8f288808963195412c86c90b5631ac2d48cbb097a4c04672927920a105ee0a882590d9244d44ad887f10f2220c25886a50d5a12dc8578fdf0f4a168c2d08cd3190e4c046858b9904b2243c60a881f02f6043c90187f721ca0d8c9bf417b90ba03c4405817a903f06440c587f690170d3482d8b748fef0be444381d316ea47c4582477794f21b24a6e8a0e8c131b242d185a112b6295435284b92602182454642eb8d924bc443f88230e62196430182eb12ad1aa63758e668c131b24978887f1046220441d90371296399ca218135000911ee32d86a729ba2dfa162cb9526022eda10ac90f177d084636492f110fe208c440884309fe19444b0895f18464c0462686590c0640dc4ab9415288622fc343408d826a457a005c6c912b612e425d86ad0d521a94978887f104642bc3e488810992002c5d68b59069a2ecca1682ff0c02202c162400b9326264442188070d9219441b1837915da2ecc32f83030fee084410a800b0ed2207c23d93b51f961a1c046860926c911ee23d847f0a761ddc30487109f6b4cec7da51f58b42308a871c4b721c52eb6007835123321f5238cc6d90e761bf43b386d3028305045d6871896bb2c540e98b5c93a7274c538859d14f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34943aa44a18e7a0d4412e9089273e080c94c90c71e59124624e847f0016153400b8491177d1276005854d08fe155c24e8f1b0d9e537224ec5a3174d11fe23f800b009a4c142a6847b88f61a9a24cd0a917e912562ce8c94892316745d9447b8b463932229c45313d6434c5174453996a28141b689d485073cac0c58ec2848335ec2eb404d801615842af8bf308f6002c2a685b723b2057c0268fef1e5a44f432392170dfa4a3412192cd04820e0c229404d88f6002c2b0855f0b6e2c1c2e8854d13a6057c2a691d90abe11f402682b70e460e7c1c08d271275013622384230b5a46147038f2d070224ec0518271049223c45e682830f86203c0268e891a8d11fe00585610abe16dc1508f6d0e460e841a9800b0b6e157c2b082a11eda1c8c1cf862d08f620841c0447b8016155c39f858088c724445d041d9898a07643ba4443a0e6521c87f911a885b326c5ff825901e62ee2214c1590d49104e84183fd274e4334a4044118dde221a207c70118522522204cfdb17d10ebe300860328d10cbe0798a14845f0a9c07a88fe801740cc005417b9d5e394a08bc2ff1415002e00585c701160cbc08b84930c5a3f048cb913b042205ec69b885c82f71b248c9817b0142169c5328a69141a2184511417b917e292208bc32f075e022c00585c70672045c89d833902f6449c8cb822f0ae2084420784090b42282431b8a1e881f276c4eb80f313a908464f38a51014210420bdd19708e2124433d848b092a449408f802100320f7c053817b081e11ba0bdc17b082610242ce8a6f14d628d44a58a6882f72a4c12c8a891456279c5368a7919b2197c2e58159042612dc7a44117a32e1cec37e8fef022e05ec24e849911e2084442a441393d227944ee89e305d62752208ca89142e28ac4f3886114f105ee155817b0b01102653a8a77141e471453d421187ba08440109168875f0cbc0af433782261f2a043d045010d0cbe57f800a858b2e6c63e81d315b50a5e75c8eb684d70dec221422f8b020aac796920302f604743588502842b12f4a36417ba406047408c840922c9045e4d38ca71371022e04585c700161cec89d9127022e128c7e0866f265e126ca05815f02f5045e89d9127022e15c424c8439042a2bfc0af84ae842b465c1bd815f02f61c14847948082f746247964117a276449c8cb8581055605ec98b8aff02be045a0bdc2ab224e0dec0af81170e0a420c83483fd21f9045e08e8f2c8117002c2e391250916104a005c08b0016171c08b822f02f6045c045800b0b9d05ee10a817b022e022c00585c708e2124c2c084bd03da33c46228ced19ce198432986030dce214442688391f6e50f429e880b0792067479a8ef91dc105ee2e3821502f6045c045800b0b0208be24585ce842b022c4b041178116002c67a410ba2e609f2054c29b23f5022e2e3810b0926002c08b80a90b8e042c24d800b0b02124c2518155045e022c10a826b0b562f72135c22f0936124c19785ab0d921ba46108b39172a0ce489a82ff054a0dd408787d110fd08562518155092616ac636408b893633cc62386c90caa022c602834b0e8621e47ef82148117124c638849b188e104432a8471065e022c5b2422f897a126c249815f04d61f4c8b59007045d077636a924522c102a60ee85c70216002c054426b858a057a054c49310ee09ac8ba849b0926128c4ad8297133e3cb436a922301510a5e633829702be13f434285ab15aa1b2433c8c2084d7124c633826b06a6427a197c35111921f4a162c73d208a08640438691262639e419b839a84d716ac9424229a24e09cc7f941dd8b8e042c25084a30936124c478887503ba1cb487f8f7d18b6047c8df8f2c83bb128425188dd11e221d439686930d1e316c95e8db5065e0e0413592608217002c2e382c50916042c08bcd9114f9042e2e3800b04520b142b8842d0872042c2458435022e077446583af10fe1f242148c9b04b22d7c4248bb8885312e42d58b9483bb33bc5b28cf319423efc68541178932127424588cb08e2077408b43afa5e2414435641dd9196077423d411799de31c4328865d25e2220442184d50d0d042e24c849d08e20ebc0858a7714fa1944685888110861b9c30088f10e59042e24e8499075e042c24586d5022e057a162c2c50b01109e8b58218858b0b14114800b02f610a2162c581058a171c11482ab08c60ce490184090aee1b52162c22902f612f42648427001616b423f84b1088e13fc16284b9989a2eec6ff8b6088ff08a40f684470b8e05ec25e8427001616b457686ad097a132427f8ae508fe075c162c2c5171d109e213858088c70a5c85a827c884f08a400585c708e2311c677842702f633ca213c6550d92252c89a8ce9110207b4403884318e24eb484394328453002c2e384270ae2122c24e849918be10e46338d0911e21cb43008e4d08e2194432d8687109e1db43a38d0b04523d1a214ca770eee29f2213c9d30b8e104e20993c30ace09f403f8f2102ba037c08d44139f6a0ce2114c15f0ace47c4231827c823708a408d429781964502114c1a30f75086670783a082ab227c874820d11b1002e0058155169a2a5a0aac00b0b8e05542458db1041d05560aa85810016171c4e982190452124c6d8422982f62c1210cca2f02b20864249820e8433290c25e84c9152218240bdc42b02f5085e1a8839c82ab) (ReplayFast.packedGroup 6 0xe141c6809d0eba1d3c8d8475da24a1d7204ec09d178e1d667ec87a4813b0e1404e91250e9e468a04ec3850e9e16445d8405f81520e141be837b071a027402f8b80893b1ca439686c70eb1017e24e8b8300be1f2c5c2405f97061d3c5c38aad0cbe09fc364903f0c06017a3aec0170f851276337849d170e1d747e2449d9f822df424e94270b4e2dea3e5c7c30eb7153400b409d8eb60274054838906f60e3414c82950f9621f43e1468b909e1a2a3e5c29505321bf43e58e59228d1f2e37e87cb002e451a3e5cc090b222fd23adc62d013b0a6c04e8389070a0df41bd838d04fe465c7fc875b10bd1f0e00585c28eb719040e98ac9158e1b243018659207d190678c8185031e3ba425c8e1e819f07f4320409d85360dec3e1870310be3fe41c2837d071a0d8c067874f04fe305c5658c131f96180c04e8866819f1f0c3ad87050d620e141bd838d0e76480c2b38fc5019d1f0e1c2837d06f609fc1b190711fd2465c42f874f182e2b2c6098be5014250423d2c7a30bfd033e516943f019e46023d1c0930b0504262978ecc81530df41bd838d008200fc0218ceb0152217c4688fcb122d02a61c4838506fa0e341b187a5021202a41df893506962282054cceb021202a43a78934815324c4494803f008201641a488f5015224b4816860324e10426675827f02121e8c1a4834b0d0a0a6c021803f00820164816851b1f9624123d1c7c30f4623bc47580f325fa236a3e1c9b7137603cc97e897c8f47084c15486f903a619943d187b70f6a42bc7e482f92072010c01f87c282130aa46758043007e0efc08489bb11de1be40e9866504261e8c3db87b5215e3f2417c90390f87209c0c98e0a82130d2c342834b06921bf438582a9007e084c3e186f904aa074c33287a30f6e1ed485788391f920be42f49039024e18040fc830b0e4e32f43eb86e50f160424a23817f1be51f0e67588b68f4b01041c68385007e37c2025c3e9084a012c1e747a387360e841b190c48ed301048774755a2fe212a2c1c42f17d61d5491f86bd0d6e2e8c1a993371fba3a44655858315c60dc43b4852521223dbc33d8ca318ae455c70e4769885e2fac3d18ca51d221da465547a3885e2fac10f8e9119560d4c31847559d2232ac217837b17d5160e2c18e911955160e2178beb06fe160c7fa91cd195229649978ca50eaa2e8a2c1c42f23e22faa217c583168e1f143d18cab085e32945d1831d130e0efc65483690dea1cbc52c47a38f4644ec57147a38f4a0c8c2ff8ba3085e329430194cf02b2325a191c6fd17460d9c1548583168e1b947fa831115c61c9c10986010f460c8c3f1883b21aa1e968cb8ca28f470efc87d8ca88eef005c904442f9d2232ac5d187770f4610bc54f8a588f4725dc36487f10bfd1dde6548583246e2d1a2c1c58319521ddc18e8f2e8b071e8c3bb8cab06de0a9c15c8583069239a23d1c8650eef1ddc89290928eef2e8c6488367232e328c3bb8ca517460a9c0898ba30cde1cec8528601107a1dd45714777885e1ddc1df8ff519522b8c9dc91ad0eef1ddc1b38ba28eef2e8c2ff913b15c60a9c17f91971946180c8fe47698ed217fc0498c910b3a325a3b4c5ff01262e8c2ff809306f625dc382899d239a32a4a458755a2ce17fc364875522da25623aac5ff0126459c17f90912886328a37bc6af0dee3102357c6af0cfa30fc1df91cd187a2f5c8158f7a8cfb19f45eb8755069628d23aac67d17ae2e3415483670ed230f43648755146a46340a88c348eab1d543288bc118751da637b8c411fde307c2d08c348eab1d5461d86510cfa2f5c59686f7188252a489d8ad08eab2cb43aa8c3d0ed21bdc620867d17ae0d2439d8703171a30e417f860b15a21dd61be84428ed31bdc8388c408eab1bdc3168c408cfb1bdc620867d265e30ea33ec7550dee3104328837b26be424460f8c390cba1da461e8b8d0cfa0bec17f8b2d06a247e449080df233119f630186eb282e20ac83e8ad1039e09fc33e47698dee4c1462047558dee310436486d1187a1e8c59647358d921ba4a4846f78b4630d2370c00b0b811abe61b858b18691aa61b58377145d1a9e8cb868e8d4b4f647e2469384261bdc0e986e08d231804852468f9512284c0798a5a8d0b277c342859d13b91a164ef930313d61c147f485a113b119e614d90cf0cc34ef4a054641a53a2a9a31fcdc71eb918de2d18a788c1329dc2d18a908baf357453886ed1529173e09f81391ecd0876110821c8aef15dc6ee819b1c8d15de0c781851bb513f6364931a89b7517497b44b18ce211aa250d097279e44fa08dc47f001612c42508aff1b521cf48ec833904fa042c9ad92d906f2046c4e944a18962002c2b884e715fe476425089d304fa4d8c6db8331023513560ff93f689730e6c98483a0896312c4005449d893a12e4997873d0e7e160467d847c89771a6c9bb82188973002c24e932f0b6e11fc2ac857109b615541508f6d097208648f483511292214c38444b9933e3a3224ec00b0b6e12742ac855502be0a8483991d9230a46541c044b182be12868ec8338893b11fc00585b720e636a48ec810a892b02b4248c0a7003a020c599410b82160ce223fc00b0a9a476423f804d0ac2157c2ab849d0922005c25084951941128632880170a5212842e889d3236e1b3c2588b5901ea52c48be44b18df6044c2ce8b6501ea)) (q (ReplayFast.packedGroup 6 0x19bc3af805f0a1905361ac849b2646153438b907104b611f2084c9990b4225a204ac5110a1e130c26286bf0aa21c042a9841b004615342a384ff088e119432684171f8a4afc2bc8fad1ec63e947cf8ecf1c6e11a406183cf005a1fec40090ab012a07940288123024e3a147b9831327f102562a985510a8e00fc2408e591bae031c4a28094819310c4917409f8232445204ec6e50a92040c28140619c3e0bc46fc405f81520e2404e86fd006a43b48b88bf2806b02741df805f006a0aa4054838906fa0dec1c6827f06c6027c0648061042648d43f187b923d604240e88fef009a3f9ca5b814c83a30c8c4c286f9232e3fbc639410982123fbc63c41099fde07442a6810883a33fbc00594b702131674632406181920df404e83bf00c23fbc0e8406180be03240ac836306fa0e240548035013a027c154810906461674574912505320a5456c8e5900c2482463d410981920274054837d06f60e3402694b70b86005c2b0855f0542167457540c986c60e341bd837d071202a402f8035013a027c1df82a901922bcc5708aef0d9e0134a5b8ae70df612cc08480170ac2157c1508af082133fbc56b83bf15e609fc904872d0b922a84300829b08e20d2457886ab10da197434540c986c60e341be83890152017c01a809d013e0efc064810908fe0a6c14c829519ba19449dc8b5b0c664822084cce11fde002c2a6885c8193017c1098363006a02741df82a904fe04247f780c918dd04261b1838d06fa0e24054805f006a027404f82530212005c12b85610abe2fca12bc62d19b904261b180a900be00d404e837d0712027c7f7809d241200d402f838d04fe0d8c084425384fe449431292090213170c6348b5b06920b2204fc58b013e0efc0848591197d04261df91250b2a31ba04fc62d0b16027c37e827f0212060432f8017093906062c88cba82131bf413f9125021231ac14c8295059239641a4920916bd042613f865f0c4a127204fc3bf0dfa09fc5798af105320a542c88ae7224a396456b865d09390276819809d06c60e341bd837d070a0e2402f8035013e060413f9125021207462d08adc830309fc89281090552084c91a87e30f7247ac0c081d3232e31fa0c0c2a904fe042491a87e1215e084c3f187b923d6060464486ef02b20be4129818702be3b4a0c0cc890dde073c0678b3f05e9055e2a187c282130aa45798c6f042603268f581570f69027e04e805f006a0aa41be9033013e2bcc65f941d10821f8485789a1232e339a04fc09f2066032404e81090b3a162c663410981520e34a13875d03a1027e084903301920274054838d03021d74005809f19da07462ce8cd0830340cc04e818119c216746634181a06602742c8858b197d055e7e4941d2071042681980c9013a02a41be837b071a2fdc08481570b221e920abd197001616dc6d48494821340cc064809d01520dec1c68109284e1d744c84109a06602743d285630a563ec2064c0c923b20dec1c6815f231503261be8fe7071a09f42b3920301521f0c1c28e532141027e2ac85550541027602f809d013e0d2c14d8a7706c60e341bd837d070a0e24054805f006a027404f834906960a6c06491250eba005c0848b4f0b222d6a084c13714f2057c539810914c903261a4834b13be084c13f8fe714ee03240678a790ca2292400180f30cbe084c05091eb1c52385c70f87b50ee60c041788fc910b237e442094410d1a480c0ab860708f2198c6f240c996c22ce436491eb23821ed204fc38506fa0dec1c6809f224a3f9c7948e2d0302074204fc38506fa0e34794809f26123c0c0bf8ebd01923c2c053409f9e520b8c04f414d8f8647647dc409d8536027204fcf030ace37c204ec58b00be056401a80a9070a0df41bd838d06c6027404f814d03a3057c781414d86961a1204fc05f02b200d415480a906fa0e3413f8363042640e43f187e1211a1ee442190af104622148f5852d0ca2197c12b9453206a1a24346809f039e07440e9860107ee17e40a683030bfe1d7416243038d920c0c89a94028a5b0d8c02f821304fe00d4154815920721f8c3dc91eb211a221412c86c9105e44d42968c75224a1674661452d86c6017c109827f006a0aa40ac90390fc61ee48f58a4f006a0e241c2838d232e3fe4320884703a6312a04ec159055209fc3d2809d042640e43f187b9108647ac2968259195a03cc4178a5c8a5b19443ae865f206a1a240e781d30c0217e462c80f318f9027604e875d0b422b4a04ecab704b100d602f8389070a0df404e852d0a820a6c13f8b990b162acc5dd865f01562c5406780350c02180c2fc8bb68a830a6c296809d00be0df41b18541176a17fc55a86c9042620bc5084541973202a42a08f9d002d15061c680a90f8514b604e805f01520e241be838d06c614b414d8b990f9609fc5da8ab50a820d2458b920905320a54319ce59002d1506109899b0e1a2e5c5d191250db2005c319452d8dfa027402f8389070a0df41c683630a8214b48388b988a5b16b437e80171fde14b22a0c5ad0dfa027402f80a907120e141be838d06c6449414d8b990c4a14b613f92090e521cb436386010a821a9455a8b970a5a2c5a352d103069240fc32f8a98813b02741c28fc10d4a2ef42ce8bb0892b12548a5409d81520e345cc809d077e2ef43e8875d0b422e723e8c3bf0b162f1a04ecb990152) (ReplayFast.packedGroup 6 0x3fd434288a103a6035c02a805300860d9402d8f4f113a017c90481b102d6097206bc0d7114e1d6c37e805500a6015c02c8ff50db62284342805b0e35035e7f788a90dfa00fc42280a100010346075949d02b5028e37492f50a79025679581851e09003612a9247081a413410087070cee513404a8733027a01bc0068467014624ba006c0950e6604f4923849d27a61c1c33b944d081a4134100806f092e123c00692e31c461b8c20e841f0d8a4b6c2588025056604ea04ad247081a413410087070cee513425e826d27a601bc011809501ae003406893c5048509b628884bd0d6a051c136921905c50e9e3778ed484db12f435a826d264e0b8e89b85791ffd09b635f86b5209a19dc6e8841708de193c13682e2812b1ad404a846684ab491c206904d04021c1c33b944d03da44fc2a78e5700de119c1d380a3125e4a7435a85e082cf0aa412a816723f90ea61d4905a8977199423c44b18dca3484362449d87b2439a23cc6f903a617aa224cb610b462ddc2d0859d167a44945aa43e786fa086c144937d047d0ece3f187e11076208c8b143239e3e061477b409f80ce01ac036809e860b07d40fc868885af368412042cf818e4f5a0c9cef31d62064c71342bb877e3f64a45424d9e5a480c2bb4237849a240a0f3d28f0a4106f68cb91250a0506ae8c7851723b105de2a3801682cf1804224412b81ea3992092c351055a51c205fc14b196d01f609c920302320ac480c40098d6237d2000c0011c5201046fc8053002a004c004809b017e01f471681771c2e04940ba8de51c7a4574095816682ef000471480431c3e01046fc83950716029471782751b8e233203ec0bf000238a41c8807d1c2d02fe0008e29017e38b41c881ab1c2d02fe02a80011c52011471a80431c3e01046fc8015068a02fc082889d1bca0aec3a788bd0692229c6e488a121ce0bcc45b8e2f0bca47f41bc8684817f00240008e290086387c0208df9002a0ae445082f31c5e0e241c580a51c2e02fc09281671bca24743c88f2d0fda4a6ca1c41678572000471480451c6a010c70f8d4905b206f40f38e18825710e4095407d800238a40208df9002a01f46f2805500b2015c029818902ce38bc7048331201900260048e171b0e000471480431c3e01046fc8055002a05dc0828de502e622740d58e2d0e9e22f41a488a716da22841c482f31c5d06ae0008e29008237e41c181891c5d05de00480011c5201040bb8383265505de0008e29008237e40048e171b0e010c70f8e2d02ee22841798e2f0712073412340099b0e00047148015001237948ae82d905ae0e541234009800238a40218391072a0e2c71680a504ea05e46e38896800306ac0008de5008237e424e804300c23b240938e1f03d60c12000c237093a010c02080611c3e07ac6fc8127008a38d402980130006352404d84c9037a108c167879d0ff2045400080090ef20ecc23c8e311c2e4e1409542cf8356010c02080611c3e07ac6fc8127268508de0d580430082018470f81eb1bf2011471a80130006361c0138d49037a08dc5e480bb014a0e4c1c68e2d114205c41918e08846f009c0d580430082018470f81eb1bf2049c0018cb3268906f61f383eb1c6213ac71d41ab80aa005415c82cf1c3206ac11e8e2d057e06f20d5c2cf1c321274021804100c2387c0f58df9024e011471a80031b0e009c2588de51d920afc3cd8e2d046e029405d89bd035612ce1f38e3f0baa38c2167c2b9059d12c615c91ec893b011471a80410a1637e2167c055002a0b3a240c1eb05e21daa23cc13f019a06c42b88e3c88c336c41078a7c8867191470a4359a5b24582052c3591e3a10cc756846106b23c742198ead1aae06840d18e251eba4b640528dc11cd611e40bc848088f30d6478e84331d5a068471280a51cd603640d18f5d07163d6499882711e820bc40c6838708f24b1a24ac1b7237112061c38f5a88f30afc7ad443382720394777843303364c547124469969e16a45b244339ec610cc7b085b908d110ce2198ead008214a40058139216a11e42198ead008214a400585bb0902480c7778dc11ade39ac760838707163d6c7ac88fb0f1e1e1c7f144819dde355c96c819b1c4911e62198ead1aae11e496c8e252186066c777447988663ab40208529001611e437980e581ca46f223cc43324063ab2219c43308d30d6478e4433886611860cb8eee875700741d58e76886710cc7b18461266201fc48d8e6b1aae4b646e0810f0b72057c28f907513a605e40d18f5b06623d72230d3311aae4e7433f8461245d10ce0d08e248837037c84040a58342065c7128eef26624e74052891a86b30d640c58eac86b3063c0c28e251dde03948b4807f034e08640ad432382ba057c07591ae862708344e14303826a443217cc65f0c063e5ca5f42e38cee4134327882d1a0d0b260d781ad00dd0a76251829c858b167433e41d18a9a1da20a6c3590936053438b85c703a2251a12bc4170ce24a7c86c41d183a205343808256829b0b1424d85c7029a0b143b48946829b126c16481d1029a10cc46e92d9096211f2164c49b0b7e0b160a683590c52189c2b084810e3a23748c785570a9a126c1629381284a3cb425d815e858b07442a682579a0a11f2129c0411e5905360a6825304ae251a12dcadf06e22e7a12bc14d03a234143b4847c84a7126c2e341d18dfa))) (q (q (ReplayFast.packedGroup 6 0x167a125c0a50dd2208428686850cae19b482b85e7049617a4509459f946e167c51845eb938a003433890d90eaa28ea2eec32f16990b6e2d1854d065e1734374806f0d96028c39e85430a5229dc2ee87150e220bec3018a750e0e0b6c49089f719aa283a2eeca7b14ee21ac3b68e048b9b153431b45cb801a1182197d12d0147028c8cb85430a9a2054006889100de167c5d48a788147028c7e085430a9a0cbc2d18814865f0cbc5d4806e8b2b084c386432f814615347e086371529028e2a680a315121654a14821100de153454986cf04b20cbc54a4211a24a44bc10845958a9a028c54490330a9a096451f865314561cdc2e5806f15261b3c50b832f152a1c143b091251fe21a141b1922514a10cbe8e194b4814701bc051832f1451028e03780a3022e15e6079849ba066286208bd465249228b2051c529014640dc42f40a38a8615347e1868e80df150c2a6852914be01bc5318fc114ba40cc5309197206e296a037c54d0a86297c8198a610d9215e4374854f0a9614a403780a314ba409c52286670fbe223444588230eda1c44300869b093644d451940a38d92196c0518abf0c02146c08b89f28af3150c1ba8a0a801b0f6400645778c8e032c444456786f2158e144886f25b238422b0c05f0d31034625e86d921d205043e0400180020342258c0010961055e000815685930004164455980021d722a9c0010dc1154600087c2843b000410e440f8002103a026c0010099046e000811a81170004045400b8002002a23fc00108fd150600088ec8a5b00048a8419980020662295c0010c39143e0008e588a17000479b4509800227ea261c001213512b60008b4a892f00044bc431580020c52240c0011d2911de00093cc85cf0004173446f8002481220ec00120210f5e000914e86cb000472b42e38002251a150c0010bb90a4600093b2851b0004485427980024e02136c001123d0586000816084d7000480e425f8002479a12bc00113dd09560008f6c846f00044394223800217320e8c00104f1064e00083d682f70004725416b800237da0b3c0011a41056e000934a827b0004943413b800234b2084c00120f503ae0008c6081af000462440a980020a42037c00117e50166000887c80af00045ec405580022cba029c0010541011600089e0808700044e6402580020092020c00100dd00fe00088f0806b095c12f40158cf6412a009c17b19bd000601a8045007e4f140208053002a004c0b384a1013600040ae8f2d26be0e341c382428003011402080010a3e010c4ca85a31311010e2d4859d134900d602280410002147c01a859d0b4e259201ac9630b422622000c0430002035c02a8053008a0054009803f0082015c02c815d1e5a06c42de85b9094202a4135893902b6053c0e88543262e262c9538d49006a0e2c1c3905d1ce2406412a40a9808a004c021805300aa010401f801502ba3cb40d884a1294a25d42d089a480870154029813b036216f42dc8043007e011423394a50151010e00980d7002a057401f80450276015402981b10b7a119c2dc813d01360004021805700b21cec67592a704d604240ad87050a8624f498b898b1a9200d43a6838b070e03ac6df89fd0ff9056e000801702b504f601f8041027a436c796415b931a169c4b5413d81ae014c0008055008a00fc02081b10b7a16e49e58557077e119ca55813d242e1d6c9828363131a27044c0892d299a24e209ec03f008a119c054c2c712e900060b3803f000204ec02080a90b76353a054c167015204f43d08045007e3c5c0ad413d827a04ec1c6816702d616f434d860120e614a4022803f1e2e0d8c05482230c0a25d44b788d70dd2346493e85e682d704f409d805301ae0e1c0b38223008a004c01f80410a3e064c24d85bb013651ec1a5816b1d1a25020c9c04502ce00fc78b80a9008a010428f803f02b71814a558974827b056c09e8167008a00fc78b94aa82b704f40b380a9008a00fc4ca8f170b4e25d209ec1670276011401f804100b204f428f9383214503ae472901881534cbc054803f002a004c020815b1e5902a606b823720c241c4316866f0e76088c0298015002603ac99780a9070e056c34c850d0b7a16ec04d86790d2e1754004905b1a92064c1a58dca846f015402981b1007e0104796801500264cbc0ad4223a066088c10f83530c62274474689830b5625c2111c22301ae0054009903312a623bc14d815b029e08dc1c08ceb0cde26ec85289350c02533a11bc043007e010411b419380ae015418d80d7002a004c0ad8105007e01044688917129e23e41b882ff0daa36341c3819284ab43d448442538dd239a2111c21b051a19cc87b416b808a01042844127824e120206bc0d7206622f206bc0d71182168c457416780aa014c01f8041036209f209ec5430ed104ee86d803f04a5035e06b88b919d622dc02a805300860054009803f00822284075868503a604ec1b1805f06f6056c09e81b11cb504f64538ceb116e074c45c866f0e76014c02180411f821434456940b0d26044c6cc8ea51d161e0c0b3413ba6be47fa075c66f19d600fc02b829306fa088a06bc04301ae254444b40d781ae22ec67588b70c06015c34180590c56010c45081d31ead035e3418ceb116e014c021805901ae22cc7fa88a10d0a074c07588a70a4a19ec45484ad08ee3d4a075cceb116e) (ReplayFast.packedGroup 6 0x3e8c814802107c5016e5238591149500c623a803114aa016c57f8a1e80b711d40188a5522761a145049197149a118c211847300b627c48e2808514a100c6231847500622944364913508ea11a2018c47508c61024018846990f23edc4af8a08806300c44f8440988ea10245238423243a11ca231c475086740cc529440988ea0eb62cd8a4884470aec542418382fa060c11182458b3a29ca111c6ed0cde4294300852f1da9060e0be85ff0b0a29e20bec033048a299a019c17d14d640cc537814d14e2288c0c1862d006629b20c1c14d14e205f4535866f206629bc39d8345103e0a740c184d1044619e40e482c88067283489d868500661344357417d875a1a140be8a6d029a29c45118a65232e056450694d114d10eb60a68a7114460df45068a6502be475a122c58b14c905f68198a6f0ca205345388017144605f4342920913ea0044506417d9fea29c20a6c3ad02fa29ac1228ddf029a52e45338593148d091653786f70caa05f45358a23048a187c6ef4245848a354c3424245848a146c4fa417d881227d451184330d0a118c537817d112a0efc6ae4463881210cc3428a230ca2207c2ef4433881227d42198a6d14460efc5378f39141910ce9c5841f86f21cf41a985628813102453683572715102650690b10a361f145348601223a1a121d6d38b077e29b21b9c5bb00150db693b890d0b8d0da6006930086bf130415a86c486ab168c234432f8b46165c66e4327a67647644d386e309ed0bd617a8ac10b3a2b0a17ac2f5159a2b0c3828fe90b422af217ac5a315850b6e27286848527448c1df94291f4e50a489183bf17c109569328b688497088420f864e830742942058d1e8197032c6da412583062b3c0928c3304961abc8928c1d01424c5c1bd8bd51716465c61588610099092e12a81251866060c567824b1fde4d7c8cb8c2f06c60dec6158b8b17aa180c08982a9107909562d38c1c83bb16740264183864e04960928acf03ba30bc0c191f1222d060e5c581dd185e1ba4125865b1466060c5ea8b2b06ea14f4445912d0eda256461841dd84960efc618825516564bb443c8fb703b9095609287c5159d07764af8b8a824b092c0ee8c31024a2cac36882db17160d544d7412584aa0cbc617824b03ba30c432882930c0209240928bd505ea177a092c6e50dfe0c44395873d055a04944a4929d1ebe17f471983ac865f0a4c300851b049607746188b2b05b60d5439a41dd8496196c1df8c2f0dd248dc89681dd17a90a4e5c5829317aa0db4124824b0dea075c61783bf18621cbc519429386ae092c5958b8b126e415c617888b077e1db46188959146509561498c3104aa2cac1978355869a28ca197c2931862095459586d11856092c32886f10cb61dbc16dc37317150956228825518550a4e615824b077e30bc3018255a23a2e2a125c24b1866095414994371859092e1258c2b05b62b3c3328c2d05263f045c58c2506e2044c197837b17aa0aa42d38479107a30741e48601092610ca197d35f26590b6e16d8327a27630ca16dcb8b05b630bc61681d717aa0de47c242db85b630cc7f7932c85b70a4c61687a10b523092149c2db0b0509562d58c1c849730b41258c2f05262f5412a8fe518650bd61a58a3284ab3f0412a42db8b160132149c2550e0e0a4c91e8c328527168c0264255984a01342cd8c330e0641c2125c66d0c2e42920eeca330307092c59540858eb64822026c18304aa02141ae804c83070b6c52b825503060d7c5a2418384aa02145f4815f029e060c7918ef683070e0c1c88f05030620c40ee4255810a0a4c64f8be9289e09547c34293a2f209563a7857d010a1d3c12a8ca1081209546508c9f010a2fa423f82e31742295c36e8c9a84ab327c0428255193a11fc37e85b90db601360268ba084ab095464d8fc1023616ec22a42558d9202145f492f110f23f7c52b913b064e2b82125c347054e17d2042ca5706ae02148968c9e810b2d141a6824b19420d4c9f08255193a0dec5a2808515c22e8417f83711eca48ac5418e2b01424d7c62a425586f60d4c0428ae10a4a19ec33a925718aa455c64c81e3174202840e98e1a84972d1412583bf193e1b4464f808515c209542318c268497021457083770cd22d1464e86e90fbe222c3b6912d193e33dc1254085810a44ec65040859742021464d829320da456c822800100f24e82149c375068a0d541a88c9f1bce2d12042c353010a0ad48ad40858ce60de48368293010a057216dc3bf1939092e12a8c26809b327c5a286d117d20d2416d8ca10dea10241b4824b2922326c3d082e3191e01342d2942718a90b6e64f8b4506ce0b6c57092410fc6423441d88852732326c33790a50c0243543088c9885b70aa47fa8c9d0dde0bfc48a87cf05ea073c4a84255974209542c1912d193e0b6c5a28a570afa0d34197859719410cbe1a9837b07ce3dd41b88ae085b746d41258ca084ab1f9c12a8ca120b20dec9af8c8f0b4e315212acc9f043e1cf45d08357168a1b4452b834d06ea26bc64d900f1f75092e2cb85828147153429480a3065e092c12a9059152a2a4454b90370b962a3212ac24b0a9e152c7e0805304aa409c52a425584963f042d08a7c84971d5c16d824b09261182125c5cd0bba0b6c2a7854b00a61ba403786cb0a520954300871110e221ac434883b0eda3edc8bd824b0bd6)) (q (ReplayFast.packedGroup 6 0x1e34a2380db10c634bc0148139033a066c7bb8e2d0716031c7b48fc729460bfc0848f691f0607ec10182071e9602947c494a3007602ec1fc8308848b091409c912080a30144039c5b91f0d014609c912123b214547bf8f8108960fa4072803d0a22145c27f81391ace42dc90180e71cf600a415d838d014a030c16e8f79079e20041c58f6900e604b402842dd880a13744dc856c85773c0c0ce8f7683f3031c9a740739ed207ac0fa81f903e20a8c7a58f5b1f123cec0398f788557039478142a39ed207c41518f3a81533e1c00580a8816703040598f871f0226ac7164045808a10fa151cf6903f209962ea8f88805739ec01581bf1ed23f1c16f81f12692226c8dd4263888e11349ce8e2c84470ac417040dd87d60fc47bf83a51ef101ce06e8073072a3da206ec20301ba037c987826304c2067a039c26d1f0604d41f881b704ca0ec46b38d2f047208b46e682231f0201cc211871f048b16ec7c34073876e1fd43c2807321fe38b2111cdcd1cf6174c6b3842504463c0c2f892a08447301c94a42158aba43220fec40b091e01020f3c70520d106ee37f87070ad105de1d2935d237217cc0dd84570c9d05ce105810880af07f402b41579c8206846f041559d6a068471540af824600a401c83eb24dd02768e7906302724e248de4011a62e0dec008408d84f2426427b4011a24a1c14046824920e2017c0af815500221e9425e85ff0eb21cec0ab8b6b0dca492c9cd82b1013e465c04e83dd023200740578f2d239e056ca59887a82af465c0bb90d10b4233745da863d17f5055600887a50bfe0234382873b068a46fc838912506f60e1c1c1919702ee0554925809d0562046419c4155811a09240aa80f1102e09320aac06f1992465c1a2808d049205540ab901b0da9055e050806f049a37ec0b98157047a36020bbcc7518e62e5c31e8bde82af02846fe85a12781055612491e1065a028480d8e0281a312f4278920301c6079a008c62d077e004467091250b4231e2008c7050e761e7c00886d9097a05dc874889f01a20504763857e80231e7c328808d00de160c4bf8011224a4c14a3b40118ca20234124806f0022160c2be897f17f60dec84887c7176a055466d4011a24a194404687050e761b6425e817721d2227c904831902822ed45ad883521ca00442918bfb1f5e0ba20aac1e306c10236897808d0e0a41c457c408d811a1c147f88aef05ea16841bd936d15b10236382808d02aa1d647f88afc82ab0efc7fa8afc811b01bc8cb87051fe20d2c0a78af7011a17fc90b912506c62ad486b91dd085e4234442874a811b19643828ff10f461b2430184bd0766243c55a406f811a289c10a86850426088c0378a8102ae2844195908d110a055487085fe82ab055c0468a27042a1a1410990010152284419587e31076055438286e506221c9c300919721aa29fa10ac06f1502088c3288215211640040aa81570e0a1cec0548fdf0546492c7fa87a4842b40041a283e682af02346644155848a299a054c08d144e02a40aa8684815327e4111806f1502023415d8b6b01524b14440883b1fea25442ff81cf2892460c53f40a9844627e4368808d05762dac51380a9150d05564fc822300de02ac54040a98af62842046c22300de2a040468a87015246944fc86d129ba2842054ca11011a2a1c37a806f1502196c11183630fbe222c3b6835725da27e2046d30506ae088c2ff86c900de2a0450889f905fe107c342941714fe02349868a86811b01bc54085ff04461b24698406f811a01bc342408d9ad62a1c042c73b0ee901be6b58a8700de465c53f406f80de289c6b58a871422021453391251496134c539408585520d9c33781130d2220f2037cd6b265e2a1a02dc75720fd00ce054821b048608fc04c81c9008100c605185508013118402e800902ee016c01986d90dfa1cec5ab8725006212f40a081bc80671b4c3b383d700160e2c90b4009a32e00cc004805b00ba01bc2ff858714f101be27f84c900de088c458808d14fd01be25e87050e76194c0aa8529010a180c375806f28660f24428852710461c4436392831359055610a83c900de02162c38a7480df1bac04240338012016c018c5a726d5002602e805b0062108c341806f002e44ec34280a10aa249ac0d78e390b7615bc2d3800911c200ca037d13b0d0a465c264870500de055c0d6926b0142104c71c40858ca6180c73388332865017681984230b0200c42118683010a0554819805d15261bf4530873b00b600c43ad865d0ca6108c3418fad05564d44a4a83b1275a1b5c404872510ae4bfa02ec15500b61974018865300ba0be48bd8881100e210c49186870762180416e85a114f10b7639d86fd0eb61cb416e949485f3055452f805b00623eb47fa8685224e447a0aac03100b640cc89d91970d0a194c0aa8a8b05f228620aac94b0b4229d2042c4a51f5901762118683094a00c47d6405b8866118402d8a510062194c89d91970d0a293417c8a0880b7016c52a805d010a48744f886d129ba2822042c05b14aa0eb4523405d9ac2016e211868300b61294525805d0e7e15fa02dc05b0d061d6c8cb808502aa1b6425e87190a05055639f8cce810b108c2df85c301aa233c0aa856f1a465254522405b8dfa00c42118683148e005c02d9197010a16fc2e180d51fa612a2042c47f0b763eac28385051d96) (q (ReplayFast.packedGroup 6 0x39f47c88f8b1f1a3e3c09a84cd0009021e1c9801302aa16e4069820b035a270c14485bb07260e3414d81f90e9e021c0f9c51f020e48a42d481f283f305541448ff701a6082c0d689c30b760e4c1c681d5010f1cf499b8a831fba48fc10f8467056a1a0420e80870c9d07561448395071a0b5c76d4127824e3b0a0aac2891fee034c10581ad138605cc2dc85bb020e027c88c85ad07260e541c6935f262e472c2ba90610ec21d8c7f3926d0d62195c01b85e10472364c96681d513fa01760fc805d09ca0dc40aa405d80ba27fc092820981e628720fcc9fd03f2017450341f98c0a30420f9c17d271a2c4a0eacea7052e2e645fb8bab175e2e4c0ea8b7c83df3dac7c8870f1f29065637183c30bb1027e1c68107013e20a40d6810501a60a2400c80a7008e067a04fc29505920f0c8a6809f052a0b242aa83930ae6041c14481ad01a60e340b989c302be404c8418761032a274a0f4c6b724c5027e14a828907260e340698a83059215540d691af0d6e1af436182b520ce13e48e585bb07f6027c233847c83770cf415a91bc832b004c5e7816c8317057c7244179995e39d20b6cf0502de39f20abc013179e04be6e781791cf902c634286a900563dac6e78e7d1c5e000c4ff89fd18ee009c15f812d016214f432f8a01268a223c32888430609014634286a900563dac7a78f051b9e39f40f582bf00a1041e09781ad07260e540b6810682ab05540ab81791b0a06846cd4107832a0e343ea8395072604bc14481ad01a6062c03e82d7138e029c00c8107203208240dd86c30d7a43044c541bb85ae01f44e989c7014e00640838d1c8317062ca304195871a0e541c9807d03130a240c4418b820e08e4111416da53225340af412f872a0e4c097816d02020a241c6920323321f540bf82d703134d7c7f3819e82ff3b0c0cb8f0482ef05440a78c0082db1b9480c86c31dda16e427c412f835a034c0b9851a82534f541b886a2824f0bc47a740058746001208ac393002503ee512859d0b4628bc2d0817d0e0a442a07cc119023a131407389ac81ef038c24b92e081bb0e941d5407380e635f496c40739e2201cc21b40db88be3fcc2bb8458815f050c26b4073815e01cc16840d982a2053c5ff4073870e480c0cb807281971ae435f8520815f0b4490181948153008c908407380e63672048c40d113101ce0b88eba80a3036c0b692c68027004c01580511e5100ae1558d6725b2004c6e680bb1eb600ac75e838d0315004e15580731f06004c2d78f810b623ca40158ebd032e06ec781401380e600ac7988013012200ac05482651be102a601580a91d79004e048801300e63e0c0158ebd025239ec06c8123005200e47b481271e9602bc07d93931a9a38347bb8f87001651ec0cb80c704e245cc78140af9ed201cc7c1802b1d7a04a473d812305463de4697853b1032206c3ca878b1d920bf4968401380e63e0c0158ebd025239ec06c8123009e0fd41f883f907d63e047bc8f891efe004c2a08f69015e04543ce87970fb61e2c2ea8fc71dbe14dc18340af80563af46b382f102ee3d2a054c38b031502460398f8300563af40948e7b01b2048c0148d651ac607a406584cf099602447bf83eb01521e343cc881d0ef603dc274853f054a26c4493830103e642e2054c0731f0602447bf81291cf607a40658f8700563af440680a91e5205fc7818df103123ddc98480a503f202bc0058e0c81533e1c0548f810b7601ba054c0dd01523c0a06ec02b032e3af2054c47100e63e0c0488f7f07d607a401582630906121c004851f08ce05f4998907513a502460398f83025239ec0f480cb1f0e34bc264802b1d7a03649b98423086a10ec7c08dcd07ea037407b82b90152065c78180f90f0a203404884831c5a111c9ce40f980e63e0c0158ebd025239ec09180290f3220743bd8ec9025e14fa054c073015103760398f83025207a40658d2f1cf63e1c2649373086a3e041fa802b1d7a048c01480390f121e3c3c9879520f21fbc76493110a7e04bc00540cb80e63e0c0158ebd025239ec06c81231ace218c07c83f507e20fe41f580dd0f123e047bc8f891efe1e549ae8ec902ee3d2c17982f11eee3da406585411be107a6039802b1e6104be1808f69072a02940f481f703de3d2c7c484951e7501ce039812e83f307a40f78f4b20923cea039c073018300ac75e80c103f20aae015947a84cb04a46b392d90fc906ee0158ebd1ace4e74998845f1fe6062e0d18f76825304bc0948f81027e09147c3412980563af40c58f87025e037c969802b1e6204bc09f82650362031c71691ab09de3de47108dcd00563af406f92d31f0604a426481ba84cb00ac75e812f01be4b4c7c18129235613bc7bc84c9083615c47988e2d26ea06ec6e642458b7644820ddc0b10b5e113c792418b832e3c0a099cfc50af904be0158ebd0183062c79440b387fe06ec57a4093826603049d580931cbd014605c80b31b9900ae0158f2929120614781916b097100ae901802b1c5a066c155402b805639ec6b392d929360aaa015c0e51e06359c0158dcd25b2066c716402b80a249b427f8f83048a3e041fa85af1cf6039478180db10c634bc264812f005202f415d936f08464dcc7bf803d033a3ddc1c58f6900560a8c73182651e750aee3c280511f0609147c083f524da13fc2d78e7b025e207429f80e51e06) (ReplayFast.packedGroup 6 0xde405a848b00f61a04598847c816b16fc8838571006f0fcc01b405396da087c11f829326ea1cf496c80e5027a04a41bc929d2226248414a80ed0e9e3b1c14b87a505920f941e08037802602940c68e7f006e38c47148e3b00a6379426682bf162100de01b80b5034239143d38f710bdd0a5e07285ad0afa356a140c0a51cfe3d547cf8fb1050238f214ad26516d90a4e0a2838b040a469418d413d843e0a4c09e838b234a37a411f413d843e08fc0a38b6d019a087c39e813d067e50641a0837b27ce4d3c35b86bd22a6392405189d2827b04a45b69375027a051c066837b266a4d849f390031f66051c99a847b0a96072c0ad413d840e04f2149c14716da033410f823f266a072c02c4271865e34020f9c1f3058a311a132d00722ba038419e426384c631ac2c28c6284c716345a442518c92190c1b284648483253410ec2bf0389058e06f8163084107e60fc84f520c6473c13c821d207907e60fc83871d0e3b1210ece8705a107e627a85431c92494482285bd099207e421188c70f5211020fcd375207907ce2d486f683a350841e384030b7d066606180bb1ba502f6819896113a633040cc847b0cb6194434e8bef06a60d5c009834d0179066623e9437196d04062c5806e80871b9425f86e52342010c110821d02020662021d1a1047e090c0e480970132010c0e841ef87b2003428f41c5838a280c2d189f683ab028c2e141c593ee07142ce89f4838b44944f885a113ed06ee5208009151d062696084e3255902b60568671111105e6188829b06ba0e8409481c505c618b4124838112420ab409f83412242427201ec6f70b52290a01dc03d00763d42049c5b5012502f63ab8354809702f4025417386e21a4a059c513016505b6366906482af051c2e741558c9615da09dc73d06bd04be2db837282530e64002839a824f477c8174115807622d2077c2d31d31035e01d8c82819f006407740b186ba130a030c6c10461014e0308e2880a3156c2ae8040805719342358e9c800b00ac1c9838d2396057c1c6802b000a034c0d88139031100ae058839300560014069838d27ae014414482d702be05b2028c0cf01a600149eb8053072600ac0288395071a25341448a83020e035c5e9834d1639041e76181a11c5d035e1bb8ab9069a405a067d12d0726034c00293d7005601441c6828905ae0a4c0b69375025d02c60288a1b00a2001480440a1940a27b41a48a1880a3014409f8005247101767d48eda80a30e4c1ca838d00ba014499b809f1db60a2490f409f81ca06ea028c28907261d3c02e8395071a3dac1c98013013e0174028800507260e541c680a1019e0afc59182bf0b2e2ca48488ff723c6217a050c051057e027c02e800501a60e3415480b1020e02840e7929d243e3cf400f81b3237a3b0c06b878f0f624b7a050c2bf025a3d3c09381eb03a6039493691bd1e0a006447d80a70f2238bc3ed830b03ae2dc482680a11681041e8488ff71e9e074c5b3858b16b9035e15f827f11f62a9481c834b0fc60a6c7558b72816301741c98395071a033a04fc05d07260e541c682f5013e02c408a82db019f033c03e812681630e4c00983bf00a20afc92486e50dbe11240798a9c813f01741ca838d1ed501761c980d3072a0e3402e8289013e004c05880e5237a006407380a7067a3d1477b8e29063e094417a40b1871a0e541c9805d0512027c8188eb2813f487c7fb933721220cd4120405d8512014402e82bf0229017617682ef07260e541c6805d12424cdc80b921f06e22aac92b80e51d5101761b3837105e901460288053800a034c4ae4051871a39f47228395064900160d68107013e0a240698395071a014490b829500b23c9c91f82d72232034c02c872d027605cc4e1800480a30a540d6805100a6041c144839301a60e541c682c922f202c42a5926d01ae04a4541805c82530a241c682d71f25035e84891cb002e3fdc5cc89fd1d4d02c602882c9035a021c1c685bf0806035c058876081af0b2402885bf07fa100c0d68365010e11f484180b18d621762043c26d027616fa02ec0d300ba08dc23e405d8b7e0d9423e405380a206b41c68053053e05ac83085bf0a9609b434a847c80a3014406b80870b720e342ed87ab035a041c04f911905120e4c1ca838d05ae05e40f7844880a3080c16480d70b7606b4083809f22320a241c980d3071a014498b805d237a00643a780a704720f440ab88150b56224202ec203010e16e40d680d30a3e39cc1fd85d880a30a2494e80d7035a041c04f911907260e541c6926d00ba4cc480d926b26be1d3c0ab86850252014202ec20305920f9414480d7035a041c04f911907260e541c6874f053608e402e86b10d8e1d840ab8765102a24aca6e80b080bb041c11c829b040649b41648289253a035c04385bb035a027c88c839301a60e342ec917707f6119c00989fd00ba035c2dc81d503e5035e04385b9013e0a241c9838d266e487c06b815503f2098c35b82b5237a148490085d884c70e3491f41f9871a14020aac5b907260e340fc86bd067a0554072851e83f30e341c985b9013e035c28e8155871a0e4c0698289150616ec2338393071a472c23e40d78d6a1b0c35d80d7098e0cf2043c20b05921854069820b035a270c0b985b90b76041c04f911905120e4c1ca838d02aa021c93680e5203e0cf416b80059ed6))))) (q (q (q (ReplayFast.packedGroup 6 0xe8e2d385a1197503f601b801c809f013c15f8deb0a7203f21cdc225234d0e663378560829310340a48040844f0c3c98f82ee8113089c04443958e62482a1c9d03312c10e368198882814340cc05041bba06606ea1c1d0331255022e819808a86ef40cc9524373a06648c200dd03300350db681984e486cb40cc9924361a06630421afd0330f650d6681989fc86ab40cca4b433fa06627fa19ed03316d50cee81992a2866b40cc6a8432da0665072194d03323a50c968198a7a863f40cc5374319a0662982189d03315150c3e819857c861b40cc6014309a0662a5a183d03319a10c168198c84860340cc68942fda06633b217cd03316c50bbe819857e847f40cc5c4419183ee183a04ac095032206747704211a06615fc2c085430015079e09f8e21298507760ee81e702721b8c07c41dda0660bbc8cb91251f821c140d6838b2106104c6a882f903ba39cca40919f22ed0776892919705de0e2c38281ad21060be443d841307920e1c1bd80050c8e3f041b1810f01f201f40ee823f0ba60844009903302be27f41a6888320b9084681981dd232e44bc10894650d0a528c34782a70976028217cd0eb0e5a2d448de42ef870e16e42a185bd0e0a1cec1bd80a301c6062a176cf11033638f2048c1470121077622482ef05da1c140ee8fc11fd239bc89d919716320be407985a1161d0be68198b27161a0bd48e28b2483bb112417782ed03ba1c147f48e6f0b422cda0eec1dd16850bbe2d18e6e85db2a6c59442e9a24e49ac2e440e386da4b0c37280e285cb00dc3808b6e817b1d5c05e41d986d241341ec81d885bb119c28a827c85b728c40048a4e80f301e41988b6c845349fc80c40db81b608a20dcc0e303721b12121c243287d0b4e52a8a8d079a29c2162c38102510b0e1c38012824b2974004812485771a6423683728557124c80287ad1e2d0a8e37e842c810f17142df89c50c8a051c04340bd8b52168c05e416d90461f24a1693fb02d90a7e5ff80f300990a5e1a980690aa1017602e8b98852b068c0c88ea08413281c1048a3e85270394955855085231d143a3869f0d4218d43b883288503102c06a804084f744ec17a42778a86005a13ac9150f9e1042137c6ff0bf909960a4872325f5094609189b2849f168c50742438fba10e451c422f8b3605f210dca37001229da102cf93049e38f20ffc643181d072e0a7822e836f155c2a841958a9a1542006c3d9001a526428f92d50aa50196036806505ca010413591d482f7390c0c38de2824f137c8e34053861e0c34020401d800a0e440d7838b024e33fc0c4819507160e440028145281e08940bd8053003a0c6a0cad33727d20ab43428a8315f6244a093c005072206bc1c58d6d024e4b644378685122607fc6e141279c22091ca598685253a049c489418d9cfa0b0c79e41899bda3d320bdd40f044a4fda0b7c27512261a120b5c3591e5905761f0919708f904ce25e89ac806f051401b40ed800a029205ad197224a3a4a03dcb5f0b3a16845a99125167501a60028000806f00d41c880050002057a01ac035019a44ac0348037062601ec96c8251251901ee01a806902b60e441c58005016a01ec9de813280f700141c5816b04ea05747ee80ed00f505ae01a803700d2056c1c8800504de0c6c30d933c816b00d4066803705220e2c05a81b70312067a05ac15d07220e2c7ee8005016a004c13a80ed979e18fc27240b58716485c034831a806f057401a803700d20e448958005016a0e44066912b07163f74076407784ea01dc13b415d87221d3a076c01313fa03b47d08fb282674f746d940ed93fa3a040b7905c816b0334122817b013600640828e48806f00d48958391000a00dc34d900302d608149334037806a44ac1718bc4806b00dc05a839107160014132807b048e00d494e84e501da031c489403781da031c034831b072200dc05a838b000a004c93a84e5048e52cc94e93dd179e23f2076c06906360e4401b80b50716001402080ed00f652cc93a93dd179e3472076cedd0c1901a60768065040a473c0348391000a1ce405a87530cc103b61c8801303fe473c102839107162ff44df800526ea08fc96c8753043e086c0764069862e07fc1c8838b000a44a47ee80692036004c076c91309c902d61c883bf17fa0c6a046c39129661a5c2a08d1e80f70e440094069872208143a4405380ca135201bc005006b086c121401d800a0e2c99b81db03be0894836827b273a031c1e9804080032db410f813d000200740669375006a04a487c803e806b2db410f813d000200749ba838b22264ea47cc8b6d043e04f4000801d047e0e2c396820722260de494e873d25b217542e9862302b60b2409081330501007619f834107163c9a000c00103964f8a000cb6d006a04f410f800106821af415a91bd28321cf435b9143225a41b480d93e3019a026c00e86c30d6e00dc2ec8053032a0b2404640538b020f1c0e89062806f17540f48581289500d609e821f00020d0435e82b5237a142ca0c873d0d6e450c361833f07164b248368b6d012e4c7c20e893f004a1df401b83bb0832176420085ed0c5600d495a403780d2081c80d944b048a4de401b400196da087c11f829300a601a410381fb03924cd44148b6d0e7a4b649ba807901ca04f4066821f208a000419d837b16da01e40ae80ed2006087c11f873d0252) (ReplayFast.packedGroup 6 0x2e6207bc37d015e3fd407d818301ee3b0a059c591214e19bc03782490e7613fc2d3859d232e02cc52440f7868a0d2409b81c481af02bc2a680dc8093012406b806f0c5a0c242c4832481af18b407d80d70d0a114c0bc87810389035e06b817d0ce623746a986270c52185c83994870516115c01f850f10a9035e06b862d14360a6c07d86d71b5a187c5f886850e4e536c54682fb06ee182a06bc0490b1e01ba024c29b0dae34cc30f90f31546101439384a3007d010e04c8040803703dc004814d038a0d1400d8ba90099006e2b8827700850026004868305b6168410d40098012012436492f10036286c51788791fbe053406b868509b6210206bc7c50389006e43c8fb70cb61ba46f687de8013002402486c9003605340e28a05140e114406b837d0d0a197c1098429141d035e057936d00de4c740be4009829a07141a28009015e4db4037817d002e04dc089852f1d7e0d9c1b8827a801300240a681c5068a035c0378125224a05f2092c4ff0226005c09b910881af0df4342814d038a0d148cb816104ee057c2a8835b01ba49b40be811312661e9c74b8ea90a6214cc80d80d71b3d01260a6868303761c2c1c18009038a47cc024411780de162c19240498dca04cc18f800d8b3a0c92004c009022e15e418c40098e161a0c006800904120492006c00d029a0714024817d0e16006c3418cf910fe208c0b38a0b210a0bac353881482cf11447724049801a1c2c00d868319f221e47db91250e16059c40a400d803605340e286e5068a0b5450e8a2122f6220443f88791086204c4118fb7009205f400683a9135901263a8890127f9003651786e90cb61f7c41188a511461b241d790b309fa40fc3738713200204d429b8471018601240068bc2829b07240e8834928ca217c8cb833b03b2287400481dd144245ec43f881310461efc0a683af28b107760049463029a07b485641d983a20d240e4885f232e0cec0ec8a1f03ba28942c4900103da08ba0eec6e90ca228840ee806f1c1a163c27e83af0299077690d946683b307441a481c910be465ca0f833a83a30724189811703a20d8c0ec833b06fa126c342832104261f84196832a83b31c2c1b941d183920c4c38590910705073e37183c5181a0a3427941c98572072415c81d102da0cec366882b039e254434281d301410746366865103a246a4a2141d18572072617f80a082db168c192416786de14f20b1c6e50355058607b80a4821b0dfc05740f780be02ba069c2b1055e059c1d2846e815f44e4830935f262e02bc1d89317074602be98b801726be03bc98b876101a602bc0af40ef85d249ac00540dd83ba1542069c4af24da067a066cf6b22ea3b0a05ac39d2662244a059c29d11120aaa057c6bd06f648fa04dc1791ae5020e50d82a914c60c243e4808328562a3430994010dae06fc39382fb12f6536c0e2408386121bfc5468a1b055250aa03dc06f0b1629f2006c1d90019019e371816c80af162c680403d893e1052019c0330102020c8378e1524d500ce05394a720de193470a40218042019c09f8033035e15aa019c03309ce008406684ed01a600f46be80ee807b00cc2ab8ce2806700840d78fe0804304fc9eb803d0aae157c010810d25864f2418a835d044500869eb803d05c64f5c01e85570b724b0c01085bd0abe016409f902101c2026c0e884df006601ec136805702c21bfc05985e3233a28ea03dc07b1f6635f4940409b89be4bac4e492810bb500f69eb85b90b7a00cc057809b088a467405a8a3d002e00f205ac03313a600149eb85bd2329026e01993d7015e16e42de80b501364a343028a470b3a292205ac3ff01ba0f7c1ed88c70aca384c33b940a81371594233407ba33a28f203ac2631cd901b603a87bc80674f5c1608005013616f42dc8033025200dc16c8053080a35da019c2c10b7216f4002809b071600cc10584eb015e0164961890d1392088a019c13f0582137c002809b0b7216f409e816324f600cc02087ff00b208dc2aa8405081a4ffc961890d280e10f44088649096201b498785fb0e12005c15185a1076101b689d847c806704fc1608005013616e42de806d00f600cc3a4890d03f613aca03926080f7001409e8163071616e42de83810e76005c8cb839921be0f2c06c80b5121a0ca42ab807b1de102d637291a10392091c46180f6813702d49ba83b909ce026c9eb40b585824d8405a909d1551038e0f98392816b04fc9a793e701c6155402082c1016a081c12340b5a7ce4d847d9934f27ce038c2aa93e726c202d423d91972276124493540b5858e02d423d42c78762057416340e3a6c204fc94c92c3004235f403980e3197202cc34d8fb3058e119c1d8cc6b0b3a318a1d6c31102510d4689d935f24d50b069f382c126763c440398906858304fc888420b8bee10f20abc2b9058200dc7b9409ba6c6055c04d8d2307723ee20abd3632676055c1dc8f2c82af026c99d809f9d9e065c788409b8a8616fc2e180d52512055c04d8019020a1b948c384030082146c105835d25e5003e005812f000a06b40d783ad06a21f54156809f132e466428f83fb001d0eb60af83ad01b2360c78243ad82be1b9425e83ad1e0a41740d18e97240646f427c80210032101c24043ad82ee0e3426d86c90ca21d0437488791f6e067481d430785fa167418343ab83ba4c5a03dd0f500f5)) (q (ReplayFast.packedGroup 6 0x7ac11c8d87000a3e6c70b8131024a0e14009808f1bca0afc001898f07da12ca047d203010700141448299021501c60928111070a004c1c4800502660c7426c80710106023c05380b9043a398205cd203030e3a8a053c013057a07c41a787e90f5e070a047c0131c320af41a787e90f5e051c24281b3202a387a041c0131e2a0af41a787e90f5e051c24281b3202a3c62038c1330712136418e82990512049408883850026017c0029309014e048c0418071011e04f478a80b91b71023e0478f15030a3b8a047c2bd069e1fa43f587af0f0e12140478dbc828f0af40f881c0827b0af40e241338512017c1c04125870a001409291611ca6048c9018f2c824b4c241c28005024a36dc861800504f904960029309240609f2091c267203504461c480051e3e0c8c0c793091c5103f60948059073d033604f81390362031c18782ec813f0c3c04f40c1996e07bc74e4091a0823c12039c073070e480c823817e80e7004c01ad2d9068a00d420d9160806b024496c80350836065c6d54035818e0b3c010841b0b5a0014048803925b2009c0b880730b7600d477b8f0d1ade0294787813503ea0fd4283915f0bde1324124807b2585026e9f280a6806b04fc0028345006a0b641234091a4064b6420d8d9f02e23a5a046d3c70739021e06391bd00f700640534059800a0e1404a8385000a016403bc05b123101661c2800500cd015e197805719dd00ee3eb830a804300142de85b9035e023401d85430042006c03d805903160e1c0af8fb305a2024411a807724da406c0cf407b8076155416485bd000a1a6c103807b070e350a03dc08d007616e42de80870a86006c002869b0aaa0b2430c8557015e01ea02cc08d0076150c01085550592016423d82c3015d016672a8358807706bc04d805903ca1c2c06685b9011a030400d8d7d004216f4002803b028e02947b98e85025a03f47d9809119721c741038f55220a3cfc0da8ecf02ae0bc43ec40fd807616e47b980211d0a04b401485bd1f5a157c2d68d2b1f4a05747f7847a8137030401085b90b7a16b4002803b028e15a41da840d080a3ecc0528fad1ee63a147d28e7f03ea026a066c0c1000a051c17181a90ad103062dc80a3011a057c05ac07305d902c60d28e08813704b4695408d800a026a01dc03b0b7200140d7838b072202bc07e801d00a6152c010809b031500ee9aa80b511d20e44060813d024a051c91c80a5016a0084046838b05f61c2c3908311062e037405880410ffe0f942028e7f029209bc088803b20362a0c0cc823f019a3e546ec8e7d1ffa3e3409185e50321044693680a50d360bec48981110266520c88782f315762ac455a4149a53a4ef40f040b1818e07140b78cff253a02c209ec0b5002e0e2c8488125011a051c91c869b027a4f7433d926b272e04ca09ec0b511d104ce93691d11732244c580833715d504460668f8f1f2a39f401c8250816b04cc37281250722051c91c808d071604f405a8111212244948e8926b122504466bd8110816b097c8fc91d1016904460a39239014a1a6c6b68f8f1f2a37640d580c307ee07dc5cc8ec3007248e40528111266a0a1c6e7413d814a1b9434d9317027a35b47c78f951bb206ac06183f703ee2e6447188e71d860444142413d8dca0b5c39e91f920460ab47199331278a1814557837504b504ce01b8125011a051c91c838b269e031c915889f0d0a02941878204824b051c98a838b072221ba046c20d0292031c206814702b61c8c2b6826504da0e2c046877f07220c6c46a90910e0e12f409282cd048d04966b681ff05ad02361068147081a09b40ad808c81bb0c4401b40b1831a004a04dc3530279022e04585c2810b0dec057408384c24094964838080f716e40a380210ad207e47e88e1508f9019e14a828280b701fc82f4023815e150c06e401b801205f2006c00902fa1c04011801b00b60034548405b801205f490e805a80471cec904854700460734844401b81360122006c00902fa003454a921d00f5003618486c90e16194404180fa801316a4006801b102a006c00680850b522a4454a806706ba004c7e7800880cf019c042c00d0b520c2400d8a950d9213fc2eb80fb0536021481380b10d0a29f425b8a1b0e6e0aa45f88a550cd62a341698836816316a4006829b010a006c27f86730576286c40a83270161020e3e286851436205422982a91f9e002456240678b520034548801b152a0c2407d81c506ee4e6443f8a1b00ce205200dc5a9001a006c2d4800d09fe020c50d926d0163044c00685a909b6057c74b4083854200342d48a91036e16a400680830cb204940588a8c810700340c485a9143603ec04187b7024a0d74058825d151a09fc144868503a640d2092c5a9001a298c0c48a1b061203ec1bb945081ef04a400e839c8167146c82d81cd25e618841de8221095a0b9a042c06f0b1e01bc0068d74803735d4037400d89fe03ec042800d00363fd43bb8685038a0dac662849a8037003404280fb0b2201bc057837d0d0a126c50b80ab038a0d74009859d0035003607d80b30d0a0214006865106ce13fc07b81250eee4ee40e241258b3a29e207bc0fb010a0aa41b38113001a02cc34286510d9209d42ce8ac5038a0d1400d812500dd02ce1be80af0b2201ba042c00d09fe03ec0598685010a0d9c08980f7214d02160598685010a) (ReplayFast.packedGroup 6 0x5600a800880d7493c004406988aa0022031c50d00110186410800880bb521c00440578c5a002202acfc10011014646e8008809f41c4004404d8d0618aa022c61f0011010e3388008807f1234004403d8d320022017c69b001100b608e811f00c601ea011c35300d1005614d90948023150c04540098012010c00a8cb1005e167466980230a860a5c0084023802a015a008c011002b008c01e4011805e00440168043002a305443c88251fbe360c7ea4023805e05640168071052221e44128fdf0b3a16844b3858b06c602bc661936d18e9004601786090046006c2c58010805b00fc038802d06960c74022802380122974011801a808b01c4016834b020200ba01fc071005a0d2c304403d805e16742c5803f007a30248d98cc2807f0024042803f17d900b6021802f0012162c2ce802d182a2fb4604803f80462fd2016c02f0b3a162c021802d06ae00fa016c0850059010e2d1802e802b01c4929800919620054627402f805e010c66e402f94ee01345ff8bb9008a1ab40178cbb00e202bc1be8af1069605cc8cb8ce4809b00bc042847a808b0114017847a808b0024026804319ba155c0178cbb17721b4c7f782fb18d601145ff810d15e203bc8c8404580863374004804d0da60bec0578363005e32ec5dc81130df601c415482f70f9e3f244878a7680870604017c04300120134017802306f64db424f8010805f2ee4027825900e201145af8a77069a1b44004804d097a33bc1ba802f10fe21e485788231f6e104466a904f021e14a45988ce4809f29dc0228043001201342a39305009e33741728550809f165c677404586ae010e5ff804300e20d2c53b4043808621e47ef8a7717fe01c44878bb8805f002402680710e8619540174043801201340389253005f00546214009801216b40178056807f01c48fb8a90805f0024017858b030100be2558009808600fc0048045197500260178009008a01c45cc8d4b17fd00be042802e808b167401780af06c600fc0388a6b010a0df45fa8aeb06961652021c03f08f5010602783a0807f00bc5cc804100e2010c6778a7706ea00fc3568bff032a48741a581a703962d7a01fc04317321cf40228353043e00fc9f08af12932078c67281d306ae29dc264807116be26a41a6812a808b010c0208cef0b5631aa021c5a1005e01042648045008610ac2d18b02808b01042d18c86808712d45cc804100e2010c90685a3152205441ab8b75069a0a9487a863b0c5e302a021c42b005d010601784c901ae09645cc80f31732035c12c912520b20a7c2d08be2806300c400d403f86a6159a017ccdd0b3a09c4016c0111985005602a8015005a020c7e681c7051a23da016c055005a41ac20b80151f9e3f3489982070dc6071c017806b0c5619dc82583590036057c03a80d9007e4e3c12582310a5a4ac49f8403f8d7e1b04022402f9f9a071c8359133040e0f1497d81fd0a5a025ca06402d802a3f348998207078a43e4017802d00c600fa017c04103fa0264a06402d878a085200acfcf00aa3f348998207078a108c264802f20d6010c030870b1e020144020813f005a503411e9113002a0d6400d80d91dae3bfc2448efc802b005465b402d805e01847e69133040e3c04021804101fe09ac0e391311f9e011c1e2802d02be107422d8ffb0a1201740038078805b00bc0308fcd2266081c7808051039e10e4021804101fe04fc090826b038e3f3c023841700aa0f14371808f20960d6400d80d9005a08c4050c6b90e51023e22d845f272a1422016c1691df63b5c7478ef11a7200b41f88039045a18e47754061805e44cc7e68207008618ac33b84171f9e412c1ac807502be018203ac6b90462004a030cfcf008e00bc8998fcd040e010c315867700aa105c3718f01209601041ac801b028604fc0e780d909c201140308e9a808b35143624043805e3f3c1e291331f9a01ac205940d047a08cc082900b01c201d2017c0f11f9e015489983c51f9a010c035840d081610040e78571008a402c07080a7005e06fc050808f00e2006c1658498814f08f4119807586820d6400940439f9a071c8998207078a1b8c03a8571051a13cc0a1804304ad01167e681c7078a125c7418044811f2d4c5af8599167501d602a8074810715c403a40559f9e020c39e84bd22660f1437180550e023fac9a981412291015604184bd1f9a44cc10383c50dc6015427c808f0d7a1c1c315806b2016087c050c3530681023e1e284bd0dc6015427c80470e7a44cc8aa813b0d8a148c03582b322de17b420e40558e7a451425e8fcd2266081c1e286e30a8a152483b80410e0e04ec36282b300aa064c20e9333013219dc1aa8b6d1b2e0ccc29a4083810644cc7e686e3078a45147e7808f0a520d6412c860100e20e9c5cc408f897a13e402b873b0e0a06e2041cfcf078a1b8c38085471fd6368c8c3406580ca0a02038c2fd060e16842d18301224a0c1202fc11b0725013e0038128807703ec1bb80a103ae0cfa003c08300be0e14003930904ce25547f3801901023b4408f873d068209a46d24007800a0e140098111024a020c144805f0712001c901838104823972003c18f0222001470b81310006020c0388203024a0e140098289053208e47cd8d87253a387c0f5808f1c6a48b471d92031bca0afc4c7804f000e14dc01d408f822201c4144929d1c3e))) (q (q (ReplayFast.packedGroup 6 0x2a015c04d007a00c40178057009e00ac901805d00be12bc65b830f05de000c37284bd21ca492c113843101a602241c0405f809a0c3c1778057009e00f400186e5005e00c49018cb71d3a12f4872924b0a3a034c040826880bb01341878057009e00f4001802f0062480c37281bd2681015e027802b005e480c02b8dbb05de0c3c02e901300de10d4479405d8d76013c01e80030dca00ac0179203044e3fb202bc02f00ae013c01e802b0062480c96c86d50d761af400186e500de006c4d6838104e62e9417780c9061d015e0158094809f00f400186e5005e00c40d5403d807600f2026c02b1c0100f657f802b196e00f4187943f20fd00f60a58006805700bc8e79063027202746c4803d15fe00ec08c80e70682191c015403d805e04e4066803100061b9401e86bb097a4b7201ec02f0062033409c809d239e418c6c4803d000500fe1c5838700f900f601e86e5240632dc74e816308ce472427c81190a320bbc00c80d2807b1b9407c40318e7a1afc001804d007a00c4066403d8b661cec74e804d08ba0134238873b0d7e1ae483f8cb70a3a00f401f828f094e0d94121404d8e761924321873d005e1fcc6648d3d196e3a7427f84471c26119428a8d3f013a34d40498423007b0bbc6be402f813e015c0018339239e00bc35c86bf0e7600c43f98cc91a52068465b8d1b24aa031c88a40318dca44849b0810309f200c427b402f8672015c001809f007600bc89093610206051480c906703d200c621a82ee805f0ce48318005239e027c017803d006220fc0278cb6806301348cb80c0805f0ce401d805f0716418c8e78057000600c401782791c4208a400d402f8672001402b807900ba00ba018c33900760014018405f8672067c09480c729a9015e02b809f107e001a02bcaff196d013e02b877715fe000a00bc6470c9a0e6c112815508c9001e39e804f0076001c5b692d90046087c020805f002e3cb202fc357004600ec020922b009e0de48b5810a809f008c01d83571fba107c1cb91731231012e0728343237901268038829043100f682e8197290500ee1ae803a801b0034001403b86a6000a019c38102520d74001402f80060d7401780332256073416f4033805e000c045835d2342473c0ed906300ea52cc325822128d600cc06a8d8900a6029c23b901902ca1af4027838105ae369c47e835f06960bd2019c00306ba022c018d4b3007900be001808b06ba04fc0f391210105005e954916880030d4c0008040802305d40bd400382be00ec0098003013208f4055830f1f9a0bba001c04b0156000c005812f002e00448f4802e8023005c055804b00161744097803100220ada00bc003071e0122008c0030156012c8f4800a8007012c727804b0156010404c823b073e04bc001808500d20e02001c04b0156010404c823b025e4b6405b824d00160c8c05281f5025a000c00b805e800702ac018812f0096002c2e88d95000600a479685ad0132004428a821105ba1814211843b0066500c0a783ef1e0d0266018804b0daa012c0238338811f414c017404b8076004c025838700f701ec704819d1c5d01ee0cd81a51e09012e02580ab000a01ec321873b015a00f4177803f1d3901ee025803b0026031c1c3808f0131012e01880370156031c9f3804b00f64b64396803b00260e1c07680731a3a37146ea819d034604d47288dab1d2e00a405d8139048a14ac68183f5022a3ba410092d503bd01ee35980a0809700ec00983870096432c96c404b8076004c1c380c70062012c0d882cf0272411c68e404b8076004c0768005070e02ac06393e7006200dc2d685bb035a0d440258047121a01cc27785710196345c071404b833234746e28d031baa36fc0ce813507ea39446d58029022a3ba403d8ee71e123c1c2258505009502ae05a8030814f015c1624061806e04a2024c013007700c401d83610b42012201dc03b0062029c05c833c807700c4024803b0b420d8201dc031015600ec030855923b60cf2055c0ab067a00c405cc58b009102ae01881ad00c21cec1d580af06fa047401d8e97015619ec0d0946b1c1102ae1b6836124d63ef2030c3770062168c024c0491fae0be2024c34d068e0c3201dc14f02a20e341a68b2080672c7c07a8bda806303ec0e282a70062012405c80ab0da20d2401d8033020100ee53c803b14f900ce07d81c501560d2436880b900620a9c0ac80610d0a1aa481c908d110a481c2d18a430066083a030c0b9031203ec0ac81c501560d2436880b9006245648468885240e168c0308a42815702e401880aa817300c402ac055003502ae024838280770dbc12940318062006c06b81c501f6006c0558685007601bc2cb80b880770364018801b075600ea06cc01b01f6071401880d901c215341d58701003a451a070c0ab0d0a3fd483f40d98062006c06bc325022e0eac2d18308806300c406b403b81f60714153803b03120e0c3688651258a463443c945d16fe52b206bc06f038a03ec00d81170b2e02ac34280b98b1644bc53e404980361c04024406380420a5a021c00716d900ce045804300c500260198008801f1a0c007404980920022059c0b3001102b615d8008814f50dc0044099815a002204bc7a10011023e221800881170a6c0044085a0e60022041d09d001101ee34188d280f32714004407595520022038d0550011) (ReplayFast.packedGroup 5 0x1ac00a805100e21182004c009001b006c57f89d280170c440204009802e003400b800b001202a400c4009803e2bfc00b801d0011007e00b873d15fe1c04004865125da4b940e28a63055a492a00ec1c5143629f443f814b14c612d42d0839514aa1274546400b8016002400b83450032071436894dd049d006639e87010dca0ab44a4924b01d6049c9cf4017800e0012004c00902da0c22007cd71020d002e01d801280132bfc002c15f0003002c0008003003200fc0058019070e0e2c0008005005600240cb819b002e37e40528eb300264b646cf8171001e01b412480328033002c004819d032e005c015807b25b23b0c05780052406347401d80f680033f74005800507160002007c37b0756006a004c0270122009c00480b11e09002600b92030056009c057800b000a06bc010802900061b9401d83ad026e01f48de801d00a6007c00c80e701d2033c76283d5294e1284097933d066a003c0044029810e0894025402780160e1c1c58005005606bc0d68021002e16b401486bd1e1e3bdc052802d0b7e00bc9018e97007206842838e0925b200d46d58003004e02ec03283031e2500be0098ef720323944724821c805b002c002838b00560e1c01486bd0d6206b40978031005a1af40058387071600ac0d781ad0042005c01a8003203200bc039801a806b0de404d402f870e0e2c461803f1de900b67868ef70026005c0058e090342113c74b920324da03e428c90191ca2119c15f8b390b462d02014cf1100160e2c002802d00160014015812f0062029478680c3070e004c0108f0f035e06b42d6802f005100c6786808f014900be37280170016480c97084e11d2e03444a481a1003600d4704402987163bdc00280a503ea0e1c16f8e5102a6332c01f802902123c2474b8f07099a26d2016c0010005005e6a290cb002e1cf4001873b001600ac26d86c10d7e1ae439e86b3004206b40d7838b070e1ca417081771af2357c05e870f0a3a332c6bf40178e761afc35c873d001600ac00d801d0042003400b851d079211841b4802d031234ea016c73d01f61cec0ce84db02b235a46ac8bad14f21c3c82140178e7a006c001873b003a00841c3807d0195002e727802b0aa2002c79681630006002c796802b23b20654003400b8016480c19c400ba5b200ac00b812f1b16002c015812f03a9005e00592d90056154c36a80a280174b640058003002e461401d8042802f005c01591d90aa5005e005800311be005c017803106f200b2018c02b025e2312017d25b2309002e015800b005e170401880db230900c600592d91b16006c8f8802c805f002c37281ab1189002e19c802b02c6)) (q (ReplayFast.packedGroup 3 0x36003800d15fe016499b8015233608ac2078cb6802b0164000800f001248fc15a80fd200e0952006c063001a0002007c01906c63f741b1800f002a0234007836300ee268c007c01506c6006c3ea933101ca003a00dc01b006e002200dc01506c6006c000401980320d8c1c8800112320e4402d80668033000400a83630032006e998800f00020d8c00a80e50033363c1cf4015851200ec1b1800923e201841ce400d8526019a004c00d0012168c00a4009802a002400c806f012e29e427d8009003201bc04b80068033165c00ac009002a015457f8015802a0024045803b000e000c0598814802b002402280090116) (q (ReplayFast.packedGroup 2 0x36da005c0630007005c01d800f001a002c001400d801e010439e800f00220c440239007001900460078013000a1cf40008015061e1f3486192d900223cca00ac00515fe02fa007c023000900360b58008800f001c006800901ba00ec094400d801a0004213932b0002003410b80490e7a4b64004800f0f75) (ReplayFast.packedGroup 1 0x9000e000c0028001208a4f6c06f802500fe008c13e4007a406000e002800300160004003841f05260cc413e810b018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29688 : (runProg 6 (evenMask 217) (s29688,get4 s29688 0) p29688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h64 h78 h79 h86 h91 h96 h109 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u114 (R u86 Z2786 86) 114) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s29688 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),(R Z4797 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R Z5563 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2666,Z6920,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z213 65),Z3877,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4885 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2051,Z5746,Z2051,Z2051⟩,⟨Z2857,(R (R Z7162 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z476,Z4293,Z476,Z476⟩,⟨Z1403,Z5303,Z1403,Z1403⟩,⟨Z2191,Z5849,Z2191,Z2191⟩,⟨(R u121 Z3028 121),(R Z7358 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4576,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5424 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2399 u78 78) u109 109),Z6715,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3359,(R (R Z7758 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3730,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4816 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1919 u109 109),(R Z5655 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u114 Z2704 114),Z6973,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z3992 u78 78) u91 91),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 Z1228 96),(R Z5200 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2073,(R Z5767 u109 109),Z2073,Z2073⟩,⟨(R u57 Z2918 57),(R (R Z7201 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z546,(R (R Z4337 u91 91) u109 109),Z546,Z546⟩,⟨Z1461,(R Z5332 u109 109),Z1461,Z1461⟩,⟨(R Z2238 u111 111),Z6076,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3094,Z7444,Z3094,Z3094⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4644 u109 109),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5465 u91 91) u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6764,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3454,(R Z7819 u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3797,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u86 Z1125 86) u118 118),(R Z4847 u78 78),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R Z1974 u118 118),Z5679,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u53 Z2736 53),Z7044,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4048 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1302,Z5226,Z1302,Z1302⟩,⟨(R u121 Z2119 121),(R Z5795 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2941 121),(R Z7261 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4388,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1498,Z5372,Z1498,Z1498⟩,⟨Z2268,(R Z6280 u46 46),Z2268,Z2268⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7577 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z885 u22 22),Z4716,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u114 Z1750 114),(R Z5489 u91 91),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2502 u111 111),(R (R Z6828 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3839,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1160,(R Z4866 u78 78),Z1160,Z1160⟩,⟨Z2016,Z5718,Z2016,Z2016⟩,⟨(R u53 Z2817 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4233,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,(R Z5269 u109 109),Z1336,Z1336⟩,⟨Z2169,(R Z5821 u109 109),Z2169,Z2169⟩,⟨(R u121 Z2979 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4511,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5394 u109 109),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2287,(R Z6556 u46 46),Z2287,Z2287⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7681 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R Z968 u91 91),(R Z4777 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1816,Z5537,Z1816,Z1816⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u118 118),Z6892,(R (R u114 (R Z2611 u113 113) 114) u118 118),(R (R u114 (R Z2611 u113 113) 114) u118 118)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),(R (R Z4802 u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),Z5568,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2684,(R (R Z6931 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨Z225,Z3881,Z225,Z225⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4895 u78 78),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2056,Z5750,Z2056,Z2056⟩,⟨(R Z2881 u64 64),Z7173,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z490,Z4300,Z490,Z490⟩,⟨(R Z1419 u32 32),Z5311,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2198,Z5864,Z2198,Z2198⟩,⟨(R Z3050 u91 91),(R (R Z7382 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4592 u109 109),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1637 96),(R Z5430 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u47 Z2404 47),Z6732,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3412,(R (R Z7768 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4822 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1948 u46 46),Z5665,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2710,(R (R Z6991 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R Z329 u79 79),(R Z4008 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1248 57),Z5206,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2079,Z5772,Z2079,Z2079⟩,⟨(R u57 Z2926 57),(R (R Z7226 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4352 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,Z5339,Z1472,Z1472⟩,⟨Z2242,Z6172,Z2242,Z2242⟩,⟨(R Z3101 u128 128),(R (R Z7452 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z762 15),Z4662,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u65 Z1694 65),(R Z5474 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z6775 u46 46),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3470,Z7835,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3809,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1129,(R (R Z4851 u78 78) u109 109),Z1129,Z1129⟩,⟨Z1978,Z5691,Z1978,Z1978⟩,⟨(R u117 Z2749 117),Z7057,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4192,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1312,Z5232,Z1312,Z1312⟩,⟨Z2136,Z5801,Z2136,Z2136⟩,⟨(R u57 Z2947 57),(R Z7279 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4406,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1507,Z5377,Z1507,Z1507⟩,⟨Z2272,(R Z6336 u46 46),Z2272,Z2272⟩,⟨(R Z3183 u46 46),(R Z7593 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u86 Z901 86),Z4727,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1765,(R Z5493 u91 91),Z1765,Z1765⟩,⟨(R Z2506 u128 128),Z6843,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3858,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1165,(R Z4871 u78 78),Z1165,Z1165⟩,⟨Z2026,(R Z5725 u109 109),Z2026,Z2026⟩,⟨(R u53 Z2821 53),Z7109,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4242,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,Z5278,Z1340,Z1340⟩,⟨Z2176,(R Z5831 u109 109),Z2176,Z2176⟩,⟨(R u57 Z3000 57),(R (R Z7331 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z654,Z4536,Z654,Z654⟩,⟨Z1566,Z5400,Z1566,Z1566⟩,⟨Z2292,Z6584,Z2292,Z2292⟩,⟨Z3319,(R (R Z7696 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z976 4),(R Z4782 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),(R Z5543 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,Z6902,Z2635,Z2635⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1036 53),(R (R Z4806 u78 78) u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1874 53),Z5580,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u114 Z2693 114),Z6937,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z250,Z3935,Z250,Z250⟩,⟨(R u96 Z1216 96),(R Z4900 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2061,Z5754,Z2061,Z2061⟩,⟨Z2895,Z7179,Z2895,Z2895⟩⟩,⟨⟨(R u15 Z499 15),Z4310,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u96 Z1433 96),(R Z5317 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2219,Z5870,Z2219,Z2219⟩,⟨(R Z3073 u64 64),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4617,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u96 Z1644 96),(R Z5453 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6739,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3418,(R (R Z7790 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1107 86),(R Z4838 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1955,Z5670,Z1955,Z1955⟩,⟨(R u53 Z2723 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4021 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z5213 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z5785,Z2083,Z2083⟩,⟨(R u121 Z2930 121),Z7239,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4360 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1476,Z5356,Z1476,Z1476⟩,⟨Z2250,(R (R Z6229 u64 64) u128 128),Z2250,Z2250⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7482 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4672,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1712,(R Z5479 u91 91),Z1712,Z1712⟩,⟨(R u47 Z2461 47),Z6784,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3493,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3828,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1146,(R Z4856 u78 78),Z1146,Z1146⟩,⟨Z1990,Z5706,Z1990,Z1990⟩,⟨(R u53 Z2755 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4200,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1319,Z5249,Z1319,Z1319⟩,⟨(R Z2157 u46 46),Z5812,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2953 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z603 15),Z4414,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u96 Z1527 96),Z5385,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2276,(R (R Z6445 u64 64) u128 128),Z2276,Z2276⟩,⟨(R Z3207 u128 128),(R (R Z7617 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z922,Z4732,Z922,Z922⟩,⟨Z1796,(R Z5507 u91 91),Z1796,Z1796⟩,⟨(R u114 Z2600 114),(R Z6859 u46 46),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3575⟩⟩,⟨⟨⟨Z175,Z3862,Z175,Z175⟩,⟨Z1172,(R Z4875 u78 78),Z1172,Z1172⟩,⟨Z2030,(R Z5731 u109 109),Z2030,Z2030⟩,⟨(R u117 Z2835 117),(R Z7124 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z440,Z4250,Z440,Z440⟩,⟨Z1349,(R Z5288 u109 109),Z1349,Z1349⟩,⟨Z2181,(R Z5835 u109 109),Z2181,Z2181⟩,⟨(R u57 Z3010 57),Z7343,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z660,Z4548,Z660,Z660⟩,⟨(R u15 Z1570 15),Z5411,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2385,(R (R Z6652 u64 64) u128 128),Z2385,Z2385⟩,⟨Z3337,(R (R Z7726 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z984 4),(R Z4788 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z5552,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2648,Z6907,Z2648,Z2648⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1043 53),(R (R Z4811 u78 78) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),Z5585,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2699,(R (R Z6958 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u86 Z270 86),(R Z3986 u78 78),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5193 u91 91),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2067,(R Z5763 u109 109),Z2067,Z2067⟩,⟨(R (R Z2909 u118 118) u128 128),Z7191,(R (R Z2909 u118 118) u128 128),(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4322 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1439 96),(R Z5322 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2230,Z6036,Z2230,Z2230⟩,⟨Z3087,(R (R Z7422 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z719 15),(R Z4632 u109 109),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5460 u91 91),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u47 Z2412 47),Z6751,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3425,Z7803,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3787,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1114 86),(R Z4842 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1965,Z5675,Z1965,Z1965⟩,⟨(R u53 Z2729 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4036 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R Z5220 u91 91),Z1288,Z1288⟩,⟨(R u57 Z2100 57),(R Z5791 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2935 121),Z7252,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4376,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1490,(R Z5365 u109 109),Z1490,Z1490⟩,⟨Z2259,Z6256,Z2259,Z2259⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7522,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4701,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,(R (R Z5484 u91 91) u109 109),Z1743,Z1743⟩,⟨Z2493,(R (R Z6805 u64 64) u128 128),Z2493,Z2493⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3832,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1154,(R Z4861 u78 78),Z1154,Z1154⟩,⟨Z2007,Z5712,Z2007,Z2007⟩,⟨(R u53 Z2807 53),Z7076,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4214,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,Z5261,Z1328,Z1328⟩,⟨(R Z2162 u46 46),Z5816,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2975 121),Z7298,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4474,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1533,Z5389,Z1533,Z1533⟩,⟨Z2281,Z6500,Z2281,Z2281⟩,⟨(R Z3233 u64 64),(R (R Z7642 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z956,(R Z4773 u78 78),Z956,Z956⟩,⟨Z1808,Z5525,Z1808,Z1808⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u118 118),(R (R Z6883 u64 64) u128 128),(R (R u114 (R Z2607 u113 113) 114) u118 118),(R (R u114 (R Z2607 u113 113) 114) u118 118)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3873,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,(R (R Z4880 u78 78) u109 109),Z1178,Z1178⟩,⟨Z2040,Z5736,Z2040,Z2040⟩,⟨(R u117 Z2845 117),(R Z7133 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z462,Z4260,Z462,Z462⟩,⟨Z1367,Z5294,Z1367,Z1367⟩,⟨Z2186,Z5845,Z2186,Z2186⟩,⟨(R u57 Z3014 57),Z7353,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z669,Z4569,Z669,Z669⟩,⟨(R u96 Z1581 96),Z5417,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2395 u109 109),(R (R Z6688 u64 64) u128 128),(R Z2395 u109 109),(R Z2395 u109 109)⟩,⟨Z3352,(R (R Z7747 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z990 4),(R Z4792 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z5558,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2661 u113 113),(R (R Z6916 u64 64) u128 128),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3671,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),(R Z4798 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),(R Z5564 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,Z6921,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z214 65),Z3878,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z4886 u78 78),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2052,Z5747,Z2052,Z2052⟩,⟨Z2859,(R (R Z7166 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z482,Z4294,Z482,Z482⟩,⟨Z1404,Z5308,Z1404,Z1404⟩,⟨Z2193,Z5850,Z2193,Z2193⟩,⟨(R u121 Z3036 121),(R (R Z7361 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4579,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1633 96),(R Z5427 u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2400 u78 78),Z6718,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3373,(R (R Z7762 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R Z4817 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z5662,Z1924,Z1924⟩,⟨(R u114 Z2706 114),Z6976,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z317,(R Z3993 u78 78),Z317,Z317⟩,⟨Z1235,Z5201,Z1235,Z1235⟩,⟨Z2076,Z5769,Z2076,Z2076⟩,⟨(R u57 Z2920 57),(R (R Z7214 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4338 u91 91) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1469,Z5333,Z1469,Z1469⟩,⟨Z2239,(R (R Z6100 u64 64) u128 128),Z2239,Z2239⟩,⟨Z3098,Z7447,Z3098,Z3098⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z4646 u109 109),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u1 Z1663 1),(R Z5466 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6768,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3455,(R (R Z7822 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3799,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u86 Z1126 86) u118 118),(R Z4848 u78 78),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R Z1975 u118 118),(R Z5683 u109 109),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2743 117),(R Z7049 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4189,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1305,(R Z5227 u109 109),Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z5798,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R (R Z7264 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4390 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,Z5373,Z1499,Z1499⟩,⟨Z2269,(R (R Z6289 u64 64) u128 128),Z2269,Z2269⟩,⟨(R Z3180 u64 64),Z7578,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z890 u22 22) u50 50),Z4718,(R (R Z890 u22 22) u50 50),(R (R Z890 u22 22) u50 50)⟩,⟨(R u114 Z1752 114),(R Z5490 u91 91),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6829,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3551⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3840,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,(R Z4867 u78 78),Z1161,Z1161⟩,⟨Z2022,Z5721,Z2022,Z2022⟩,⟨(R u53 Z2818 53),Z7096,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4237,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,Z5270,Z1337,Z1337⟩,⟨Z2173,(R Z5822 u109 109),Z2173,Z2173⟩,⟨(R u121 (R u114 Z2980 114) 121),(R (R Z7319 u64 64) u128 128),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4520,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1553,(R Z5395 u109 109),Z1553,Z1553⟩,⟨Z2289,(R (R Z6565 u64 64) u128 128),Z2289,Z2289⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R Z969 u91 91),(R Z4779 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1817,Z5538,Z1817,Z1817⟩,⟨Z2613,(R Z6897 u46 46),Z2613,Z2613⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R (R Z4803 u78 78) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),Z5569,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2689 u50 50),Z6933,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z228,Z3882,Z228,Z228⟩,⟨(R u86 Z1211 86),(R Z4896 u78 78),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2058,Z5751,Z2058,Z2058⟩,⟨Z2882,Z7175,Z2882,Z2882⟩⟩,⟨⟨(R Z491 u78 78),Z4302,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1420 u32 32),Z5312,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2207 47),Z5865,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3052,(R Z7384 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4606,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u96 Z1638 96),(R Z5444 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z6733,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3413,(R (R Z7775 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4823 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1949 u46 46),Z5667,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2717,Z6992,Z2717,Z2717⟩⟩,⟨⟨Z330,(R Z4010 u78 78),Z330,Z330⟩,⟨(R u57 Z1250 57),Z5207,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2080,Z5773,Z2080,Z2080⟩,⟨(R u57 Z2927 57),Z7229,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4354 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1473,Z5353,Z1473,Z1473⟩,⟨Z2243,Z6184,Z2243,Z2243⟩,⟨Z3102,(R (R Z7460 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z784 u32 32),Z4663,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1698 65),(R Z5476 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u47 (R u15 Z2421 15) 47),(R (R Z6778 u64 64) u128 128),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3471,(R (R Z7836 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3823,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1134,(R Z4852 u78 78),Z1134,Z1134⟩,⟨(R u47 Z1982 47),Z5698,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2750 117),Z7058,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4194 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1313,Z5233,Z1313,Z1313⟩,⟨Z2140,Z5809,Z2140,Z2140⟩,⟨(R u57 Z2949 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z595,Z4408,Z595,Z595⟩,⟨Z1510,Z5378,Z1510,Z1510⟩,⟨Z2273,(R (R Z6345 u64 64) u128 128),Z2273,Z2273⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7596 u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u114 (R u86 Z903 86) 114),Z4729,(R u114 (R u86 Z903 86) 114),(R u114 (R u86 Z903 86) 114)⟩,⟨Z1771,(R Z5502 u91 91),Z1771,Z1771⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6844 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3569⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3859,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1166,(R Z4872 u78 78),Z1166,Z1166⟩,⟨(R Z2027 u111 111),(R Z5728 u109 109),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2822 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4244,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1343,Z5281,Z1343,Z1343⟩,⟨Z2177,(R Z5832 u109 109),Z2177,Z2177⟩,⟨(R u57 Z3001 57),Z7333,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z655,Z4540,Z655,Z655⟩,⟨(R u15 Z1567 15),Z5401,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2293,(R (R Z6597 u64 64) u128 128),Z2293,Z2293⟩,⟨Z3323,(R (R Z7704 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z978 4),(R Z4783 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),Z5544,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,Z6904,Z2639,Z2639⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R (R Z4808 u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),Z5582,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u114 Z2694 114),Z6940,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R Z251 u22 22),Z3963,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u96 Z1217 96),(R Z4901 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2064,Z5759,Z2064,Z2064⟩,⟨Z2904,Z7182,Z2904,Z2904⟩⟩,⟨⟨(R u15 Z512 15),Z4311,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1435,(R Z5318 u91 91),Z1435,Z1435⟩,⟨Z2223,Z5871,Z2223,Z2223⟩,⟨(R Z3074 u64 64),(R (R Z7397 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4619,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1646 96),(R Z5455 u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u47 Z2409 47),Z6740,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3420,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1108 86),(R Z4839 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1959,Z5671,Z1959,Z1959⟩,⟨(R u53 Z2724 53),(R Z7018 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4024 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R (R Z5214 u91 91) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z5786,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2931 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4362 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1479,Z5361,Z1479,Z1479⟩,⟨Z2252,(R (R Z6232 u64 64) u128 128),Z2252,Z2252⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z811,Z4693,Z811,Z811⟩,⟨Z1734,(R Z5480 u91 91),Z1734,Z1734⟩,⟨(R u47 Z2463 47),Z6788,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3505,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3829,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1150,(R Z4857 u78 78),Z1150,Z1150⟩,⟨(R u47 Z1995 47),Z5707,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2756 53),Z7071,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4206,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1320,Z5258,Z1320,Z1320⟩,⟨(R Z2158 u46 46),Z5813,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2956 57),Z7294,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z607,Z4416,Z607,Z607⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5386,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2278,(R (R Z6448 u64 64) u128 128),Z2278,Z2278⟩,⟨(R (R Z3208 u118 118) u128 128),(R (R Z7622 u64 64) u128 128),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨Z935,(R Z4768 u78 78),Z935,Z935⟩,⟨Z1797,(R Z5508 u91 91),Z1797,Z1797⟩,⟨(R u114 Z2601 114),(R (R Z6873 u64 64) u128 128),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3864,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1175,(R (R Z4876 u78 78) u109 109),Z1175,Z1175⟩,⟨Z2032,Z5733,Z2032,Z2032⟩,⟨(R u117 Z2836 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z447,(R Z4254 u91 91),Z447,Z447⟩,⟨Z1358,(R Z5290 u109 109),Z1358,Z1358⟩,⟨Z2183,(R Z5836 u109 109),Z2183,Z2183⟩,⟨(R u57 Z3011 57),Z7344,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z663,Z4549,Z663,Z663⟩,⟨Z1571,Z5413,Z1571,Z1571⟩,⟨Z2386,(R (R Z6669 u64 64) u128 128),Z2386,Z2386⟩,⟨Z3339,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z986 4),(R Z4789 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z5554,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2649,Z6908,Z2649,Z2649⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4812 u78 78) u91 91),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1907 117),Z5586,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2700,Z6961,Z2700,Z2700⟩⟩,⟨⟨(R Z276 u78 78),(R Z3987 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5194,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2070,(R Z5764 u109 109),Z2070,Z2070⟩,⟨(R (R Z2911 u118 118) u128 128),Z7192,(R (R Z2911 u118 118) u128 128),(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4326 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1444 u91 91),(R Z5323 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2235,Z6040,Z2235,Z2235⟩,⟨Z3088,Z7428,Z3088,Z3088⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4634 u109 109),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5461 u91 91),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u47 Z2413 47),Z6755,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3427,Z7806,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3789,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1116 86),(R Z4844 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1968,Z5676,Z1968,Z1968⟩,⟨(R u53 Z2731 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4040 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1294,(R Z5221 u91 91),Z1294,Z1294⟩,⟨(R u57 Z2102 57),(R Z5792 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),(R Z7253 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4378,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,Z5369,Z1495,Z1495⟩,⟨Z2264,Z6260,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7530 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4704,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 Z1744 114),(R (R Z5485 u91 91) u109 109),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2495,Z6809,Z2495,Z2495⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3833,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,(R Z4863 u78 78),Z1155,Z1155⟩,⟨Z2009,Z5713,Z2009,Z2009⟩,⟨(R u53 Z2808 53),(R Z7078 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4216,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,Z5265,Z1329,Z1329⟩,⟨Z2163,(R Z5818 u109 109),Z2163,Z2163⟩,⟨(R u121 Z2976 121),Z7301,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4493,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u86 Z1535 86),(R Z5390 u109 109),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2282,Z6508,Z2282,Z2282⟩,⟨Z3255,(R (R Z7651 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R Z964 u91 91),(R Z4774 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1813,Z5532,Z1813,Z1813⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u118 118),Z6885,(R (R u114 (R Z2608 u113 113) 114) u118 118),(R (R u114 (R Z2608 u113 113) 114) u118 118)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3874,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1179,(R (R Z4881 u78 78) u109 109),Z1179,Z1179⟩,⟨Z2042,Z5737,Z2042,Z2042⟩,⟨(R u117 Z2846 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z464,Z4270,Z464,Z464⟩,⟨Z1394,Z5295,Z1394,Z1394⟩,⟨Z2187,Z5846,Z2187,Z2187⟩,⟨(R u57 Z3015 57),Z7354,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4570,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 Z1583 96),(R Z5420 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2396 u78 78) u109 109),(R (R (R Z6697 u46 46) u64 64) u128 128),(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3353,Z7749,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z999 68),(R Z4794 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),(R Z5559 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2662 u113 113),Z6917,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3674,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),(R (R Z4799 u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),(R Z5565 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2672,Z6923,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z218 65),Z3879,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1207 u32 32),(R Z4887 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2054,Z5748,Z2054,Z2054⟩,⟨Z2878,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z487 u78 78),Z4296,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1415 u32 32),Z5309,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2194 47),Z5851,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z3037 121),(R (R Z7369 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4582,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u96 Z1634 96),(R Z5428 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u47 Z2402 47),Z6722,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3375,(R Z7764 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),(R (R Z4818 u78 78) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,Z5663,Z1937,Z1937⟩,⟨(R u114 Z2707 114),(R (R Z6981 u64 64) u128 128),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨Z323,(R Z3995 u78 78),Z323,Z323⟩,⟨(R u57 Z1239 57),Z5203,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2077,Z5770,Z2077,Z2077⟩,⟨(R u57 Z2921 57),Z7215,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4349 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1470,Z5336,Z1470,Z1470⟩,⟨(R Z2240 u111 111),Z6101,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3099 u128 128),Z7448,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z4648 u109 109),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u65 Z1689 65),(R Z5469 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u47 Z2418 47),Z6769,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3456,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3801,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z4849 u78 78),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R Z1976 u118 118),(R Z5685 u109 109),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u117 Z2744 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4190,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1310,Z5228,Z1310,Z1310⟩,⟨(R u121 Z2125 121),Z5799,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7274 u46 46),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4392 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,(R Z5374 u109 109),Z1500,Z1500⟩,⟨Z2270,(R (R Z6292 u64 64) u128 128),Z2270,Z2270⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7587 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u86 Z895 86),Z4720,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u114 Z1755 114),(R Z5491 u91 91),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z6838 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3841,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1162,(R (R Z4868 u78 78) u109 109),Z1162,Z1162⟩,⟨(R Z2024 u111 111),Z5723,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2819 53),Z7097,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4238,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,Z5273,Z1338,Z1338⟩,⟨Z2174,(R Z5828 u109 109),Z2174,Z2174⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7321,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4524 u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1564,(R Z5396 u109 109),Z1564,Z1564⟩,⟨Z2290,(R (R Z6567 u64 64) u128 128),Z2290,Z2290⟩,⟨(R Z3263 u111 111),Z7688,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z970,(R Z4780 u78 78),Z970,Z970⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨Z2623,(R (R Z6900 u64 64) u128 128),Z2623,Z2623⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R (R Z4804 u78 78) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),Z5570,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2690 u50 50),Z6934,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z243,Z3883,Z243,Z243⟩,⟨(R u86 Z1212 86),(R Z4897 u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2059,Z5752,Z2059,Z2059⟩,⟨(R Z2883 u64 64),Z7176,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z492 u78 78),Z4303,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u96 Z1431 96),(R Z5313 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2213,Z5867,Z2213,Z2213⟩,⟨Z3062,(R (R Z7387 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R u15 Z713 15),Z4608,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1640 96),(R Z5445 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u47 Z2406 47),Z6737,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3415,(R (R Z7781 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1103 86),(R Z4824 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1952,Z5668,Z1952,Z1952⟩,⟨(R u53 Z2721 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4016 u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1268 121),(R Z5208 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2081,Z5783,Z2081,Z2081⟩,⟨(R u57 Z2928 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4356 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1474,Z5354,Z1474,Z1474⟩,⟨Z2245,Z6188,Z2245,Z2245⟩,⟨(R Z3103 u128 128),(R Z7475 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z4664,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1700 65),(R Z5477 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6782,Z2454,Z2454⟩,⟨Z3489,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3826,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1135,(R Z4854 u78 78),Z1135,Z1135⟩,⟨Z1984,Z5701,Z1984,Z1984⟩,⟨(R u117 Z2751 117),Z7062,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4196 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1316,Z5234,Z1316,Z1316⟩,⟨Z2151,Z5810,Z2151,Z2151⟩,⟨(R u57 Z2950 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z599,Z4410,Z599,Z599⟩,⟨Z1519,Z5381,Z1519,Z1519⟩,⟨Z2274,(R (R Z6348 u64 64) u128 128),Z2274,Z2274⟩,⟨(R (R Z3205 u118 118) u128 128),(R Z7601 u46 46),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R u114 (R u86 Z908 86) 114),Z4730,(R u114 (R u86 Z908 86) 114),(R u114 (R u86 Z908 86) 114)⟩,⟨Z1782,(R Z5504 u91 91),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6847 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3860,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1167,(R Z4873 u78 78),Z1167,Z1167⟩,⟨(R Z2028 u111 111),(R Z5729 u109 109),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2833 117),Z7118,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4246,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1346,Z5284,Z1346,Z1346⟩,⟨Z2178,(R Z5833 u109 109),Z2178,Z2178⟩,⟨(R u57 Z3002 57),Z7334,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z657,Z4543,Z657,Z657⟩,⟨Z1568,Z5402,Z1568,Z1568⟩,⟨Z2294,(R (R Z6600 u64 64) u128 128),Z2294,Z2294⟩,⟨Z3331,(R (R Z7711 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4784 u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z5547,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2645,Z6905,Z2645,Z2645⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1039 53),(R (R Z4809 u78 78) u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1885 53),Z5583,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u114 Z2695 114),(R Z6942 u46 46),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R Z254 u22 22),(R Z3982 u78 78),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4902 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2065,Z5760,Z2065,Z2065⟩,⟨(R (R Z2906 u118 118) u128 128),(R Z7184 u46 46),(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨Z517,(R Z4314 u91 91),Z517,Z517⟩,⟨Z1436,(R (R Z5319 u91 91) u109 109),Z1436,Z1436⟩,⟨Z2224,Z5872,Z2224,Z2224⟩,⟨(R Z3075 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4620,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1649 96),(R (R Z5456 u91 91) u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z6744 u46 46),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3422,(R (R Z7796 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3784,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1110 86),(R Z4840 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1961,(R Z5672 u109 109),Z1961,Z1961⟩,⟨(R u53 Z2725 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4029 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R Z5215 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5788,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2933 121),Z7248,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4364 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1481,Z5362,Z1481,Z1481⟩,⟨Z2254,Z6236,Z2254,Z2254⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7488 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4698,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u50 50),(R (R Z5481 u91 91) u109 109),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2472,(R Z6789 u46 46),Z2472,Z2472⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3830,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1151,(R Z4858 u78 78),Z1151,Z1151⟩,⟨Z2000,(R Z5709 u109 109),Z2000,Z2000⟩,⟨(R u53 Z2761 53),Z7072,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4210,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1322,Z5259,Z1322,Z1322⟩,⟨(R Z2159 u46 46),Z5814,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2973 121),Z7296,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z609,Z4418,Z609,Z609⟩,⟨(R u96 Z1530 96),Z5387,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2279,Z6468,Z2279,Z2279⟩,⟨(R Z3209 u118 118),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z938,(R (R Z4769 u78 78) u91 91),Z938,Z938⟩,⟨Z1799,Z5522,Z1799,Z1799⟩,⟨(R u114 Z2602 114),(R (R Z6877 u64 64) u128 128),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3866,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,(R (R Z4878 u78 78) u109 109),Z1176,Z1176⟩,⟨Z2033,Z5734,Z2033,Z2033⟩,⟨(R u117 Z2843 117),Z7128,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z459,(R Z4256 u91 91),Z459,Z459⟩,⟨Z1363,(R Z5291 u109 109),Z1363,Z1363⟩,⟨Z2184,(R Z5837 u109 109),Z2184,Z2184⟩,⟨(R u57 Z3012 57),(R Z7349 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z664,Z4552,Z664,Z664⟩,⟨(R u15 Z1572 15),Z5414,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2388,(R (R Z6672 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3341,(R Z7737 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z987 4),(R Z4790 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),Z5555,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2659,Z6910,Z2659,Z2659⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3727,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4814 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1909 117),Z5653,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2701,Z6962,Z2701,Z2701⟩⟩,⟨⟨Z281,(R Z3988 u78 78),Z281,Z281⟩,⟨(R u86 Z1224 86),Z5198,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2071,(R Z5765 u109 109),Z2071,Z2071⟩,⟨(R u57 Z2914 57),Z7193,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4330 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1447,(R Z5326 u91 91),Z1447,Z1447⟩,⟨(R Z2236 u111 111),Z6044,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3092,(R (R Z7433 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z4638 u109 109),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5462 u91 91),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z6760 u46 46),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3428,Z7810,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3792,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1119 86),(R Z4845 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z1971 u118 118),Z5677,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u53 Z2732 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4044 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1299,Z5224,Z1299,Z1299⟩,⟨(R u121 Z2112 121),(R Z5793 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2938 121),(R (R Z7256 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4380,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,Z5370,Z1496,Z1496⟩,⟨Z2266,Z6272,Z2266,Z2266⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7538 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4705,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u114 Z1746 114),(R (R Z5486 u91 91) u109 109),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2498,(R (R Z6817 u64 64) u128 128),Z2498,Z2498⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3835,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1157,(R Z4864 u78 78),Z1157,Z1157⟩,⟨Z2010,Z5716,Z2010,Z2010⟩,⟨(R u53 Z2809 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4220,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1330,Z5266,Z1330,Z1330⟩,⟨Z2164,(R Z5819 u109 109),Z2164,Z2164⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7302,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4498,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5392 u109 109),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2284,(R (R Z6529 u64 64) u128 128),Z2284,Z2284⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7659 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z966,(R Z4775 u78 78),Z966,Z966⟩,⟨Z1814,(R Z5534 u109 109),Z1814,Z1814⟩,⟨(R (R u114 (R Z2609 u113 113) 114) u118 118),Z6886,(R (R u114 (R Z2609 u113 113) 114) u118 118),(R (R u114 (R Z2609 u113 113) 114) u118 118)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3875,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1180,(R (R Z4882 u78 78) u109 109),Z1180,Z1180⟩,⟨Z2044,Z5744,Z2044,Z2044⟩,⟨(R u117 Z2847 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z466,Z4274,Z466,Z466⟩,⟨Z1396,Z5296,Z1396,Z1396⟩,⟨Z2188,Z5847,Z2188,Z2188⟩,⟨(R u121 Z3026 121),Z7356,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4572,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1588 96),(R Z5422 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2397 u78 78) u109 109),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R Z2397 u78 78) u109 109),(R (R Z2397 u78 78) u109 109)⟩,⟨Z3355,(R Z7750 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4795 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),(R Z5561 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2663 u113 113),Z6918,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R (R Z4801 u78 78) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z5567,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2683,(R Z6928 u46 46),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z219 65),Z3880,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4888 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2055,Z5749,Z2055,Z2055⟩,⟨(R Z2880 u64 64),(R (R Z7172 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4298,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1418,Z5310,Z1418,Z1418⟩,⟨(R u47 Z2196 47),Z5852,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z3039 121),(R (R Z7376 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4590 u109 109),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1635 96),(R Z5429 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u47 Z2403 47),(R (R Z6730 u64 64) u128 128),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3376,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4819 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1945 u46 46),(R Z5664 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2709,Z6983,Z2709,Z2709⟩⟩,⟨⟨(R Z328 u79 79),(R Z3996 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),Z5205,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z5771,Z2078,Z2078⟩,⟨(R u57 Z2922 57),Z7217,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4350 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,Z5338,Z1471,Z1471⟩,⟨(R Z2241 u111 111),(R (R Z6168 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3100 u128 128),(R Z7449 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z758,Z4658,Z758,Z758⟩,⟨(R u65 Z1692 65),(R (R Z5473 u91 91) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6774,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3458,(R (R Z7832 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3806,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R (R u86 Z1128 86) u118 118),(R Z4850 u78 78),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨Z1977,(R Z5686 u109 109),Z1977,Z1977⟩,⟨(R u117 Z2745 117),Z7053,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4191,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1311,Z5231,Z1311,Z1311⟩,⟨(R Z2131 u109 109),Z5800,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2946,(R (R Z7277 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),Z4396,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1506,Z5375,Z1506,Z1506⟩,⟨Z2271,Z6328,Z2271,Z2271⟩,⟨(R (R Z3182 u46 46) u64 64),Z7588,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u114 (R u86 Z897 86) 114),Z4722,(R u114 (R u86 Z897 86) 114),(R u114 (R u86 Z897 86) 114)⟩,⟨Z1760,(R Z5492 u91 91),Z1760,Z1760⟩,⟨(R (R Z2505 u111 111) u128 128),Z6839,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3854,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1163,(R Z4869 u78 78),Z1163,Z1163⟩,⟨(R Z2025 u111 111),Z5724,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2820 53),Z7098,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4239,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,(R Z5277 u109 109),Z1339,Z1339⟩,⟨Z2175,(R Z5830 u109 109),Z2175,Z2175⟩,⟨(R u121 Z2982 121),Z7323,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z653,Z4533,Z653,Z653⟩,⟨(R u15 Z1565 15),Z5398,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2291,(R (R Z6568 u64 64) u128 128),Z2291,Z2291⟩,⟨Z3317,(R Z7693 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z973 4),(R Z4781 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z5541,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,Z6901,Z2634,Z2634⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1023,Z1023⟩,⟨Z1871,Z5571,Z1871,Z1871⟩,⟨Z2691,Z6935,Z2691,Z2691⟩⟩,⟨⟨(R Z249 u22 22),Z3884,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u96 Z1213 96),(R Z4899 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2060,(R Z5753 u109 109),Z2060,Z2060⟩,⟨Z2891,Z7178,Z2891,Z2891⟩⟩,⟨⟨Z493,Z4306,Z493,Z493⟩,⟨(R u96 Z1432 96),(R Z5316 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2217,Z5868,Z2217,Z2217⟩,⟨Z3072,(R (R Z7391 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4611,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u96 Z1643 96),(R (R Z5446 u91 91) u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u47 Z2407 47),Z6738,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3417,(R (R Z7786 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1105 86),(R Z4825 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1954,Z5669,Z1954,Z1954⟩,⟨(R u53 Z2722 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4020 u78 78) u109 109),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1270 121),(R Z5211 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2082,Z5784,Z2082,Z2082⟩,⟨(R u57 Z2929 57),Z7238,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4358 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1475,(R Z5355 u109 109),Z1475,Z1475⟩,⟨Z2248,Z6208,Z2248,Z2248⟩,⟨(R Z3104 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4670,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1706 u113 113),(R Z5478 u91 91),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u47 Z2459 47),Z6783,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3491,(R (R Z7842 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3827,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1137,(R Z4855 u78 78),Z1137,Z1137⟩,⟨(R u47 Z1986 47),Z5704,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u118 118),(R Z7064 u46 46),(R (R u117 (R Z2752 u113 113) 117) u118 118),(R (R u117 (R Z2752 u113 113) 117) u118 118)⟩⟩,⟨⟨(R u68 Z372 68),Z4198,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1317,Z5248,Z1317,Z1317⟩,⟨Z2152,Z5811,Z2152,Z2152⟩,⟨(R u57 Z2952 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z602 15),Z4412,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z5382 u109 109),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2275,Z6424,Z2275,Z2275⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R Z7604 u64 64) u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z917,Z4731,Z917,Z917⟩,⟨Z1787,(R Z5505 u91 91),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6855 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3861,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1169,(R Z4874 u78 78),Z1169,Z1169⟩,⟨(R Z2029 u111 111),(R Z5730 u109 109),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2834 117),Z7119,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z436,Z4248,Z436,Z436⟩,⟨Z1347,(R Z5285 u109 109),Z1347,Z1347⟩,⟨Z2180,(R Z5834 u109 109),Z2180,Z2180⟩,⟨(R u57 Z3003 57),(R (R Z7342 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z658,Z4544,Z658,Z658⟩,⟨(R u15 Z1569 15),Z5410,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2320 u46 46),(R (R Z6628 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3335,(R (R Z7722 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z982 4),(R Z4787 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),(R Z5551 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2646,Z6906,Z2646,Z2646⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1041 53),(R (R Z4810 u78 78) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1900 117),Z5584,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2697,(R (R Z6945 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u86 Z264 86),(R Z3984 u78 78),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u86 Z1221 86),(R Z4903 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2066,(R Z5761 u109 109),Z2066,Z2066⟩,⟨(R (R Z2907 u118 118) u128 128),(R (R Z7187 u64 64) u128 128),(R (R Z2907 u118 118) u128 128),(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨Z523,(R Z4316 u91 91),Z523,Z523⟩,⟨(R u96 Z1438 96),(R Z5320 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2225,(R (R Z6028 u64 64) u128 128),Z2225,Z2225⟩,⟨Z3086,Z7412,Z3086,Z3086⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z4629 u109 109),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u96 Z1653 96),(R Z5457 u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u47 (R u15 Z2411 15) 47),(R (R Z6747 u64 64) u128 128),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3424,(R Z7799 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3786,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1113 86),(R (R Z4841 u78 78) u109 109),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1963,Z5673,Z1963,Z1963⟩,⟨(R u53 Z2726 53),(R Z7023 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4032 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1282 u91 91),(R Z5218 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2095 57),(R Z5789 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2934 121),Z7250,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4366 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1487,Z5363,Z1487,Z1487⟩,⟨Z2256,Z6249,Z2256,Z2256⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7513,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4700,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u50 50),(R (R Z5483 u91 91) u109 109),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2491,(R (R Z6792 u64 64) u128 128),Z2491,Z2491⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3831,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1153,(R (R Z4860 u78 78) u109 109),Z1153,Z1153⟩,⟨Z2004,Z5710,Z2004,Z2004⟩,⟨Z2806,Z7073,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z379 68),Z4212,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1326,(R Z5260 u109 109),Z1326,Z1326⟩,⟨(R Z2161 u46 46),Z5815,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7297,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4420,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u86 Z1531 86),Z5388,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2280,(R (R Z6492 u64 64) u128 128),Z2280,Z2280⟩,⟨Z3211,(R (R Z7632 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z940,(R Z4770 u78 78),Z940,Z940⟩,⟨Z1805,Z5523,Z1805,Z1805⟩,⟨(R u114 Z2606 114),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3868,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1177,(R (R Z4879 u78 78) u109 109),Z1177,Z1177⟩,⟨Z2038,Z5735,Z2038,Z2038⟩,⟨(R u117 Z2844 117),Z7131,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z461,Z4258,Z461,Z461⟩,⟨Z1364,Z5293,Z1364,Z1364⟩,⟨Z2185,Z5844,Z2185,Z2185⟩,⟨(R u57 Z3013 57),(R (R Z7352 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z666,Z4564,Z666,Z666⟩,⟨(R u15 Z1573 15),Z5416,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2391,(R (R Z6685 u64 64) u128 128),Z2391,Z2391⟩,⟨Z3351,(R (R Z7740 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4791 u78 78) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),Z5557,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2660 u113 113),(R Z6913 u46 46),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4815 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1913 117),Z5654,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u114 Z2703 114),(R (R Z6970 u64 64) u128 128),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z3990 u78 78) u91 91),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1226 96),Z5199,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2072,(R Z5766 u109 109),Z2072,Z2072⟩,⟨(R u57 Z2917 57),(R Z7198 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4334 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1450,Z5329,Z1450,Z1450⟩,⟨(R Z2237 u111 111),Z6052,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3093,(R (R Z7443 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z722 15),(R Z4642 u109 109),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5463 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u47 Z2415 47),(R (R Z6763 u64 64) u128 128),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3451,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3793,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u86 Z1124 86) u118 118),(R Z4846 u78 78),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R Z1973 u118 118),Z5678,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u53 Z2735 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4046 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1300,Z5225,Z1300,Z1300⟩,⟨(R u121 Z2117 121),(R Z5794 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2940 121),Z7260,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4382,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1497,Z5371,Z1497,Z1497⟩,⟨Z2267,Z6276,Z2267,Z2267⟩,⟨Z3158,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z864,Z4714,Z864,Z864⟩,⟨Z1749,(R (R Z5487 u91 91) u109 109),Z1749,Z1749⟩,⟨(R (R Z2501 u111 111) u128 128),Z6820,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3837,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,(R Z4865 u78 78),Z1158,Z1158⟩,⟨Z2013,(R Z5717 u109 109),Z2013,Z2013⟩,⟨(R u53 Z2810 53),Z7086,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4222 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1335,Z5267,Z1335,Z1335⟩,⟨Z2166,(R Z5820 u109 109),Z2166,Z2166⟩,⟨(R u121 Z2978 121),(R Z7303 u46 46),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4509,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1539 96),(R Z5393 u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2285,(R (R Z6532 u64 64) u128 128),Z2285,Z2285⟩,⟨(R Z3259 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4776 u78 78) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1815,Z5535,Z1815,Z1815⟩,⟨(R u114 (R Z2610 u113 113) 114),Z6888,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3876,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,(R Z4884 u78 78),Z1182,Z1182⟩,⟨Z2046,Z5745,Z2046,Z2046⟩,⟨(R u117 Z2848 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z470,Z4275,Z470,Z470⟩,⟨Z1398,Z5297,Z1398,Z1398⟩,⟨Z2189,Z5848,Z2189,Z2189⟩,⟨(R u121 Z3027 121),Z7357,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4574,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1594,(R (R Z5423 u91 91) u109 109),Z1594,Z1594⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6712 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3357,(R (R Z7753 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4796 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),(R Z5562 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2665 u113 113),Z6919,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29688 ok29688)
