import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s28943 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 8321925125) (lf 990893079266000952) (lf 548869)) (node (lf 1351139265060642852) (lf 1144034160575987756) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 122610245066907) (lf 9372026973210245202010) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089211) (lf 990896381156360206) (lf 2089211) (lf 2089211))) (node (node (lf 1384601) (lf 1144026464598868044) (lf 1384601) (lf 1384601)) (node (lf 1116994424628641944) (lf 1080990361923141684) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 9003074085041039229092) (lf 1022407285433204758) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408175) (lf 8117261029244364079126) (lf 3408175) (lf 3408175))) (node (node (lf 14161207443) (lf 1080981565829988359) (lf 14161207443) (lf 14161207443)) (node (lf 1663051) (lf 1035940071326990412) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 124806918504504) (lf 1663147) (lf 1663147)) (node (lf 3391835) (lf 7674638252865355120666) (lf 3391835) (lf 3391835))) (node (node (lf 6375530511) (lf 1144046255204073479) (lf 6375530511) (lf 6375530511)) (node (lf 5839167571) (lf 1144040757645852750) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 666610812324053006) (lf 2007251) (lf 2007251)) (node (lf 3244417) (lf 6789149506826970382372) (lf 3244417) (lf 3244417)))) (node (node (node (lf 1597575) (lf 963870384875814966) (lf 8560226107782356140102) (lf 1597575)) (node (lf 16174686377) (lf 963870381587218484) (lf 16174686377) (lf 16174686377)) (node (lf 1810651) (lf 9372063008604333998182) (lf 1810651) (lf 1810651)) (node (lf 8389599345) (lf 8560289127390813863950) (lf 8389599345) (lf 8389599345))) (node (node (lf 7453250302387237781643) (lf 131950321729614) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 14161584323) (lf 8855355989767643299894) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 1022431474957811738) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506487) (lf 6494001593950499291158) (lf 3506487) (lf 3506487))) (node (node (lf 84023517546404981246148614) (lf 1080983764853276677) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 51132458688525) (lf 8855401037858544992332) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 1044959921408114758) (lf 1957999) (lf 1957999)) (node (lf 3359079) (lf 828752495148040224) (lf 3359079) (lf 3359079))) (node (node (lf 55528894341157) (lf 125351036878892) (lf 55528894341157) (lf 55528894341157)) (node (lf 51133264076869) (lf 9150566961834990714964) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121131061) (lf 675618015336906766) (lf 8121131061) (lf 8121131061)) (node (lf 9060335660) (lf 990896382632755236) (lf 9060335660) (lf 9060335660)))) (node (node (node (lf 1105927) (lf 1116992772206690358) (lf 1105927) (lf 1105927)) (node (lf 11363716796102272647188) (lf 1144026463994478644) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8523604055) (lf 1022424876948422668) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 855774099086278676) (lf 3293449) (lf 3293449))) (node (node (lf 79174434898054) (lf 981901276059746388) (lf 79174434898054) (lf 79174434898054)) (node (lf 8412670170696942895236) (lf 954863184882860086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404841) (lf 1022413883442593828) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342661) (lf 8560117995003019984918) (lf 3342661) (lf 3342661))) (node (node (lf 3825475609) (lf 1035953267681312868) (lf 3825475609) (lf 3825475609)) (node (lf 121509793800333) (lf 1035940072803582028) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210993) (lf 8117206980551277395980) (lf 7584210993) (lf 7584210993)) (node (lf 3285391) (lf 1044931877552914464) (lf 3285391) (lf 3285391))) (node (node (lf 127005875314855) (lf 963882476215304236) (lf 127005875314855) (lf 127005875314855)) (node (lf 65427317923927) (lf 9372062998708729348180) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523800679) (lf 828740400520101902) (lf 8523800679) (lf 8523800679)) (node (lf 136348368306220) (lf 104464745431078) (lf 136348368306220) (lf 136348368306220)))) (node (node (node (lf 598033) (lf 981896878013235276) (lf 598033) (lf 598033)) (node (lf 9076626847213796245654) (lf 1035945568885194804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 843875) (lf 1022424877082640398) (lf 843875) (lf 843875)) (node (lf 3522847) (lf 1044939577087557652) (lf 3522847) (lf 3522847))) (node (node (lf 11879456911) (lf 116556554731527) (lf 11879456911) (lf 11879456911)) (node (lf 4899528773) (lf 9150611981338590085174) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 124805710544934) (lf 893003) (lf 893003)) (node (lf 3424597) (lf 1044917583902081046) (lf 3424597) (lf 3424597))) (node (node (lf 14832328853) (lf 1117019159478976517) (lf 14832328853) (lf 14832328853)) (node (lf 100949364644900102929465358) (lf 1080981565829988430) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1085498367650955440) (lf 76971719786508) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 3219847) (lf 107758045659168) (lf 3219847) (lf 3219847))) (node (node (lf 7046832169) (lf 1026937269984591916) (lf 7046832169) (lf 7046832169)) (node (lf 9076798001593970114710) (lf 1080981566635507798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 855775198195269646) (lf 2039929) (lf 2039929)) (node (lf 116557158711348) (lf 8560181059691454447664) (lf 116557158711348) (lf 116557158711348))))) (node (node (node (node (lf 155659) (lf 139646903238708) (lf 936857586895552582) (lf 155659)) (node (lf 3288653839) (lf 125352647884844) (lf 3288653839) (lf 3288653839)) (node (lf 9224371956933029609626) (lf 9150621013826612281444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1711436585663037532) (lf 7674728318260832927758) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1138699) (lf 117656670355534) (lf 1138699) (lf 1138699)) (node (lf 21072592922) (lf 1117024657037197364) (lf 21072592922) (lf 21072592922)) (node (lf 1892455) (lf 1022424877619511318) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 828744798566613014) (lf 3211569) (lf 3211569))) (node (node (lf 46732801155093) (lf 117656066375685) (lf 46732801155093) (lf 46732801155093)) (node (lf 6107553867) (lf 1144026463994495052) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 114361960783952) (lf 8389533805) (lf 8389533805)) (node (lf 3539291) (lf 828746999737548826) (lf 3539291) (lf 3539291))) (node (node (lf 1288081172219478030) (lf 136347764326407) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 6107586579) (lf 136347764326478) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 7674512145478718750734) (lf 2023635) (lf 2023635)) (node (lf 100064618266629) (lf 8117315080136474017828) (lf 100064618266629) (lf 100064618266629)))) (node (node (node (lf 1335443) (lf 1026920777309929477) (lf 1044956066809086040) (lf 1335443)) (node (lf 3691421747) (lf 1080963973643681844) (lf 3691421747) (lf 3691421747)) (node (lf 14832804045) (lf 1144046255204171888) (lf 14832804045) (lf 14832804045)) (node (lf 211114555015280) (lf 7305586274501646270484) (lf 211114555015280) (lf 211114555015280))) (node (node (lf 9887797121270128132100) (lf 136348502523982) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1613893) (lf 954863182198456374) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 124805710135328) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277113) (lf 8560036930209727168534) (lf 3277113) (lf 3277113))) (node (node (lf 963853893275631750) (lf 1117012562409111557) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 51132458639373) (lf 8412697194487219961932) (lf 51132458639373) (lf 51132458639373)) (node (lf 925807) (lf 138003473989720) (lf 925807) (lf 925807)) (node (lf 3506535) (lf 999889283538255904) (lf 3506535) (lf 3506535))) (node (node (lf 92370051022980) (lf 918834384642424876) (lf 92370051022980) (lf 92370051022980)) (node (lf 102762974726248130400632900) (lf 8855464092651374805076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564565) (lf 693632410088325134) (lf 7852564565) (lf 7852564565)) (node (lf 117656804573228) (lf 8560181053094384680996) (lf 117656804573228) (lf 117656804573228)))) (node (node (node (lf 581639) (lf 1144014369366392837) (lf 581639) (lf 581639)) (node (lf 11437512781245968695318) (lf 136347495546932) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 17114587351) (lf 1044959917515800588) (lf 17114587351) (lf 17114587351)) (node (lf 3260685) (lf 8117315071340380995604) (lf 3260685) (lf 3260685))) (node (node (lf 1187857) (lf 1035944469373550597) (lf 1187857) (lf 1187857)) (node (lf 56630151028807) (lf 8855401025763917086774) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789388457) (lf 1022424878559035428) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457357) (lf 104463671689238) (lf 3457357) (lf 3457357))) (node (node (lf 12416393367) (lf 1117018059967332357) (lf 12416393367) (lf 12416393367)) (node (lf 8707854109071898132620) (lf 9372026965513663807564) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111225344864161882050265136) (lf 7231790286609372577804) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3457393) (lf 936849882931986464) (lf 3457393) (lf 3457393))) (node (node (lf 8486322021408760414342) (lf 1144026463994478636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 103367511432038939215151174) (lf 9150566962934502342742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 936826793187606542) (lf 7986798647) (lf 7986798647)) (node (lf 9060712492) (lf 1044926379995103270) (lf 9060712492) (lf 9060712492)))) (node (node (node (lf 1106053) (lf 1035940073407561804) (lf 1106053) (lf 1106053)) (node (lf 31339772813353) (lf 1144031961552699444) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892579) (lf 1044959917650018318) (lf 1892579) (lf 1892579)) (node (lf 3277089) (lf 8560181044298291658772) (lf 3277089) (lf 3277089))) (node (node (lf 14027202705) (lf 1144030862041055239) (lf 14027202705) (lf 14027202705)) (node (lf 5436416069) (lf 9150620988537844842550) (lf 5436416069) (lf 5436416069)) (node (lf 1630363545496207434) (lf 1022418282294476848) (lf 1630363545496207434) (lf 1630363545496207434)) (node (lf 3408215) (lf 792718200034033690) (lf 3408215) (lf 3408215))) (node (node (lf 1810581) (lf 126452763689062) (lf 1810581) (lf 1810581)) (node (lf 62127843434573) (lf 1026940568519524430) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 855774098549407756) (lf 958547) (lf 958547)) (node (lf 3441021) (lf 108857557303328) (lf 3441021) (lf 3441021))) (node (node (lf 12416524455) (lf 981902372551442476) (lf 12416524455) (lf 12416524455)) (node (lf 12691760790363645214744) (lf 1144031961553010774) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8121032793) (lf 8117360104038119899150) (lf 8121032793) (lf 8121032793)) (node (lf 119852807651333) (lf 1044931877553242160) (lf 119852807651333) (lf 119852807651333))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918834388602028086) (lf 1044949475510779984) (lf 77978150488493595035746308)) (node (lf 1360147563826954254) (lf 1144040757645852716) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 51133398294605) (lf 9372026978707803340900) (lf 51133398294605) (lf 51133398294605)) (node (lf 140203773386943) (lf 8117459183229922230286) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10403029131) (lf 119855827861582) (lf 10403029131) (lf 10403029131)) (node (lf 1564857) (lf 1144050653250650164) (lf 1564857) (lf 1564857)) (node (lf 108203214782563297027211302) (lf 990874388038123542) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391797) (lf 936831191234117654) (lf 3391797) (lf 3391797))) (node (node (lf 10182981059645284720644) (lf 1144031961552699397) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 13758980235) (lf 8486457149184428113996) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 127558584090728) (lf 7315693645) (lf 7315693645)) (node (lf 3318163) (lf 999903581216423962) (lf 3318163) (lf 3318163))) (node (node (lf 11476967587) (lf 1144050653854679160) (lf 11476967587) (lf 11476967587)) (node (lf 14698602707) (lf 8486466160781729382484) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 675618011578810382) (lf 1859795) (lf 1859795)) (node (lf 9060712453) (lf 8560081973902582349860) (lf 9060712453) (lf 9060712453)))) (node (node (node (lf 106501) (lf 1035927978913873974) (lf 106501) (lf 106501)) (node (lf 12282388627) (lf 112155421147188) (lf 12282388627) (lf 12282388627)) (node (lf 52232909938767) (lf 1022398488668962828) (lf 52232909938767) (lf 52232909938767)) (node (lf 3482023) (lf 828743699054985236) (lf 3482023) (lf 3482023))) (node (node (lf 918813498284261508) (lf 139646433083397) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 55531042086981) (lf 1080963973643878454) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227497) (lf 124807723647008) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440955) (lf 8117360108436166410262) (lf 3440955) (lf 3440955))) (node (node (lf 1253401) (lf 119855089664005) (lf 1253401) (lf 1253401)) (node (lf 100344237589254090412032012) (lf 981896877275037772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735119) (lf 1044959922884509788) (lf 8523735119) (lf 8523735119)) (node (lf 3309929) (lf 91265370996768) (lf 3309929) (lf 3309929))) (node (node (lf 125355601207428) (lf 981884780365135916) (lf 125355601207428) (lf 125355601207428)) (node (lf 134704470204565) (lf 8855473099850629562452) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114389) (lf 855768601125404686) (lf 16712114389) (lf 16712114389)) (node (lf 125353251864620) (lf 7674638259462424887334) (lf 125353251864620) (lf 125353251864620)))) (node (node (node (lf 1630343) (lf 112159112151116) (lf 1630343) (lf 1630343)) (node (lf 105015777091735) (lf 981901273039798324) (lf 105015777091735) (lf 105015777091735)) (node (lf 14899970256) (lf 78071969611790) (lf 14899970256) (lf 14899970256)) (node (lf 3195157) (lf 855785094202720276) (lf 3195157) (lf 3195157))) (node (node (lf 5435957263) (lf 1080980467727859796) (lf 5435957263) (lf 5435957263)) (node (lf 98530627489893313900199942) (lf 8412697182392592056374) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803241) (lf 1022438072698765348) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440975) (lf 8117450180428713984022) (lf 3440975) (lf 3440975))) (node (node (lf 221203) (lf 125353252061284) (lf 221203) (lf 221203)) (node (lf 44535523139599) (lf 963886874261880910) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057856721) (lf 675616915825278988) (lf 132507057856721) (lf 132507057856721)) (node (lf 3424627) (lf 107764890763296) (lf 3424627) (lf 3424627))) (node (node (lf 2751782949) (lf 125351037091884) (lf 2751782949) (lf 2751782949)) (node (lf 122609976631447) (lf 8855464093750886432854) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130775) (lf 1044913185855111182) (lf 16712130775) (lf 16712130775)) (node (lf 139647037456428) (lf 8191183127821809025072) (lf 139647037456428) (lf 139647037456428)))) (node (node (node (lf 1646727) (lf 1117004866700378188) (lf 1646727) (lf 1646727)) (node (lf 11511308765289616048152) (lf 1117012562409111604) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 57731139018789) (lf 124807321649172) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 6125012669280108625942) (lf 3162407) (lf 3162407))) (node (node (lf 1812111379) (lf 1026938369496236037) (lf 1812111379) (lf 1812111379)) (node (lf 7047094345) (lf 1080963974449463350) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 1022431476434206768) (lf 1941707) (lf 1941707)) (node (lf 3539287) (lf 891797393312579610) (lf 3539287) (lf 3539287))) (node (node (lf 2214813711) (lf 1144040758250029158) (lf 2214813711) (lf 2214813711)) (node (lf 14027432137) (lf 119855089664078) (lf 14027432137) (lf 14027432137)) (node (lf 974899) (lf 7674638245168773726220) (lf 974899) (lf 974899)) (node (lf 3359103) (lf 114355115524128) (lf 3359103) (lf 3359103))) (node (node (lf 15637749925) (lf 1117010363385823276) (lf 15637749925) (lf 15637749925)) (node (lf 1794139) (lf 1026940570130219098) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 7305739393590442262542) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (node (lf 126450682724357) (lf 1044939579503476792) (lf 126450682724357) (lf 126450682724357))))) (node (node (node (node (lf 1597573) (lf 954863182198259717) (lf 8117459212916736180292) (lf 1597573)) (node (lf 7583703085) (lf 139646433460268) (lf 7583703085) (lf 7583703085)) (node (lf 1567303803656110156) (lf 9150666050922397696102) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 1148555359906676926) (lf 990869989521817614) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11476787339) (lf 126450682937349) (lf 11476787339) (lf 11476787339)) (node (lf 12752191664) (lf 7896125297933001785398) (lf 12752191664) (lf 12752191664)) (node (lf 8781695141208057757862) (lf 1022413882771505178) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359031) (lf 1044917583901622294) (lf 3359031) (lf 3359031))) (node (node (lf 1237015) (lf 1026940570734198874) (lf 1237015) (lf 1237015)) (node (lf 1679437) (lf 9371900864724097204300) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1022438074846249028) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 1044919782925336602) (lf 3424613) (lf 3424613))) (node (node (lf 8338730055520019054755) (lf 139647037456508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698569875) (lf 9371909876321398472788) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 855766402102116366) (lf 2007157) (lf 2007157)) (node (lf 100064484048940) (lf 882809991575666724) (lf 100064484048940) (lf 100064484048940)))) (node (node (node (lf 1155205) (lf 1080963975187660854) (lf 1155205) (lf 1155205)) (node (lf 64324987297813) (lf 1035940071326974004) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376087631) (lf 1022407284762116108) (lf 6376087631) (lf 6376087631)) (node (lf 3178761) (lf 990873288056242196) (lf 3178761) (lf 3178761))) (node (node (lf 5301739535) (lf 963886877550231636) (lf 5301739535) (lf 5301739535)) (node (lf 125908377215173) (lf 7896161326730020814902) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789404901) (lf 124809334456352) (lf 132506789404901) (lf 132506789404901)) (node (lf 3350935) (lf 7305739397988488773654) (lf 3350935) (lf 3350935))) (node (node (lf 5972893719) (lf 1144034161046044762) (lf 5972893719) (lf 5972893719)) (node (lf 114912724082829) (lf 1026932873548824652) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734831) (lf 6493893502061884063756) (lf 17114734831) (lf 17114734831)) (node (lf 3441003) (lf 936845484885409824) (lf 3441003) (lf 3441003))) (node (node (lf 56628540153895) (lf 1116992771199516716) (lf 56628540153895) (lf 56628540153895)) (node (lf 1098995421161226388) (lf 9150666041026793046100) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523817079) (lf 8117261024846317568014) (lf 8523817079) (lf 8523817079)) (node (lf 126452897726508) (lf 8191183122324250886182) (lf 126452897726508) (lf 126452897726508)))) (node (node (node (lf 335877) (lf 954875280248963148) (lf 335877) (lf 335877)) (node (lf 105015642742935) (lf 1117009263874179124) (lf 105015642742935) (lf 105015642742935)) (node (lf 1818832) (lf 1022413881966198798) (lf 1818832) (lf 1818832)) (node (lf 3162391) (lf 8560117993903508357140) (lf 3162391) (lf 3162391))) (node (node (lf 3288604689) (lf 1117009263874179079) (lf 3288604689) (lf 3288604689)) (node (lf 8486466154191170060422) (lf 981884782647132214) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 138001461329958) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244369) (lf 8560181045397803286550) (lf 3244369) (lf 3244369))) (node (node (lf 14698111115) (lf 1144039658738401380) (lf 14698111115) (lf 14698111115)) (node (lf 52232238784527) (lf 116556554731598) (lf 52232238784527) (lf 52232238784527)) (node (lf 1085498367919587536) (lf 792710503452639244) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3252619) (lf 120959030493216) (lf 3252619) (lf 3252619))) (node (node (lf 3288670245) (lf 8322138156) (lf 3288670245) (lf 3288670245)) (node (lf 999917328870719638) (lf 8855473100950141190230) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783927) (lf 738668410120208398) (lf 17114783927) (lf 17114783927)) (node (lf 5234917381) (lf 8117450194722365145136) (lf 5234917381) (lf 5234917381)))) (node (node (node (lf 1646725) (lf 112159246745676) (lf 1646725) (lf 1646725)) (node (lf 136901614297257) (lf 1080989262411497524) (lf 136901614297257) (lf 136901614297257)) (node (lf 134705812644005) (lf 1022438071625023508) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440941) (lf 7231817313704694988822) (lf 3440941) (lf 3440941))) (node (node (lf 10403094675) (lf 1035945570965700694) (lf 10403094675) (lf 10403094675)) (node (lf 15638012103) (lf 1144014369366966326) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 124807321944120) (lf 1958091) (lf 1958091)) (node (lf 3277145) (lf 1044919782924877850) (lf 3277145) (lf 3277145))) (node (node (lf 6375612431) (lf 131950321827952) (lf 6375612431) (lf 6375612431)) (node (lf 16174948553) (lf 1144039658134208590) (lf 16174948553) (lf 16174948553)) (node (lf 13651122103079349665842) (lf 8560117989505461846028) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3473791) (lf 127550328864800) (lf 3473791) (lf 3473791))) (node (node (lf 8560118009301034123428) (lf 1035947767908483116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12765570287955624935450) (lf 1035947769384976474) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 136905708437688) (lf 882809990099271694) (lf 136905708437688) (lf 136905708437688)) (node (lf 131950321729588) (lf 8117459206319666413624) (lf 131950321729588) (lf 131950321729588)))))) (node (node (node (node (node (lf 90119) (lf 8926494772) (lf 8560280143281303289912) (lf 90119)) (node (lf 11068532859376786243596) (lf 1035953265466703916) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 122610245001371) (lf 1117012562677792858) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056411) (lf 999903580411117582) (lf 2056411) (lf 2056411))) (node (node (lf 1646745) (lf 116557158711374) (lf 1646745) (lf 1646745)) (node (lf 2572338) (lf 1117019159478976564) (lf 2572338) (lf 2572338)) (node (lf 8707908163813707907236) (lf 1022408384944848918) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440943) (lf 8191048005539336503318) (lf 3440943) (lf 3440943))) (node (node (lf 14161240211) (lf 1080981567373705302) (lf 14161240211) (lf 14161240211)) (node (lf 5302231115) (lf 1080976068271784012) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023323630321834) (lf 1130524465097834552) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3440987) (lf 8191147086930162090010) (lf 3440987) (lf 3440987))) (node (node (lf 1288081172622163990) (lf 1144046255808168048) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 6107603027) (lf 1117024657037197390) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 6051198666989325418510) (lf 2007219) (lf 2007219)) (node (lf 3309953) (lf 855775199671664676) (lf 3309953) (lf 3309953)))) (node (node (node (lf 1204363) (lf 981884780365135877) (lf 990900775847395398) (lf 1204363)) (node (lf 16174686353) (lf 981884780365135924) (lf 16174686353) (lf 16174686353)) (node (lf 121510733455565) (lf 1144040757646032998) (lf 121510733455565) (lf 121510733455565)) (node (lf 211114689265784) (lf 675621310113693716) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 42334217707533) (lf 131950455947342) (lf 42334217707533) (lf 42334217707533)) (node (lf 13624729795) (lf 9150503894947532996662) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 124804905238554) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522871) (lf 6789149499130388987926) (lf 3522871) (lf 3522871))) (node (node (lf 118209782161559) (lf 1080983766262743130) (lf 118209782161559) (lf 118209782161559)) (node (lf 51132727140421) (lf 9150548943038434689100) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 124808529117264) (lf 7584211047) (lf 7584211047)) (node (lf 3408231) (lf 104464610787360) (lf 3408231) (lf 3408231))) (node (node (lf 88253503491431971867082756) (lf 131948911951916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51133264076821) (lf 981901275321548884) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566565) (lf 8117243010447808053262) (lf 8389566565) (lf 8389566565)) (node (lf 116553870049285) (lf 1044939578161299492) (lf 116553870049285) (lf 116553870049285)))) (node (node (node (lf 122887) (lf 100063880069125) (lf 122887) (lf 122887)) (node (lf 1499191) (lf 116553870327860) (lf 1499191) (lf 1499191)) (node (lf 8523604047) (lf 1022425976460066828) (lf 8523604047) (lf 8523604047)) (node (lf 3326217) (lf 7231862348601457147924) (lf 3326217) (lf 3326217))) (node (node (lf 79174434898054) (lf 1026937269984591877) (lf 79174434898054) (lf 79174434898054)) (node (lf 8412670172895966150788) (lf 9371900852629469298742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915977) (lf 1022418281489170468) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162439) (lf 882809990636142614) (lf 3162439) (lf 3162439))) (node (node (lf 5972959257) (lf 1080989262411497477) (lf 5972959257) (lf 5972959257)) (node (lf 8707854109071898132676) (lf 9371981929517390020684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584161873) (lf 8190993956846249820172) (lf 7584161873) (lf 7584161873)) (node (lf 3375473) (lf 104465953128480) (lf 3375473) (lf 3375473))) (node (node (lf 127005875298467) (lf 981896874993221676) (lf 127005875298467) (lf 127005875298467)) (node (lf 48934106488855) (lf 1144030862041382996) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 104463134359566) (lf 8523800663) (lf 8523800663)) (node (lf 136348502523948) (lf 990896382766972966) (lf 136348502523948) (lf 136348502523948)))) (node (node (node (lf 335897) (lf 1026932874152804428) (lf 335897) (lf 335897)) (node (lf 9076653869361651826838) (lf 1080981565829988404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 811075) (lf 1022425976594284558) (lf 811075) (lf 811075)) (node (lf 3178785) (lf 8117450179329202356244) (lf 3178785) (lf 3178785))) (node (node (lf 14026940559) (lf 116557293256788) (lf 14026940559) (lf 14026940559)) (node (lf 5436416071) (lf 1026920778920919094) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 1022438072832983078) (lf 909411) (lf 909411)) (node (lf 3473749) (lf 8191345243114743496726) (lf 3473749) (lf 3473749))) (node (node (lf 1269901) (lf 1117019160351539302) (lf 1269901) (lf 1269901)) (node (lf 100949364644900102929432590) (lf 1117010363385823310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1085497268139327664) (lf 990868890009731084) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 3375485) (lf 990899676335603744) (lf 3375485) (lf 3375485))) (node (node (lf 7046897705) (lf 1117009263874179116) (lf 7046897705) (lf 7046897705)) (node (lf 48934106603593) (lf 9372026971011221946454) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147481) (lf 855780695753490446) (lf 8121147481) (lf 8121147481)) (node (lf 116553870114823) (lf 8560226095687728234544) (lf 116553870114823) (lf 116553870114823))))) (node (node (node (node (lf 548875) (lf 139646432870407) (lf 999907981678854214) (lf 548875)) (node (lf 166029477330958) (lf 1144039658134208556) (lf 166029477330958) (lf 166029477330958)) (node (lf 9224362949183415074970) (lf 1035953266943115364) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089087) (lf 8191237152325639897102) (lf 2089087) (lf 2089087))) (node (node (lf 1006739467) (lf 117656804573262) (lf 1006739467) (lf 1006739467)) (node (lf 21072592922) (lf 131949717749812) (lf 21072592922) (lf 21072592922)) (node (lf 57731273252903) (lf 1022425977131155478) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260721) (lf 104463671230486) (lf 3260721) (lf 3260721))) (node (node (lf 10182836929063844724740) (lf 117656670666838) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 5302214667) (lf 7896161338824648720460) (lf 5302214667) (lf 5302214667)) (node (lf 7584194637) (lf 15235268696) (lf 7584194637) (lf 7584194637)) (node (lf 3244381) (lf 8117396139432208695322) (lf 3244381) (lf 3244381))) (node (node (lf 158331889188880) (lf 136348502556792) (lf 158331889188880) (lf 158331889188880)) (node (lf 14430150867) (lf 1144050653250650190) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 8117234003248553295886) (lf 2023603) (lf 2023603)) (node (lf 9060335621) (lf 8560036937906308562980) (lf 9060335621) (lf 9060335621)))) (node (node (node (lf 1597587) (lf 1026920779524898870) (lf 1597587) (lf 1597587)) (node (lf 434227) (lf 1116992771199516724) (lf 434227) (lf 434227)) (node (lf 1810645) (lf 1144050653250683000) (lf 1810645) (lf 1810645)) (node (lf 3227907) (lf 675621313871790100) (lf 3227907) (lf 3227907))) (node (node (lf 9887797121270329483268) (lf 8322138117) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 46734412161093) (lf 963870381587415094) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755017) (lf 124806381305888) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309881) (lf 855780696290361366) (lf 3309881) (lf 3309881))) (node (node (lf 7896026202252887867526) (lf 1117012563281772634) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 59928551661581) (lf 8486484170782192386124) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735143) (lf 122052435230808) (lf 8523735143) (lf 8523735143)) (node (lf 3539303) (lf 828753594659684384) (lf 3539303) (lf 3539303))) (node (node (lf 1026913085091496068) (lf 100060793061420) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 102762974726246480931749908) (lf 9150611997831264501844) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852564533) (lf 6125012664882062114830) (lf 7852564533) (lf 7852564533)) (node (lf 119855693643820) (lf 8117504231320823922724) (lf 119855693643820) (lf 119855693643820)))) (node (node (node (lf 1171591) (lf 1144014369836744758) (lf 1171591) (lf 1171591)) (node (lf 11437512781245968597014) (lf 8322138164) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 140202699612375) (lf 675618016075104270) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293453) (lf 792714904183635988) (lf 3293453) (lf 3293453))) (node (node (lf 1140973581) (lf 1035944471454072916) (lf 1140973581) (lf 1140973581)) (node (lf 56630687899719) (lf 9150548930943806783542) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899593) (lf 1022425978070679588) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490125) (lf 990896381693231126) (lf 3490125) (lf 3490125))) (node (node (lf 12416393365) (lf 1117018060839911524) (lf 12416393365) (lf 12416393365)) (node (lf 8707854107422429315212) (lf 1117004866096398412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192074449) (lf 6051207673089068548108) (lf 132507192074449) (lf 132507192074449)) (node (lf 3482023) (lf 101160975794208) (lf 3482023) (lf 3482023))) (node (node (lf 1035927981128999046) (lf 116553870327852) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 103367511432038939215151126) (lf 981902374833176662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 78071231414286) (lf 7986667575) (lf 7986667575)) (node (lf 139646432804869) (lf 7674674293757002055728) (lf 139646432804869) (lf 139646432804869)))) (node (node (node (lf 1187975) (lf 1035940073541779532) (lf 1187975) (lf 1187975)) (node (lf 66524279136309) (lf 1026940568519524404) (lf 66524279136309) (lf 66524279136309)) (node (lf 1859779) (lf 124804502126612) (lf 1859779) (lf 1859779)) (node (lf 3293473) (lf 8117504222524730900500) (lf 3293473) (lf 3293473))) (node (node (lf 936845489248256140) (lf 1144030862645379156) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 5973286981) (lf 1035927978175676470) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 138001461411888) (lf 1958125) (lf 1958125)) (node (lf 3424599) (lf 828746997589868570) (lf 3424599) (lf 3424599))) (node (node (lf 1810573) (lf 126452897906790) (lf 1810573) (lf 1810573)) (node (lf 101553901283135817486237712) (lf 1035947767908483150) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958515) (lf 7231862344203410636812) (lf 958515) (lf 958515)) (node (lf 3473789) (lf 990900775847247904) (lf 3473789) (lf 3473789))) (node (node (lf 15637749927) (lf 1026938369496236076) (lf 15637749927) (lf 15637749927)) (node (lf 103972048106303450790821912) (lf 8486529214475047567450) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121032761) (lf 8191147080333092323342) (lf 8121032761) (lf 8121032761)) (node (lf 119855693643828) (lf 882809992917844024) (lf 119855693643828) (lf 119855693643828))))) (node (node (node (node (lf 1138821) (lf 100060793061381) (lf 120959030493272) (lf 1138821)) (node (lf 166033638080526) (lf 1144046255204073516) (lf 166033638080526) (lf 166033638080526)) (node (lf 68725718605909) (lf 1117018060235931748) (lf 68725718605909) (lf 68725718605909)) (node (lf 1148555360443678942) (lf 8191246159524894654478) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11476770955) (lf 125351037091845) (lf 11476770955) (lf 11476770955)) (node (lf 1564849) (lf 139646433460276) (lf 1564849) (lf 1564849)) (node (lf 128108608413863) (lf 1022438071759241238) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 82469277925398) (lf 3424565) (lf 3424565))) (node (node (lf 14295408787) (lf 1144031962022789206) (lf 14295408787) (lf 14295408787)) (node (lf 14698504387) (lf 8855392030659290234956) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 1022425980218163268) (lf 7315693613) (lf 7315693613)) (node (lf 3514795) (lf 891797394520850458) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 139646433460229) (lf 12013838499) (lf 12013838499)) (node (lf 14430134467) (lf 8855401042256591503444) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 6124994650483552600078) (lf 1859763) (lf 1859763)) (node (lf 139647037456389) (lf 855785095276462116) (lf 139647037456389) (lf 139647037456389)))) (node (node (node (lf 172037) (lf 1080963973643681797) (lf 172037) (lf 172037)) (node (lf 100067571941522) (lf 954875276826345524) (lf 100067571941522) (lf 100067571941522)) (node (lf 69825364451415) (lf 1022399588180606988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 104463537012756) (lf 3514795) (lf 3514795))) (node (node (lf 1171471) (lf 139646903238734) (lf 1171471) (lf 1171471)) (node (lf 97926090784102505085681668) (lf 1116992771199713334) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738633) (lf 124807857881120) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473723) (lf 8191147084731138834454) (lf 3473723) (lf 3473723))) (node (node (lf 1677910037) (lf 119855693922394) (lf 1677910037) (lf 1677910037)) (node (lf 100344827885064449117683724) (lf 9371927886321861476428) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1040495) (lf 1044959923018727518) (lf 1040495) (lf 1040495)) (node (lf 3342697) (lf 1044926379994693664) (lf 3342697) (lf 3342697))) (node (node (lf 1368103) (lf 1026920777309929516) (lf 1368103) (lf 1368103)) (node (lf 1098999269653364932) (lf 9150621005030519259220) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547861) (lf 7231817309306648477710) (lf 16443547861) (lf 16443547861)) (node (lf 125351036813319) (lf 8560081975002093977638) (lf 125351036813319) (lf 125351036813319)))) (node (node (node (lf 598023) (lf 112159246368844) (lf 598023) (lf 598023)) (node (lf 101717107859607) (lf 1026937269984591924) (lf 101717107859607) (lf 101717107859607)) (node (lf 14899970256) (lf 124804099473422) (lf 14899970256) (lf 14899970256)) (node (lf 3277077) (lf 7231952420594004721684) (lf 3277077) (lf 3277077))) (node (node (lf 2214731789) (lf 1080980467862077524) (lf 2214731789) (lf 2214731789)) (node (lf 98531217821732469624815622) (lf 8486484158687564480566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 1044959919126413348) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457359) (lf 891795195497594902) (lf 3457359) (lf 3457359))) (node (node (lf 221195) (lf 125353386279012) (lf 221195) (lf 221195)) (node (lf 52232238784583) (lf 981901273039798350) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507057856689) (lf 8117243009348296425484) (lf 132507057856689) (lf 132507057856689)) (node (lf 3473779) (lf 108864402407456) (lf 3473779) (lf 3473779))) (node (node (lf 3288670247) (lf 126450682937388) (lf 3288670247) (lf 3288670247)) (node (lf 122609976533143) (lf 9150611998930776129622) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130743) (lf 6125057700878335901710) (lf 16712130743) (lf 16712130743)) (node (lf 100064484048948) (lf 8560118009296671146032) (lf 100064484048948) (lf 100064484048948)))) (node (node (node (lf 1187973) (lf 1117004866834595916) (lf 1187973) (lf 1187973)) (node (lf 12416639145) (lf 119855089664052) (lf 12416639145) (lf 12416639145)) (node (lf 107598678076773038304280644) (lf 138001461182484) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 6493947550754970746902) (lf 3227943) (lf 3227943))) (node (node (lf 3422724115) (lf 1026938371710943318) (lf 3422724115) (lf 3422724115)) (node (lf 7047159881) (lf 9372026953419035902006) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 124806381633584) (lf 1941675) (lf 1941675)) (node (lf 3178841) (lf 936833390257373210) (lf 3178841) (lf 3178841))) (node (node (lf 6375612443) (lf 1117024657037197317) (lf 6375612443) (lf 6375612443)) (node (lf 16174948557) (lf 1144034160575987790) (lf 16174948557) (lf 16174948557)) (node (lf 811091) (lf 8117360102938608271372) (lf 811091) (lf 811091)) (node (lf 3383707) (lf 1044949469739221024) (lf 3383707) (lf 3383707))) (node (node (lf 12416589993) (lf 117656066375724) (lf 12416589993) (lf 12416589993)) (node (lf 51133398278171) (lf 9371972930014716657754) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905641238713) (lf 8117396132835138928654) (lf 136905641238713) (lf 136905641238713)) (node (lf 126452763508788) (lf 882806687940509752) (lf 126452763508788) (lf 126452763508788))))) (node (node (node (node (lf 1138823) (lf 954863185486839862) (lf 8191246189211708604484) (lf 1138823)) (node (lf 7583703081) (lf 918834384642424884) (lf 7583703081) (lf 7583703081)) (node (lf 1567320846287716428) (lf 1080990362728530022) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 8523849849) (lf 999877188910776334) (lf 8523849849) (lf 8523849849))) (node (node (lf 13624270987) (lf 126452763508814) (lf 13624270987) (lf 13624270987)) (node (lf 4765294659) (lf 8043699250522946633782) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 124807321698330) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408183) (lf 6125057705276382412822) (lf 3408183) (lf 3408183))) (node (node (lf 3691192343) (lf 1026940570868416602) (lf 3691192343) (lf 3691192343)) (node (lf 44535388921869) (lf 8043744298613848326220) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177957) (lf 1044959921273897028) (lf 16175177957) (lf 16175177957)) (node (lf 3457381) (lf 8191345245313766752282) (lf 3457381) (lf 3457381))) (node (node (lf 1351717) (lf 100059182432300) (lf 1351717) (lf 1351717)) (node (lf 8043744303020015894674) (lf 8412697198885266473044) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 7231799294908138962958) (lf 8389599349) (lf 8389599349)) (node (lf 112159112134700) (lf 891817190830424100) (lf 112159112134700) (lf 112159112134700)))) (node (node (node (lf 1220741) (lf 1116992771199516677) (lf 1220741) (lf 1220741)) (node (lf 11363716797751741530148) (lf 1080976068271767604) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8523604059) (lf 1022413881831981068) (lf 8523604059) (lf 8523604059)) (node (lf 3211529) (lf 999880487445200916) (lf 3211529) (lf 3211529))) (node (node (lf 5301723147) (lf 981901273039798277) (lf 5301723147) (lf 5301723147)) (node (lf 125908377247941) (lf 8043735279319965663286) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835916005) (lf 138003473989664) (lf 136904835916005) (lf 136904835916005)) (node (lf 3547567) (lf 828744800714293270) (lf 3547567) (lf 3547567))) (node (node (lf 2214797333) (lf 1144034161180262490) (lf 2214797333) (lf 2214797333)) (node (lf 121510062301381) (lf 9371972922318135263308) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718439) (lf 855762003921321996) (lf 17114718439) (lf 17114718439)) (node (lf 3457387) (lf 96762929217568) (lf 3457387) (lf 3457387))) (node (node (lf 6912532515) (lf 100063880069164) (lf 6912532515) (lf 6912532515)) (node (lf 9003002017000365523092) (lf 1080980467123880020) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 8191048001141289992206) (lf 8121147495) (lf 8121147495)) (node (lf 131950321729580) (lf 8560118003799113007142) (lf 131950321729580) (lf 131950321729580)))) (node (node (node (lf 598021) (lf 963882479369502796) (lf 598021) (lf 598021)) (node (lf 7010591510958326464662) (lf 116556554731572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1802448) (lf 1022418280012775438) (lf 1802448) (lf 1802448)) (node (lf 3211543) (lf 882809990501924884) (lf 3211543) (lf 3211543))) (node (node (lf 5436088337) (lf 1117009264881107028) (lf 5436088337) (lf 5436088337)) (node (lf 1035945575462789254) (lf 9371927874227233570870) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150666052579047833768) (lf 1022424878693253158) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260753) (lf 8560226081394077073430) (lf 3260753) (lf 3260753))) (node (node (lf 119857170497674) (lf 1080990361923141637) (lf 119857170497674) (lf 119857170497674)) (node (lf 43435743043599) (lf 1144030862041055310) (lf 43435743043599) (lf 43435743043599)) (node (lf 1085498367919587504) (lf 828739301008474124) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 3449251) (lf 122058542137376) (lf 3449251) (lf 3449251))) (node (node (lf 3825541157) (lf 139646433083436) (lf 3825541157) (lf 3825541157)) (node (lf 1108007568553951382) (lf 9150621006130030886998) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 8117306060842591354894) (lf 16577781975) (lf 16577781975)) (node (lf 8926117940) (lf 8191237171017337569328) (lf 8926117940) (lf 8926117940)))) (node (node (node (lf 1253521) (lf 1144026463994478597) (lf 1253521) (lf 1253521)) (node (lf 136901614297241) (lf 1117018059967332404) (lf 136901614297241) (lf 136901614297241)) (node (lf 128108474179749) (lf 1044959918052671508) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457325) (lf 7305604289999667413014) (lf 3457325) (lf 3457325))) (node (node (lf 14161191059) (lf 1035945571099918422) (lf 14161191059) (lf 14161191059)) (node (lf 14027399365) (lf 954875276826361932) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 138001461477432) (lf 1958059) (lf 1958059)) (node (lf 3293529) (lf 855774099488931866) (lf 3293529) (lf 3293529))) (node (node (lf 1812127759) (lf 131950456045680) (lf 1812127759) (lf 1812127759)) (node (lf 16174948497) (lf 1080990361923141710) (lf 16174948497) (lf 16174948497)) (node (lf 2023669) (lf 8191246158425383026700) (lf 2023669) (lf 2023669)) (node (lf 3506559) (lf 999920069864292384) (lf 3506559) (lf 3506559))) (node (node (lf 11476942986) (lf 1080983764853276716) (lf 11476942986) (lf 11476942986)) (node (lf 12765561280206010400794) (lf 9371981937213971415130) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1121531563521933496) (lf 891817189354029070) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 131950455947316) (lf 8560181064089500958776) (lf 131950455947316) (lf 131950455947316)))))) (node (node (node (node (node (lf 155655) (lf 9060712500) (lf 107764890927172) (lf 155655)) (node (lf 1351139265060642828) (lf 1080989262411497516) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 9224371956933029675210) (lf 9372063002007264231514) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389566557) (lf 1044939576684904462) (lf 8389566557) (lf 8389566557))) (node (node (lf 1646761) (lf 116557292929102) (lf 1646761) (lf 1646761)) (node (lf 21072592922) (lf 126452159529012) (lf 21072592922) (lf 21072592922)) (node (lf 9003056068993060733092) (lf 1022413882503069718) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457327) (lf 747680004065984534) (lf 3457327) (lf 3457327))) (node (node (lf 7748434236364146507923) (lf 1117010363385823237) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6107537483) (lf 1117004865827618892) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 1044959920468590648) (lf 1941613) (lf 1941613)) (node (lf 3473755) (lf 8560081968405024210970) (lf 3473755) (lf 3473755))) (node (node (lf 1288081172622163982) (lf 136347764326405) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 6107619411) (lf 131949717749838) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 6789068429939049660430) (lf 2056439) (lf 2056439)) (node (lf 3342721) (lf 7231871364596804927524) (lf 3342721) (lf 3342721)))) (node (node (node (lf 1335435) (lf 981884783251111990) (lf 999907975236354118) (lf 1335435)) (node (lf 131953274978448) (lf 1026920777309929524) (lf 131953274978448) (lf 131953274978448)) (node (lf 14832853205) (lf 1117024657305698416) (lf 14832853205) (lf 14832853205)) (node (lf 211114689265776) (lf 6789077440436839301140) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 9887652990688889487364) (lf 136347495546885) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 14161600707) (lf 918834387863830582) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 1044959918455324698) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211577) (lf 855775198732140566) (lf 3211577) (lf 3211577))) (node (node (lf 118209782145171) (lf 1080983764853276679) (lf 118209782145171) (lf 118209782145171)) (node (lf 44535388872717) (lf 963882478765523020) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 1044959922079203408) (lf 8523751535) (lf 8523751535)) (node (lf 3424615) (lf 90165859352608) (lf 3424615) (lf 3424615))) (node (node (lf 88255274414891845003001860) (lf 8321925164) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933972254741) (lf 9371927890719907987540) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566549) (lf 8191029986742780477454) (lf 8389566549) (lf 8389566549)) (node (lf 116557158711340) (lf 8117450188125295378468) (lf 116557158711340) (lf 116557158711340)))) (node (node (node (lf 188423) (lf 100064484622390) (lf 188423) (lf 188423)) (node (lf 31339772698647) (lf 119852807864372) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967070935) (lf 1022431474018287628) (lf 14967070935) (lf 14967070935)) (node (lf 3195149) (lf 8117306064141126238228) (lf 3195149) (lf 3195149))) (node (node (lf 9664848006) (lf 1026937272199315540) (lf 9664848006) (lf 9664848006)) (node (lf 8412670172896167501956) (lf 8043744286519220420662) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136905372803301) (lf 124807321780260) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260743) (lf 891817189890899990) (lf 3260743) (lf 3260743))) (node (node (lf 5973155865) (lf 1080989263820882020) (lf 5973155865) (lf 5973155865)) (node (lf 8117504253868195217548) (lf 9150666036628746534988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161841) (lf 6051198665889813790732) (lf 7584161841) (lf 7584161841)) (node (lf 3408241) (lf 882806686598234144) (lf 3408241) (lf 3408241))) (node (node (lf 819747502366670982) (lf 1026932871938015276) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 52232641470487) (lf 8412697199984778100822) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523800631) (lf 882783596853854222) (lf 8523800631) (lf 8523800631)) (node (lf 8321859589) (lf 7674737338654227218470) (lf 8321859589) (lf 8321859589)))) (node (node (node (lf 598057) (lf 1026932874287022156) (lf 598057) (lf 598057)) (node (lf 9076653868811560468630) (lf 1117010363385823284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 811043) (lf 1022431474152505358) (lf 811043) (lf 811043)) (node (lf 3211553) (lf 8191237155624174780436) (lf 3211553) (lf 3211553))) (node (node (lf 11879456909) (lf 1144030862041055237) (lf 11879456909) (lf 11879456909)) (node (lf 5973286983) (lf 9371972910223507357750) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 1044926379995193382) (lf 909387) (lf 909387)) (node (lf 3490133) (lf 8560289131788860375062) (lf 3490133) (lf 3490133))) (node (node (lf 1810587) (lf 1117019160485757030) (lf 1810587) (lf 1810587)) (node (lf 100949364644899552838074382) (lf 117656066375758) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974965) (lf 999876089398689804) (lf 974965) (lf 974965)) (node (lf 3391869) (lf 1044942872669356064) (lf 3391869) (lf 3391869))) (node (node (lf 11342766245) (lf 116556554731564) (lf 11342766245) (lf 11342766245)) (node (lf 66526426882133) (lf 1117010363654537302) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147449) (lf 7305703364793423233038) (lf 8121147449) (lf 8121147449)) (node (lf 117653515960325) (lf 990888681219489840) (lf 117653515960325) (lf 117653515960325))))) (node (node (node (node (lf 286739) (lf 139647037456436) (lf 1044943977952641094) (lf 286739)) (node (lf 166033638162470) (lf 1080990361923141676) (lf 166033638162470) (lf 166033638162470)) (node (lf 9224371956382669815962) (lf 9371981942711529554020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1720444884563640414) (lf 7674737325460087685134) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1812045835) (lf 119852807864325) (lf 1812045835) (lf 1812045835)) (node (lf 17114325175) (lf 1144046255204073524) (lf 17114325175) (lf 17114325175)) (node (lf 108203214782563847118798918) (lf 1022431474689376278) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309873) (lf 882787994900365334) (lf 3309873) (lf 3309873))) (node (node (lf 10182981044251920580612) (lf 117656066375687) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 6107521035) (lf 8043735291414593568844) (lf 6107521035) (lf 6107521035)) (node (lf 7584194605) (lf 138003474792540) (lf 7584194605) (lf 7584194605)) (node (lf 3293533) (lf 104463940124698) (lf 3293533) (lf 3293533))) (node (node (lf 2617548835) (lf 1144050653250650117) (lf 2617548835) (lf 2617548835)) (node (lf 14698586323) (lf 139646433460302) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 8191020979543525720078) (lf 2056419) (lf 2056419)) (node (lf 131950455947269) (lf 6789194542823244169252) (lf 131950455947269) (lf 131950455947269)))) (node (node (node (lf 1597603) (lf 1035927976698888197) (lf 1597603) (lf 1597603)) (node (lf 450611) (lf 100063880069172) (lf 450611) (lf 450611)) (node (lf 1810637) (lf 639588119544446988) (lf 1810637) (lf 1810637)) (node (lf 3293443) (lf 8117243013746342936596) (lf 3293443) (lf 3293443))) (node (node (lf 13758472331) (lf 8926494798) (lf 13758472331) (lf 13758472331)) (node (lf 55530505183301) (lf 981884780365332534) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642341) (lf 124806918242336) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359035) (lf 7674638250666331865110) (lf 3359035) (lf 3359035))) (node (node (lf 963870386017198214) (lf 1117012562409111559) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 59929625468941) (lf 8855419052257054507084) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449927759) (lf 124809468690520) (lf 7449927759) (lf 7449927759)) (node (lf 3228009) (lf 104464745021472) (lf 3228009) (lf 3228009))) (node (node (lf 1026913085091496068) (lf 954863182198259756) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 102762974726248130400518164) (lf 1026937271595335764) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852433461) (lf 6493947546356924235790) (lf 7852433461) (lf 7852433461)) (node (lf 119855827861548) (lf 8560280132286187012132) (lf 119855827861548) (lf 119855827861548)))) (node (node (node (lf 1237127) (lf 1144014369970962486) (lf 1237127) (lf 1237127)) (node (lf 11437512780695877238806) (lf 139646433083444) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 139652943790294) (lf 1022399588314824718) (lf 139652943790294) (lf 139652943790294)) (node (lf 3326221) (lf 8117360107336654782484) (lf 3326221) (lf 3326221))) (node (node (lf 2214731791) (lf 1035944471588290644) (lf 2214731791) (lf 2214731791)) (node (lf 56630151012419) (lf 963870384137617462) (lf 56630151012419) (lf 56630151012419)) (node (lf 136904835899561) (lf 1022431475628900388) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359055) (lf 1044939577221775382) (lf 3359055) (lf 3359055))) (node (node (lf 101165338640532) (lf 1117018060974129252) (lf 101165338640532) (lf 101165338640532)) (node (lf 8707854109071898083468) (lf 9372062994310682837068) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074417) (lf 855766401967898636) (lf 132507192074417) (lf 132507192074417)) (node (lf 3359091) (lf 990893079265738784) (lf 3359091) (lf 3359091))) (node (node (lf 1035927981061849222) (lf 117653516173356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215052822) (lf 9371927891819419615318) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114800375) (lf 990869989521358862) (lf 17114800375) (lf 17114800375)) (node (lf 139646903238700) (lf 828759094365454384) (lf 139646903238700) (lf 139646903238700)))) (node (node (node (lf 1253511) (lf 1080976069681348684) (lf 1253511) (lf 1253511)) (node (lf 11511025036863824265240) (lf 1035947767908483124) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1859747) (lf 1130493676355878932) (lf 1859747) (lf 1859747)) (node (lf 3326241) (lf 1044916484390453268) (lf 3326241) (lf 3326241))) (node (node (lf 1204243) (lf 981902372551442437) (lf 1204243) (lf 1204243)) (node (lf 7047028805) (lf 9371981917422762115126) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 1022424879364341808) (lf 1941731) (lf 1941731)) (node (lf 3473751) (lf 104463939665946) (lf 3473751) (lf 3473751))) (node (node (lf 120956615032972) (lf 1144040757645852677) (lf 120956615032972) (lf 120956615032972)) (node (lf 12396716465226540187664) (lf 1080983764853276750) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974947) (lf 7305649320498383061004) (lf 974947) (lf 974947)) (node (lf 3506557) (lf 999907975236206624) (lf 3506557) (lf 3506557))) (node (node (lf 11879653541) (lf 1035945568885194796) (lf 11879653541) (lf 11879653541)) (node (lf 12691900403601495359512) (lf 8855464095949909688410) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8120901689) (lf 8560081961807954444302) (lf 8120901689) (lf 8120901689)) (node (lf 125351036878853) (lf 104465953390648) (lf 125351036878853) (lf 125351036878853))))) (node (node (node (node (lf 1204357) (lf 100064484245558) (lf 127556100358232) (lf 1204357)) (node (lf 1450033) (lf 136347764326444) (lf 1450033) (lf 1450033)) (node (lf 68725718605901) (lf 9372063007504822370404) (lf 68725718605901) (lf 68725718605901)) (node (lf 1148555360443678910) (lf 8560181040999756775438) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 13624254603) (lf 125353251864654) (lf 13624254603) (lf 13624254603)) (node (lf 12819308721) (lf 918834384776822838) (lf 12819308721) (lf 12819308721)) (node (lf 9076870068535266394310) (lf 1044959918186889238) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473717) (lf 990874387567869974) (lf 3473717) (lf 3473717))) (node (node (lf 14295441557) (lf 1144031962157006934) (lf 14295441557) (lf 14295441557)) (node (lf 14698504331) (lf 9150539935839179931724) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 1022431477776384068) (lf 8389501005) (lf 8389501005)) (node (lf 3375461) (lf 8191246166121964421146) (lf 3375461) (lf 3375461))) (node (node (lf 11476983971) (lf 139646903238780) (lf 11476983971) (lf 11476983971)) (node (lf 14430134419) (lf 9150548947436481200212) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 6493929531958414721038) (lf 1728691) (lf 1728691)) (node (lf 8925904940) (lf 8117396144929766834212) (lf 8925904940) (lf 8925904940)))) (node (node (node (lf 303109) (lf 1080963975053443126) (lf 303109) (lf 303109)) (node (lf 29140480991253) (lf 963882476215304244) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376087639) (lf 1022401787203895308) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 882786895388737556) (lf 3547567) (lf 3547567))) (node (node (lf 139279) (lf 139647037456462) (lf 139279) (lf 139279)) (node (lf 125908377182403) (lf 100063880265782) (lf 125908377182403) (lf 125908377182403)) (node (lf 108807751488355205487591464) (lf 124808529051680) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506491) (lf 8560081966206000955414) (lf 3506491) (lf 3506491))) (node (node (lf 2214797335) (lf 119855089664007) (lf 2214797335) (lf 2214797335)) (node (lf 100344827939107644646129676) (lf 8855464088253328293964) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909391) (lf 5682236762817187397644) (lf 909391) (lf 909391)) (node (lf 3359083) (lf 828759092217905184) (lf 3359083) (lf 3359083))) (node (node (lf 3691323431) (lf 1035927976698888236) (lf 3691323431) (lf 3691323431)) (node (lf 990909030104334484) (lf 1035944470850093140) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136355885383892) (lf 7305604285601620901902) (lf 136355885383892) (lf 136355885383892)) (node (lf 125353386082348) (lf 855785095410679846) (lf 125353386082348) (lf 125353386082348)))) (node (node (node (lf 139269) (lf 954875280114745420) (lf 139269) (lf 139269)) (node (lf 135802102669463) (lf 1035944469373550644) (lf 135802102669463) (lf 135802102669463)) (node (lf 1818844) (lf 1022407284896333838) (lf 1818844) (lf 1818844)) (node (lf 3293461) (lf 828743701202665492) (lf 3293461) (lf 3293461))) (node (node (lf 3288473613) (lf 1117009263874179077) (lf 3288473613) (lf 3288473613)) (node (lf 963880284776317062) (lf 8855419040162426601526) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150666052579048063144) (lf 1022413883576811558) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490127) (lf 8117459187627968741398) (lf 3490127) (lf 3490127))) (node (node (lf 745499) (lf 1144039658134208517) (lf 745499) (lf 745499)) (node (lf 44535523106831) (lf 1080980466318344270) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057660081) (lf 8191029985643268849676) (lf 132507057660081) (lf 132507057660081)) (node (lf 3506547) (lf 114361960628256) (lf 3506547) (lf 3506547))) (node (node (lf 3825541159) (lf 131948912164908) (lf 3825541159) (lf 3825541159)) (node (lf 135804653068439) (lf 1026938371106963542) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 855774098683625486) (lf 17114783975) (lf 17114783975)) (node (lf 112155286732805) (lf 990896383438061616) (lf 112155286732805) (lf 112155286732805)))) (node (node (node (lf 1253509) (lf 112158508154885) (lf 1253509) (lf 1253509)) (node (lf 12416639129) (lf 1144034160575987764) (lf 12416639129) (lf 12416639129)) (node (lf 107598678076773038304280612) (lf 1022424877485293588) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 6789095455934860443670) (lf 3309863) (lf 3309863))) (node (node (lf 5570207763) (lf 1026938371845161046) (lf 5570207763) (lf 5570207763)) (node (lf 13490512069) (lf 1116992771468492854) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 1130524464560963632) (lf 1958115) (lf 1958115)) (node (lf 3211609) (lf 990876586591125530) (lf 3211609) (lf 3211609))) (node (node (lf 2214780943) (lf 1117024657037197319) (lf 2214780943) (lf 2214780943)) (node (lf 14027432081) (lf 1117018059967332430) (lf 14027432081) (lf 14027432081)) (node (lf 811059) (lf 7231952416195958210572) (lf 811059) (lf 811059)) (node (lf 3408255) (lf 120952453791776) (lf 3408255) (lf 3408255))) (node (node (lf 15637815465) (lf 1144031961552699436) (lf 15637815465) (lf 15637815465)) (node (lf 12765570287955625001034) (lf 8855473103149164445786) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 136905708437736) (lf 8191183109130111352846) (lf 136905708437736) (lf 136905708437736)) (node (lf 126452897726516) (lf 8117450199120411656248) (lf 126452897726516) (lf 126452897726516))))) (node (node (node (node (lf 1204359) (lf 963870381587218437) (lf 8191291225207982391364) (lf 1204359)) (node (lf 7583703057) (lf 100060793061428) (lf 7583703057) (lf 7583703057)) (node (lf 14832853205) (lf 9372026979807314968678) (lf 14832853205) (lf 14832853205)) (node (lf 8523849841) (lf 1044913185855569934) (lf 8523849841) (lf 8523849841))) (node (node (lf 11476885643) (lf 126452897726542) (lf 11476885643) (lf 11476885643)) (node (lf 13356277955) (lf 8412634131997808754742) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 138001461231642) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424567) (lf 855774099220496406) (lf 3424567) (lf 3424567))) (node (node (lf 5838675991) (lf 1035947767908483077) (lf 5838675991) (lf 5838675991)) (node (lf 51132458688581) (lf 8412679180088710447180) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177933) (lf 124807858028614) (lf 16175177933) (lf 16175177933)) (node (lf 3506533) (lf 8560289133987883630618) (lf 3506533) (lf 3506533))) (node (node (lf 55528357437477) (lf 5234917420) (lf 55528357437477) (lf 55528357437477)) (node (lf 1744981) (lf 8486484175180238897236) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 7305586271203111387150) (lf 8121131109) (lf 8121131109)) (node (lf 112159246352428) (lf 936853187104210980) (lf 112159246352428) (lf 112159246352428)))) (node (node (node (lf 1351813) (lf 1116992772072472630) (lf 1351813) (lf 1351813)) (node (lf 11363716797751741530132) (lf 1117004865827602484) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 69825364418639) (lf 1022418279878557708) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227913) (lf 6125057704176870785044) (lf 3227913) (lf 3227913))) (node (node (lf 647183) (lf 981901275925528660) (lf 647183) (lf 647183)) (node (lf 7822338331541218279556) (lf 8412670160794827784246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803303) (lf 127558583386144) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195205) (lf 8117396137233185439766) (lf 3195205) (lf 3195205))) (node (node (lf 3825410069) (lf 1035953265466703877) (lf 3825410069) (lf 3825410069)) (node (lf 114912724033677) (lf 8855473095452583051340) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 7674485122781442850828) (lf 1974385) (lf 1974385)) (node (lf 3506539) (lf 990888681219162144) (lf 3506539) (lf 3506539))) (node (node (lf 6912663591) (lf 1144014369366392876) (lf 6912663591) (lf 6912663591)) (node (lf 1098999269653250196) (lf 9372026969911710318676) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147479) (lf 747675606019473422) (lf 8121147479) (lf 8121147479)) (node (lf 131950455947308) (lf 891817190964641830) (lf 131950455947308) (lf 131950455947308)))) (node (node (node (lf 204817) (lf 963882479503720524) (lf 204817) (lf 204817)) (node (lf 9076653869361651925158) (lf 1144030862041055284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859683) (lf 104463134908430) (lf 1859683) (lf 1859683)) (node (lf 3408159) (lf 104463537471508) (lf 3408159) (lf 3408159))) (node (node (lf 5436219409) (lf 116556554731525) (lf 5436219409) (lf 5436219409)) (node (lf 1035945575395639430) (lf 8486529194683838267446) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052578913616040) (lf 1022425978204897318) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342673) (lf 990874387568328726) (lf 3342673) (lf 3342673))) (node (node (lf 10403094669) (lf 1080990363332509798) (lf 10403094669) (lf 10403094669)) (node (lf 52232104501263) (lf 981902372551442510) (lf 52232104501263) (lf 52232104501263)) (node (lf 8892402629997261095088) (lf 104463000141836) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3473785) (lf 127556100358176) (lf 3473785) (lf 3473785))) (node (node (lf 7046766629) (lf 963886874261880876) (lf 7046766629) (lf 7046766629)) (node (lf 1108003719927611542) (lf 1035945570361720918) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781943) (lf 8191093037137563779086) (lf 16577781943) (lf 16577781943)) (node (lf 9060335668) (lf 8560172052492199690288) (lf 9060335668) (lf 9060335668)))) (node (node (node (lf 1384593) (lf 1144026464464650316) (lf 1384593) (lf 1384593)) (node (lf 16711622825) (lf 125352647884852) (lf 16711622825) (lf 16711622825)) (node (lf 130307497435301) (lf 1022401787874983958) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522861) (lf 7674539171474529533974) (lf 3522861) (lf 3522861))) (node (node (lf 10403111059) (lf 1080981565829988357) (lf 10403111059) (lf 10403111059)) (node (lf 15638012101) (lf 963882476215320652) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 1022424879901212728) (lf 1859787) (lf 1859787)) (node (lf 3342681) (lf 855775199000576026) (lf 3342681) (lf 3342681))) (node (node (lf 6375563287) (lf 1144046255204073477) (lf 6375563287) (lf 6375563287)) (node (lf 1080978823225868432) (lf 1117019159478976590) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056437) (lf 8560181039900245147660) (lf 2056437) (lf 2056437)) (node (lf 3539327) (lf 1044956066809085984) (lf 3539327) (lf 3539327))) (node (node (lf 26941055082509) (lf 1117012562409111596) (lf 26941055082509) (lf 26941055082509)) (node (lf 12765570287405265141786) (lf 9150666044325327929434) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 136905708339384) (lf 936853185627815950) (lf 136905708339384) (lf 136905708339384)) (node (lf 136348368306228) (lf 8117504242315940200504) (lf 136348368306228) (lf 136348368306228)))))) (node (node (node (node (node (lf 548871) (lf 139646432870405) (lf 990899682912469060) (lf 548871)) (node (lf 1351139264859242508) (lf 1117018059967332396) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 9224371956933029675162) (lf 1144034160576266330) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389501021) (lf 7305793436785970806798) (lf 8389501021) (lf 8389501021))) (node (node (lf 7379454317793767374980) (lf 117653516173317) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 2572314) (lf 1144040757645852724) (lf 2572314) (lf 2572314)) (node (lf 9003074083391570215076) (lf 104463671779350) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522863) (lf 792716001010778134) (lf 3522863) (lf 3522863))) (node (node (lf 1220629) (lf 1117010364392734806) (lf 1220629) (lf 1220629)) (node (lf 5302214723) (lf 112158508171340) (lf 5302214723) (lf 5302214723)) (node (lf 7584194661) (lf 124807724646468) (lf 7584194661) (lf 7584194661)) (node (lf 3490139) (lf 855785094605373466) (lf 3490139) (lf 3490139))) (node (node (lf 1288081172622131214) (lf 136348368339064) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 5839151123) (lf 1144046255204073550) (lf 5839151123) (lf 5839151123)) (node (lf 2023651) (lf 855765302590472206) (lf 2023651) (lf 2023651)) (node (lf 9060122629) (lf 7305658340891777351716) (lf 9060122629) (lf 9060122629)))) (node (node (node (lf 1597579) (lf 981884783385329718) (lf 8560289158177139441734) (lf 1597579)) (node (lf 1466419) (lf 1035927976698888244) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 9372063014101892137072) (lf 14832853197) (lf 14832853197)) (node (lf 211114689233008) (lf 855766402504769556) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 9887797105876965343236) (lf 136348368306254) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8338874188302428700867) (lf 9371864823832450269238) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243913) (lf 124805575901216) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227961) (lf 7674593214670058078230) (lf 3227961) (lf 3227961))) (node (node (lf 819738705199775878) (lf 1080983766396960858) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 51132727140365) (lf 9371909871923351961676) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 124809334456408) (lf 7584211023) (lf 7584211023)) (node (lf 3457383) (lf 990882084149297184) (lf 3457383) (lf 3457383))) (node (node (lf 125905424130211) (lf 139646432870444) (lf 125905424130211) (lf 125905424130211)) (node (lf 51132995510293) (lf 8486529211176512684116) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566517) (lf 8559964868217642598414) (lf 8389566517) (lf 8389566517)) (node (lf 117656670355500) (lf 8117459195324550135844) (lf 117656670355500) (lf 117656670355500)))) (node (node (node (lf 319495) (lf 100064618840118) (lf 319495) (lf 319495)) (node (lf 11437512781245968695334) (lf 131948912164916) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 17114587355) (lf 124803965714444) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 855775198597922836) (lf 3244301) (lf 3244301))) (node (node (lf 9597698182) (lf 1026937272333533268) (lf 9597698182) (lf 9597698182)) (node (lf 1630279) (lf 8412679167994082541622) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 138001461313572) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375437) (lf 936853186164686870) (lf 3375437) (lf 3375437))) (node (node (lf 10268893333) (lf 1080989263955099748) (lf 10268893333) (lf 10268893333)) (node (lf 8707800064226900869260) (lf 1080976069077368908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7583965233) (lf 6789068428839538032652) (lf 7583965233) (lf 7583965233)) (node (lf 3441009) (lf 891813885987192864) (lf 3441009) (lf 3441009))) (node (node (lf 1035920284480454790) (lf 1117004865827602476) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 47834326425623) (lf 8855419057754612645974) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 891790796242812942) (lf 7986798679) (lf 7986798679)) (node (lf 8926494764) (lf 8560226090190170095654) (lf 8926494764) (lf 8926494764)))) (node (node (node (lf 79791760605869320014184452) (lf 1035940071326973957) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1515577) (lf 117656066375732) (lf 1515577) (lf 1515577)) (node (lf 1876195) (lf 124804099932174) (lf 1876195) (lf 1876195)) (node (lf 3244321) (lf 8117459186528457113620) (lf 3244321) (lf 3244321))) (node (node (lf 14026940557) (lf 1144030862511161428) (lf 14026940557) (lf 14026940557)) (node (lf 7047028807) (lf 8855473083357955145782) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 1044959919260631078) (lf 811083) (lf 811083)) (node (lf 3359063) (lf 747682203089240090) (lf 3359063) (lf 3359063))) (node (node (lf 1220749) (lf 126452159528965) (lf 1220749) (lf 1220749)) (node (lf 1712209) (lf 1144031961552699470) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 6125057699778824273932) (lf 958563) (lf 958563)) (node (lf 3416479) (lf 936857579513495584) (lf 3416479) (lf 3416479))) (node (node (lf 11879653543) (lf 1144030862041055276) (lf 11879653543) (lf 11879653543)) (node (lf 66526426882121) (lf 9372062999808240975958) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305946681) (lf 7674638246268285353998) (lf 66528305946681) (lf 66528305946681)) (node (lf 117656670355508) (lf 999895880608448560) (lf 117656670355508) (lf 117656670355508))))) (node (node (node (node (lf 548883) (lf 918834388467810358) (lf 999913479236993104) (lf 548883)) (node (lf 166033638162446) (lf 126452159529004) (lf 166033638162446) (lf 166033638162446)) (node (lf 1810525) (lf 1080989263216902244) (lf 1810525) (lf 1810525)) (node (lf 140204310257855) (lf 891790797451083790) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 9597722763) (lf 119855693643854) (lf 9597722763) (lf 9597722763)) (node (lf 17047216310) (lf 136347764326452) (lf 17047216310) (lf 17047216310)) (node (lf 108203214782563847118798886) (lf 124804636803094) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375413) (lf 891795194289324054) (lf 3375413) (lf 3375413))) (node (node (lf 83418980840614172431630340) (lf 117656804884566) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 14698520779) (lf 8412670172889455689804) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 127556100358243) (lf 8389501029) (lf 8389501029)) (node (lf 3342685) (lf 990896381961666586) (lf 3342685) (lf 3342685))) (node (node (lf 11208532131) (lf 1144050653720461432) (lf 11208532131) (lf 11208532131)) (node (lf 14295916691) (lf 8043744303011894837332) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 5682272792713718054926) (lf 2056403) (lf 2056403)) (node (lf 136348368306183) (lf 8117360116132747804708) (lf 136348368306183) (lf 136348368306183)))) (node (node (node (lf 7158066364012550996100) (lf 1035927978779656246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282388643) (lf 1144014369366392884) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 1022395190134030348) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 8191029990041315360788) (lf 3416479) (lf 3416479))) (node (node (lf 13758505101) (lf 9060712526) (lf 13758505101) (lf 13758505101)) (node (lf 55531042054213) (lf 1026920777310126134) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227529) (lf 15235268640) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391803) (lf 792716003695263766) (lf 3391803) (lf 3391803))) (node (node (lf 963870385950048390) (lf 1117012563415990362) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100344827939109294114947140) (lf 9150566957436944203852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909415) (lf 127558583386200) (lf 909415) (lf 909415)) (node (lf 3260777) (lf 891803990382395424) (lf 3260777) (lf 3260777))) (node (node (lf 125355399856260) (lf 963870381587218476) (lf 125355399856260) (lf 125355399856260)) (node (lf 117112149942421) (lf 9371972926716181774420) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114405) (lf 6789095451536813932558) (lf 16712114405) (lf 16712114405)) (node (lf 125351036813317) (lf 6789194543922755797030) (lf 125351036813317) (lf 125351036813317)))) (node (node (node (lf 1368199) (lf 112155421147141) (lf 1368199) (lf 1368199)) (node (lf 101717107957911) (lf 963886874261880884) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967087313) (lf 1022401787338113038) (lf 14967087313) (lf 14967087313)) (node (lf 3178773) (lf 8191147083631627206676) (lf 3178773) (lf 3178773))) (node (node (lf 3288473615) (lf 1080980466318344197) (lf 3288473615) (lf 3288473615)) (node (lf 56630687948871) (lf 9371909859828724056118) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803273) (lf 124805576327204) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408207) (lf 7305793441184017317910) (lf 3408207) (lf 3408207))) (node (node (lf 1269787) (lf 125352647884805) (lf 1269787) (lf 1269787)) (node (lf 44535523139655) (lf 1144026463994871884) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507191877809) (lf 7305586270103599759372) (lf 132507191877809) (lf 132507191877809)) (node (lf 3391859) (lf 999900278654697504) (lf 3391859) (lf 3391859))) (node (node (lf 1384489) (lf 119852807864364) (lf 1384489) (lf 1384489)) (node (lf 103367511432038389123694614) (lf 8486529212276024311894) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130791) (lf 999877188910317582) (lf 16712130791) (lf 16712130791)) (node (lf 139646432804871) (lf 8117396151526836600880) (lf 139646432804871) (lf 139646432804871)))) (node (node (node (lf 1384583) (lf 1117004865827602437) (lf 1384583) (lf 1384583)) (node (lf 11511308765289750265880) (lf 1080983764853276724) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1876069) (lf 1022413882368851988) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 693636808134836246) (lf 3195173) (lf 3195173))) (node (node (lf 1543675923) (lf 981902375571374166) (lf 1543675923) (lf 1543675923)) (node (lf 5973352521) (lf 9150666024534118629430) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 1022425978875985968) (lf 2056429) (lf 2056429)) (node (lf 3490135) (lf 882790193923620890) (lf 3490135) (lf 3490135))) (node (node (lf 2214813719) (lf 1144040758115811430) (lf 2214813719) (lf 2214813719)) (node (lf 12396716465226405969936) (lf 1117012562409111630) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974931) (lf 738667310608580620) (lf 974931) (lf 974931)) (node (lf 3539325) (lf 1044943972181000224) (lf 3539325) (lf 3539325))) (node (node (lf 12416524453) (lf 1080981565829988396) (lf 12416524453) (lf 12416524453)) (node (lf 12691900403601361141784) (lf 9150612001129799385178) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 66527500640313) (lf 855785093800067086) (lf 66527500640313) (lf 66527500640313)) (node (lf 125353251864628) (lf 990896383974932536) (lf 125353251864628) (lf 125353251864628))))) (node (node (node (node (lf 1335429) (lf 100064618463286) (lf 7674737355146901635140) (lf 1335429)) (node (lf 3288702993) (lf 1144050653250650156) (lf 3288702993) (lf 3288702993)) (node (lf 68725718556749) (lf 1144039658134405220) (lf 68725718556749) (lf 68725718556749)) (node (lf 1148555360443547838) (lf 8560226076996030562318) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10403045515) (lf 125353386082382) (lf 10403045515) (lf 10403045515)) (node (lf 1515697) (lf 7822338321638029361206) (lf 1515697) (lf 1515697)) (node (lf 9076870068535266394278) (lf 124804904779802) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522869) (lf 999881586956828694) (lf 3522869) (lf 3522869))) (node (node (lf 954846693886673028) (lf 1026940568519524357) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 981896882577490058) (lf 954875279510765644) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8389500973) (lf 124807723810884) (lf 8389500973) (lf 8389500973)) (node (lf 3391845) (lf 8560226083593100328986) (lf 3391845) (lf 3391845))) (node (node (lf 12013854883) (lf 139646433460231) (lf 12013854883) (lf 12013854883)) (node (lf 14698569923) (lf 963886876812034132) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 6789077437138304417806) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 100059182366725) (lf 8560118002699601379364) (lf 100059182366725) (lf 100059182366725)))) (node (node (node (lf 565253) (lf 1080963973643681799) (lf 565253) (lf 565253)) (node (lf 31339638464533) (lf 981896874993221684) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825364451407) (lf 124803965255692) (lf 69825364451407) (lf 69825364451407)) (node (lf 3383707) (lf 81369766297620) (lf 3383707) (lf 3383707))) (node (node (lf 5301739535) (lf 963886874261880837) (lf 5301739535) (lf 5301739535)) (node (lf 125907840344261) (lf 1144014369366589494) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205353373736) (lf 15234433056) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522875) (lf 855785094336938006) (lf 3522875) (lf 3522875))) (node (node (lf 3825410071) (lf 119855828140122) (lf 3825410071) (lf 3825410071)) (node (lf 100344827939109294114897932) (lf 9150611993433217990732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194343) (lf 639588115048153100) (lf 16175194343) (lf 16175194343)) (node (lf 3391851) (lf 104465416192032) (lf 3391851) (lf 3391851))) (node (node (lf 6912548903) (lf 1080963973643681836) (lf 6912548903) (lf 6912548903)) (node (lf 1098999269653364884) (lf 9371981933915436531796) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 7674539167076483022862) (lf 2023543) (lf 2023543)) (node (lf 126450682658821) (lf 828753596807315494) (lf 126450682658821) (lf 126450682658821)))) (node (node (node (lf 204805) (lf 954875276826345479) (lf 204805) (lf 204805)) (node (lf 105015642841239) (lf 1080980466318344244) (lf 105015642841239) (lf 105015642841239)) (node (lf 14899970256) (lf 1022408384407977998) (lf 14899970256) (lf 14899970256)) (node (lf 3326229) (lf 8117396136133673811988) (lf 3326229) (lf 3326229))) (node (node (lf 5435957261) (lf 1117009264746889300) (lf 5435957261) (lf 5435957261)) (node (lf 1035937878814244998) (lf 9150566945342316298294) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8855486620552901755048) (lf 124807321796646) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3539279) (lf 8191246163922941165590) (lf 3539279) (lf 3539279))) (node (node (lf 14698111123) (lf 1144039658604183652) (lf 14698111123) (lf 14698111123)) (node (lf 61029271347279) (lf 1117009263874179150) (lf 61029271347279) (lf 61029271347279)) (node (lf 132506789224625) (lf 8117261023746805940236) (lf 132506789224625) (lf 132506789224625)) (node (lf 3539315) (lf 12751405088) (lf 3539315) (lf 3539315))) (node (node (lf 7046766631) (lf 136347495546924) (lf 7046766631) (lf 7046766631)) (node (lf 1108007568553951430) (lf 9371972927815693402198) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783959) (lf 7674584203072756809742) (lf 17114783959) (lf 17114783959)) (node (lf 112159112134708) (lf 1044939578966605872) (lf 112159112134708) (lf 112159112134708)))) (node (node (node (lf 1384581) (lf 112159112527948) (lf 1384581) (lf 1384581)) (node (lf 16711622839) (lf 1035953265466703924) (lf 16711622839) (lf 16711622839)) (node (lf 107598678076771388835266596) (lf 124804502585364) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375405) (lf 855768601662275606) (lf 3375405) (lf 3375405))) (node (node (lf 10134659219) (lf 1035945568885194757) (lf 10134659219) (lf 10134659219)) (node (lf 14027399367) (lf 9372062982216054931510) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 1044959919931719728) (lf 2056431) (lf 2056431)) (node (lf 3227993) (lf 999883785980084250) (lf 3227993) (lf 3227993))) (node (node (lf 6375612439) (lf 131949717749765) (lf 6375612439) (lf 6375612439)) (node (lf 132505178579089) (lf 125352647884878) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 828739303156154380) (lf 679987) (lf 679987)) (node (lf 3441023) (lf 122052099637280) (lf 3441023) (lf 3441023))) (node (node (lf 15637881001) (lf 1026940568519524396) (lf 15637881001) (lf 15637881001)) (node (lf 12765570287955625000986) (lf 9150621008329054142554) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1121531563521933496) (lf 8560117990604973473806) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 131948911951877) (lf 891813887195267128) (lf 131948911951877) (lf 131948911951877))))) (node (node (node (node (lf 1335431) (lf 963870384741597238) (lf 990899676335767620) (lf 1335431)) (node (lf 11216124826914660876304) (lf 954863182198259764) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14832853197) (lf 1117019159747559526) (lf 14832853197) (lf 14832853197)) (node (lf 8523817073) (lf 8191345238716696985614) (lf 8523817073) (lf 8523817073))) (node (node (lf 13624369291) (lf 131948912164869) (lf 13624369291) (lf 13624369291)) (node (lf 13624713411) (lf 8486421108292781178934) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 1022424877887946778) (lf 1908841) (lf 1908841)) (node (lf 3473719) (lf 8191093041535610290198) (lf 3473719) (lf 3473719))) (node (node (lf 5838921751) (lf 1035947770123173978) (lf 5838921751) (lf 5838921751)) (node (lf 42336231399437) (lf 8486466156383682871372) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 1022438074980466758) (lf 15906676941) (lf 15906676941)) (node (lf 3539301) (lf 747687700647411744) (lf 3539301) (lf 3539301))) (node (node (lf 55528894308389) (lf 119852807651372) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132995624981) (lf 8855419056655101018196) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131093) (lf 7674521152677973508110) (lf 8121131093) (lf 8121131093)) (node (lf 5234851845) (lf 104464611213348) (lf 5234851845) (lf 5234851845)))) (node (node (node (lf 1613957) (lf 1116992771199516679) (lf 1613957) (lf 1613957)) (node (lf 93091568007182266614972436) (lf 112158508154932) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6376054863) (lf 138001461116940) (lf 6376054863) (lf 6376054863)) (node (lf 3260681) (lf 6493992585651732906004) (lf 3260681) (lf 3260681))) (node (node (lf 79174434898054) (lf 981901273039798279) (lf 79174434898054) (lf 79174434898054)) (node (lf 8412634141899923931268) (lf 8855392018564662329398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404873) (lf 1022408385884373028) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227973) (lf 8191183113528157863958) (lf 3227973) (lf 3227973))) (node (node (lf 5972893717) (lf 1035953267547095140) (lf 5972893717) (lf 5972893717)) (node (lf 130306155323533) (lf 9150621000632472748108) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913489) (lf 639588118806249484) (lf 62129856913489) (lf 62129856913489)) (node (lf 3539307) (lf 999895880608120864) (lf 3539307) (lf 3539307))) (node (node (lf 88859811120682653817520134) (lf 954875276826345516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1761367) (lf 1117009264142909524) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 792711602964267022) (lf 8121147447) (lf 8121147447)) (node (lf 136347495268357) (lf 936853187238428710) (lf 136347495268357) (lf 136347495268357)))) (node (node (node (lf 335889) (lf 981896877879017548) (lf 335889) (lf 335889)) (node (lf 9076653869361651925142) (lf 981902372551442484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 827491) (lf 138001461133326) (lf 827491) (lf 827491)) (node (lf 3490079) (lf 990896381559013396) (lf 3490079) (lf 3490079))) (node (node (lf 9731956877) (lf 116557159039060) (lf 9731956877) (lf 9731956877)) (node (lf 1646665) (lf 8855464076158700388406) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 1022431475763118118) (lf 893027) (lf 893027)) (node (lf 3375445) (lf 999881586957287446) (lf 3375445) (lf 3375445))) (node (node (lf 1269909) (lf 1080990363466727526) (lf 1269909) (lf 1269909)) (node (lf 100949364644900102929465414) (lf 1035945568885194830) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1085498367919390896) (lf 936825693675978764) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 3187075) (lf 891820483057057824) (lf 3187075) (lf 3187075))) (node (node (lf 3825606697) (lf 981901273039798316) (lf 3825606697) (lf 3825606697)) (node (lf 1108007568553853078) (lf 9150666042126304673878) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 6789149494732342476814) (lf 16577650871) (lf 16577650871)) (node (lf 116553870114821) (lf 7674737344151785357360) (lf 116553870114821) (lf 116553870114821)))) (node (node (node (lf 1646737) (lf 1144026463994478599) (lf 1646737) (lf 1646737)) (node (lf 16711622809) (lf 1144039658134208564) (lf 16711622809) (lf 16711622809)) (node (lf 9003074085041039229124) (lf 124804636344342) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359023) (lf 693636811892932630) (lf 3359023) (lf 3359023))) (node (node (lf 12013723795) (lf 1080981567239487574) (lf 12013723795) (lf 12013723795)) (node (lf 15638077641) (lf 981896874993238092) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 1022431476971077688) (lf 1859755) (lf 1859755)) (node (lf 3359067) (lf 855780696558796826) (lf 3359067) (lf 3359067))) (node (node (lf 6375563279) (lf 1144046255673950320) (lf 6375563279) (lf 6375563279)) (node (lf 1728595) (lf 126452159529038) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 1044912086343942156) (lf 2007267) (lf 2007267)) (node (lf 3211649) (lf 1044957166320730144) (lf 3211649) (lf 3211649))) (node (node (lf 1351106279510409228) (lf 119855089664044) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122610379350227) (lf 1080983765658763354) (lf 122610379350227) (lf 122610379350227)) (node (lf 136905574121656) (lf 104463134818318) (lf 136905574121656) (lf 136905574121656)) (node (lf 136348502523956) (lf 8560226100085774745656) (lf 136348502523956) (lf 136348502523956)))))))
set_option maxRecDepth 524288 in
private def p28943 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f1c28981a10d0d40d686f82829ba714dc24b44918922265461fc5cd0be9124624888ac92670e3421283ba8923124421e890b0ea317442fa44918a6200fc23f895108be1cd442285c50bea173c4b4910f09211cee2bc87510eb61ddc30644918ba61cec42281bd09211cee2e785d112d20b3c48546878b8214c40de8dd31f0e0d6c343473584ee174c2fb447f88ce11fa2c2c7250eb61b4223fc5af098a11fa27bc585206a30fc27b8373007600fc25e845f0c0618042c7857d0e6a144482e8933132a25a4182852b09d21cec3a58705077222b446f843721514176288803b007e127c22f86030c02163c2be85a3226e44e245ec74b0e351cd601d803f08be21f4434887710be14ac28785a30772214445e84370612104c82e8734a2730ee445ec85511ce232c45e852b060a105485851378b46143c89ac45f0562105c23987190eb644ce3b48608a26314ac246512f8eb218f4033512d86da440e8818066a2231c643ad8768a1f3052404345858b0a13da675d11107d919663af865889ef13dc2af829721f11d3e3b3874f0af133661e1888a8b0b40d467585850afa155c2fc837b225a0a440278cd8a25b16142be90590bf144ae06c818aa25300dc1d29127021a1bd4328c7610ca11bde1f786898dee1d6489046458c8a1a2410f512785d60fba892c067014a448e879863aa243199c0c5511f845608b4516511d84921ddc88dc75b0d3944662d591178eb644563a885788d231d9c34851138eb21bda888c6f70eb2199a886c5c10a560f7488683daa21f42b4306510d885e0b1c30690ad0919440686d86b2a13b171c1e4909d091943ee2088b4ea1e71d843225069a0d210cc8795069979610f45b8503589ee156c2be8585206933ae2c2857d099e17d261fc57d0b0a30fc2fc4919923624640434c3fa1f630fc88081f7099e12f413f860309ee0a4414b82770abe44341bd906919d6246449f882b037a443a886c6012219443e2e0852b06e6218c44a8515060a1a1a675c08719b3012c6758cd90412317a886c37b21f9442e81d869aa2130fbc83cc06720f21be2881d1030c79441e177814307de44161b786f722071d6436c510189ee43fe14b855aa1fb255c4ac8086a1f7161427b857d098a156c81ac2970bed30fe2c2857d187e17e264ed03507f930fe64e816312a20a4414b827d0362282461f8ceb03fa331a64ec60317e2055464e829121f316142be85f8a1ef0a7416c50f586f6021a879c43716c943c61118221010d43be14390e707f90ef61c882a505a90ed61da8581077943b611690eb82aa43a682083f721cf1adc35d8708a1cb18042ea853b0c29434e2e590d2a1c70f3c375c75b0dd51cde293836909d21cdc1af50e18e261b5286fc6bb0d6d437634f90db8e961c9a850d093037a14bc35986852141425e27490970d65436682487628d9b1dcc366509f88c2427a86bc0e10181435627e85910815434e08f824ca1a30b3c24650cf86122922866c2fd010d432e0de8212a1930c3c1c684230815431e83c80668d4f1d6435347378e6e1d9c36746fb8df61aae38886aaa18b0e141e550c38e7613a2860c5390c251d962d28a588c5f18bc3b250bf85760d0a37fc7730dfd42f62999056a17714e430c507b80ce41ec13843df81fa04ba1ecc3df0b120f6285cc461092142de2eb8612a16b07ac0f28480a16711a423681c68e6b1bfc39a83f50ae613a231bc6370e6a13a2858c6090e0f13a43b187730e6918ce3198706a15f1d9c3805047a08e1c02856d0a30eed42ae235846d005d1b263a586c8a1530e0c20883f48d0f118427487370c5e1a043918775042612441ae860c8c63118435786b30c5e18c434087230e76084c248835b09d118d631a8686a14f123c852c68321471d6c39250a184320832818d03109d1427e1678490a13b1c9c3a586eca13710e4524509989d21c1484bc74b0e75425605e8360a12708b41415091845a0a2a847c3810791423606380c5012e038479b8eab02de3bfa845c38521130c241fe50878dfe1dcc3b146858e961a12842c6850e961de2841c0c7018a008c03d8128a10303dc08b507f809e07124d1c9a3134e18744d2507d84de019c83dc6a920f31d0431f5077853a0b5a0d5c03d03ca06aa7b8c391080d3d9e7b38f6905c63dc27b3c2e505de3d9a7b2c03b0296021a0d5c18f03553d7e7af8f6f05c23d927afc2e705da3d7a83ac19503f541ce26a82db05ea0bdc1a15071809e07a4043506f8806140a344c7610d1141b602882f9010d3dce2a285471ee541ae23486010baa165a337c7610cdd419e0279066a0d3013c0f490678392005c0435065809e079c0e546c38ebe1b0a831c371010d418614581890d5e1d9c32e505fa0b60fe414286ff0ad6417631b87630c11416e35686b50c6e18cc3b1870707ee0fe42b484e10c11061605e8184a0b309f413f8086a0af171430650558b4a170c1c09053a09e414630487630c6e1ab4141504f89be15e4141904d8ea21d6c358504b8d9613a4319873ca0931dcc35650478c5e1dd281bc45f0b56144c81b504588ce11fa821c19b042a0802820c155051540fe23382bb090d40f63ba903b8ece1aba81cc22b050540de0d08476a06b15dc145503389d21dd4818c7670e6d40be1c1841307e940b60aa82868ee31dcc3b8502b8c661dea26ac2a305b9134e269808509a9) (q (ReplayFast.packedGroup 6 0x2d605f8af1106a2bbc05a807d15ce14bc2308ac90c362bcc16d8ab10952031405e843f059e17b4709909d088e0e1456a40bf895602fa2f2cac915ce0b6c55880c5017a0b3c6f244ab893e17f2254cac915ce0b6c55880c5017a0b3c6f840bf817e2bbc2f585e915922b9c7db81cd005a0b647fb821b859e2ac205fc49f0bfa2bbc2548ae7106a02d44db8217041201f4255848b03ae04b42f580bf159220dc4198726817f365c75c80bf004e0b6205ac4db141e02d40e5812d010e086c31e84a91fa6461c75a85e515ce2b2429786a91e8118f660c8aef1d422f7a254c5eb0bd23f3210dc0c9025a072c10d81e1095225d44b98c1915de2f7c0de811f1d4e3a8c1788e850282019c31e87590f021b64313917f06d912a610d812d039618fc57384ab0a5e2b2441b883303c203242f585e90952122c75d8727823a019c31e87590cce062c16d8f46895312a4751463f843604b40e585bf0bd618fc0de8bd9023e1abe116869d8d3a424a31fcea3023e2f6429784a99e5605d40b78287094f429c109421b825a072c26d821b18322bbc5ef811f2309086e09681cb09b6086c573852f0b762b2441b88330192129c0e984a90d523b0476d814105b63b64167863e8d5311840b782870d661d2c39390d1156118fe171912c89532b2457382db15620b3c7b744a788c23aa42478f330e4605bc3b386af050d086e09681cb09b6086c75484a7023e2f62253cce50a5e42c4392875b0d06084c0ba8f32843706f45ec811f1d8209ac54040b583961884756807b026237b4574883b107e2b2c10d863f094e12a42a18fb11f96122c83e8fdf016a0b646f38027017d18fe41f883b02623f4c7f18fb303aa09bc35487411e8218fc06d806705de3fa210dcfc7043a086c10485450a8e3ffc70b907d017e0b2c01382d9204137b603d8fc907be04bc01180bf1e2e37b42a18f391bce05c47804ded9e0a3d040b88dec9e2f3dcc2a285471c2e05c478b4ead8c42072c096808701923f24574883b107e462c7ee84a70952150c7e591891d593f767e48fd31fc63ecc75a81d5026e41f417182e91fc243dc7ee518b825a3f2410c89b8a31304dc83e4fc99f92461c2a18fb11f9609147564fc99f8e15142a38fff048a3b6a507c1cb09b6283c60d8af1184a06f47e485eb0bd23eda7e4cfbb0bda3f22507ca0f15ea307c0de8fc71f66150c7d84fc78a8a3f1a507ca0f231217ac2a18fcaa3133f4c2f68fe8a30f3ecc7e982451d69283e50782191375283e8c38219141d461e25281bd1f8f151c7e34ea1823e06f47505185837a3aa2152c2d908d60a942cb44ff89fe4612894c13f2251461627e80a1215540ae22383168dab14c41b0860d20561b528c1c2a305ad460611485ab034208ec34b868f0d761dcc3be87570d3218342bc83c5049145fe2998443017a415c8428212a2fb110c2208b64a2f716bc26285f4a2f3144c0d08200a2cb45948bbc05107b145d629785c10c1945ce22f8461181545c62e085c317b9403e13d900ea2df16bc2fa516d82460f628b5c5d122a20f6a8b4c5d122cf16c42fc51658ba20f641ed82a505ad17fe2d883b88bfb17f42bd85fea2c717cc0a65161829217e28afc5b1071a165a807c279010d402e037801f03593d4e701900f06aa402a777cf531b860d547aa4e8d809a013c1324dc59b8a3a340bd8eeea2bb3bd474a817b1b99453e2d885f4a29b1dc438a514988c242c629785c922911ab618190b081871ab40615149837a123a356c03f08fe00ec8a48517229e1fbc2d1915d0d5a1dcc3b1914ca2bb00ec01c8287205a053c3f5842102d9455609e907ca29f169c28b803f08fe00ec8aa90390d5a1dcc3b1914ea2ab169c28b915522b718248acc76322af1dcc3569038a2ab068422f85a70a2e103c8a09153045640e435687730e2a19dc8a58477040e0ca442a5153807600fc1da51498f2a169c01f847f00761ec481c850f0d5a1dcc3b19148a2a316042fc514f8c12453c20783b51189453e28b85a70c12103c20b914110c54536304914d081e0ed43f0514d8c12103c20b91410fad452e2d1850f08be1c54347876308ee09041d38608a29318248a4840f076a1e928a4c5a30a1e1824207841722821e6a89ec4692279451e2e681c48d3b1ac43ad869d0491451611d820122871a5433dc74b0cf5450601c803f06e60d3289fc309205d01a63f98015002601a400c8079088e11243f5815b05b21f9c3ed8155017a0b3c6da513d897a173c6e948f3885e01d4039807700f2111c224891911e622540aa908aa27714dc2ad5139870a10cc1fb46d38e961b4a38dc23b09231c6c3a5869481871244401803f08fe25442d580c3093e117c3e3851308ea448e11590350e3d445638c875b0cf1443e27d855ea14f1a1435950678eb60dfc88a4feb9cb608dc7f5504da09a15e2108c52f0b9206f485382108cff1dcc33f40c3818641762bf85870be93b3e0e88ce68d0f448c0334491807e11fc4a8880303421f1a0e2c5390c29030e0618845092215ec13b85fc818712442bd8069002e01dc12180c312d207146e940c3848616c446f857b007e11fc4a88075002a01a400c807909ee12240618995218214e42248559024e22b416b890b06e6047c167887705623b3a061c803007e11fc4a8807300ee01d412180790912419c0098069003200f445682d70186) (ReplayFast.packedGroup 6 0x37d42f58e20817f174404080bf0bf942ce21482bb071616cc1d950b18a3e42fa754c0971d5142a604b80c0a13b0e34202508384560a2a840c47320fb0ea483bc6e50e3941ce24f84a315be408628f85b31e830aec82240b5816a2ac42178439087e110c56a84ab95922bcc70b85d709f23d0205ac0b520162b9c1b38ab11fba2bcc05e84ab15de14bc7f18df50bda386a805c0e301893ffe81d902c9e830e447a0840c8bcb0c242f2902e9fd31b4c3824fe38b761184224844715922b54167838506c61b4437590a3079217a43aa44ab816a0d9c57384ab15e63f745584fe1870a10547efc30507e93f768ba87790da6170429780bd0daa0d8c180830906060b3c56a8aa1159211141c88f6f883e1012255c0b515ce3dbc5588ac90b8e0d9c29780bd059e0d8c36890a309561232354c4f90c25179638286d306c102d605a85e50bae1aa421786131f9b13e455884391f972b541c8842108093f260ef907c8d531aa45784fc783ea135a7b8c3831e3b0c241fa46a99ee202d42f28ae70bc2112455880bd0d52134c56f84a31c42031c01180971efe049c78e816f1dc91aa605a85e50bae112430984f50c021aa455f838b0b66165c1ed80ff024d1aa62f280b50bae112430984f909d6166c57385bb08c23f1c7e48581145208ac81c86b1222e0e0c56a8405081e107c354915a9f9341146728f049f8f179405a8449156202f42f084db00fa07c40628df51bba28a411b8d8d02d2115a7d8c3a91ee71b843814f71816a17945778f6f8bae1124782916b05ae00ac0934f4788862ac27a0c3db1e6703f409345e58bca02d2795c445156244fc56a4f178c761a3410f4f0587b20f5c1ca81269e0311141c884048bcb2bcc2f28edb95de3b0630d8af08bcb174476085e49db307d42d784d69be316a43c1c2b108e512a62878608816b086c05a8af084371d9c56440b5816a1e0c5778edb043617ac5648ae710720b6c55884a9059e02f40708df0843702d476c8aef15ce14bc10d875995922b9c22382db15622b5416783851ff617b43ac421b816a3b6410d82db204d086e564821b15cd3b6e30d8af29db307d426d478395921d9c05a87830b9a3b062fe81f5017f02fc26b478581c203123c1c4ab15e62b9c8ba877921b62b2429784610eaa2ac205ac83901691dce14e82d88ecf10fc5584761860a42a23afc5c3230118c629a86308e6f0c0c39b475b885a11523acc4612139084623082108eaf036c88347558b8e43423a9c05120e51d2e2c491508e83180c8af473988c244c2397c04d210511ce22f8472821700cc085448d88c212320d2c0350349068e01a81a2856700dc15940a9806202a2052c0310149029e01880a6815700c40554121808a0482087c033021d06fe02381be822300cc088410d80660432169c04905a50b4602482d0891f118424747178ece1c5a396c7730e711c863b987208dcf1dcc37346998ee61a62324c7410c911c4e3a0872e8d171d0434546db8e821b6a362c7410d8918ae3ac862a8d7f1d6439646bb8eb21afa339c7590ce51a8e35d86a28d2f1aec34b467d8d7619f2330c6bb0cc11bbe38986ee8dcb1c4c37246cb8e261b2a32fc7130cbd1d263a590c28e331d2c3a446938eb61a4a370c75b0dc11c3e3ad87188d731ae438746c18d721b02399c6b90e651bf635c86fc8dbb1ae436e47318d721e12388c7110e611a36388868c8ceb1c4433a474d8e221e0a35ec7610d7919c63af86708af31d5c2bc473f8eaa15e239ec7530af11ce63a6857889d31cfc27446438e7a13a2320c73909d1019e32180668c77190403346398c76019a316c63900cd004631680108c5718ac00846b78d6e1aec75cc77d0c191c063b3870107f911d622f847488ef117c23b4eb580a2460a756c601228d071630081c49d53012c86b4dd388d2374a753c51d22810ef602883bc9d47180485d4ea18c02430270bc601216d38360f2907e9bdb119c85a4de580764202672c05120ed0f7e02683de941f180c7b84975813a41d20e3c04f038d072602781c8839b013c0e642d980a20b6216ec05105b90b5e02882d685ab014416a42db80a20b6a26ac05109a9185e30086168c2b180430a46198c021862309c6010c25072e02781ca8813180c20444078c06101a206c6030819101630184048817180c205419988da0662153c46b054d031e02580c6893b11a424e4129809a04a2095c04d025504be026812e825b013409640c580960312060c04b018102c601c80b0822f00ec08b4127809a049a240c467090112162338484893711a424d449988d2126224bc469092d12562348494835300f40d441b1807a06c20d6c03d035906be01e81ae857f00fc15f42bd807e0af2161c03f05850b0601f82c0858b00fc162448388ce120a243c467090d25ce30190c8907f00f4805447f8a3611fa393c60321a91c9602790b2899b055482d902c817f16bc2fc40b595e202fc05a8ae71592171c2978461099a123c39087250ee61d6c38a87770c7e2bcc31e85990b5e2b7c514850f08ea06844db463f888245d2266c63f09991aa628a8aa08c7f01f42fe84d70b5e179431ec5cd0bf117961478298899b179441a808715ce06dc2f0812d041217f42668adf0a1e168c5738ac90b8e14bc230883710660b6c55884a9018a0b3c8688e0d1b3a1c8406e811d0ee641f438a82e908e5))) (q (q (ReplayFast.packedGroup 6 0xd8282dd05b050943061c290ec839707a40e550278b660bd415f5025876e0ed47b7c5b3057d3d1e1c583b69dbf0f7c7714ab19dbe05d470d4837870220da261c6510c710dae187842708150476881836a8133026406340b5816a04746f88af31e8e047426180b515623b6c56a4abf861e3dba558caf11be22bcc30d8aef156216c455f84130b5e2b7c2878599210e3dc2261c0b5023a37c45798f4715e202d408e8df115e6186c2614f19881e1152261caef09862b5408e8edb884211521ffc5cf07fd130e05a811d1562130c55f8ac988561152261c4131ee21c1445e85cf098620e441a85f50bf22b2482c8aa106ea1162564c4bb1592144456f4ed189763c62150c2a1057937c62ea853b0c2537b62d6911687930b1c1e44ac9893e12ec6f88ade8dcf0ac428885a907020ea437186df117a1b9c23983c9093e0b1c24a43ff89760ffa3a0c42b08b50ffe24a849b09d637b481343bd871a0eca08ed02515e63b6c08e8af0844f064c0d4411d956240945798531023a10bc2228ac90b86089c2cc85b10b5e2afc5148adf0702117c39d4227816a173c08e8469077a10741c687410bea17e41d983b7044e127c25d82670552041c56f8a290a1e168c239871f0d2e08f21ded02515e604742228ac90b862ac4298842f0c1a04742228ac9157e0e042d280b50b9e130c8128af30b86180c2348839106a1ddc37090c115be117c88b82270b2e0ffc1cb8399077a0b0409790d115420ac420b83a91da20f0c80c50d18b9e130c2fc845b06ea4162860c5cf216b12ec2fa5027a0fe063c2405025888e04727ffc2c709393cae14e82d4823b047456a8ac9070a2ac42178f2a9fc70bfc22d4f2b86123c560aa90ee8987130c2fa4ec187160eca08ec44915e63b045778ab115aa0c24217811d0b3216c42d78abf15e22b7c81784130a1e421a08ec0b50bb617d425d8adf093e17e42248ad508d20a3c08e8af098bf0afc1d9411d956202f42248af30a620c24217850f0b4609fc78a811d058e0d9436886cf0da61c3c857877908e63cac30682a9157e15bc86883b2823b04741ee8c5f024e008c0634f1587162afc8178ae78826421a255c1eb20fd04762cb83dd01fe3db205acf15023a02d40418ab115ce10fc22184aa95cf2b9c5588fe315920b3c05a8ab11e2a047403f80c5017a3ffc7094fe39fc62bbc81290c09fff0bdc7eec42108a13c5656a8ae708c22ac429684391ffe2bbc2dd8f1515920b3c1c290f715e21d5485a85e9157e3f741e45025816a2ac408e808300fe175c0628f05017a0be470d85e91c413c56558843915ce14b408e8f149fff2b9c7f18ac90a5a10e42e391071f622bca7f1c0b5023a020c2e88f0505ee11627e5c2b30d82019a41bc3e507911d9e31786e88eb3132c8b7411d8eb22bcc08e8eda856f147c15b9044823b1d6408e8ac90ece113239dc22b0e751d9e3ac8af3156210bc41b8ae6823b02d43ac8ae715e614ac2e08835023a2afc3b38af0823b1744042808300fe0e2c8a7906d05fa0f7408e85fe8ecf10bc8618f2a8eb310bc5738449088e2b2456a8ab10b8e451c1c283090a5a0b3c57790f7091a17a41e48fe30dd91cfe319873e84370ac43ac411d81ee049a05ac21b023a3f2c564876715ce02d408e821b22623f2c5648aef15620b6c16790270bd240927e6c0bd1c253f2e7e58fcd1e8e2bca7e6cfcd1c2d3f2e57790c11c2e13e42908ab11f963c5605e830902aa3ffc32e86cf03120d9408c82c707b1086e78a91510435457e07e8f6d8292049a78ad151159204745738ab105b60b3c05e8e130e5e3d0476b8f6d02de3c528a8c11d016a17448b28149024e3c1401582d6a28f10bc2238ad5220e2ac28a0c1f709ad44c60fb84daa20f1734578852d08c2171c16790f70eaa127c85a85f50b622afa87bc309070a1c8c39490af21c21bbc1fe836502f60f3a85ac2cf0a5a0c2481787051fc71b4c05e8364823b047457790c115ce42d45648ab1059e111c56a8385023a3f8c57750d78af6162486ac42b076d3f8e5588ae7017a2ac4296844715aa0c242178fe306ca0d9c367845b215e434620783f4a1930e141f2902f20e70f2437587029fbb1ba483990af1fc22a8208ecae7016a42d4564883510724164064811d1562113457390b5159220d441c905901920474579842f106f0b3c2958fdd017a18fc1b3877908b61b4c20f836506062a8208ec5e10b8e10bc2308833106e182c223862715aa2ac43c08385061214b416780bd06ca1b4437590a307920f3c3aa90b905e604740eb912ea16b10bc224844515622bcc85a8ad4a18718cc3bd860ca16b2b9c57883091fba45d41b3877508b642bc817842b157d3fde84383f89f631adc8164f41812e031a78cc51f1e811e0e28887828eb310447d88760817f1dd48578760816b1d6405a80bf156201ec21c843f08862b545648af30722385c27c840508b2107c1be40bf816a02043ac80bf09b62bbc03d90b5156102fe05f8ae68eb302d40408f1915de136c55890c305b643045738ac9059e14b421787590bd217ac7fb50c3889243067608af2a17f10a422d5087a10e182285dc5170c1142de216845a9e332b9c05a80bf810217f426b85af0bf21734579852b093e02fc564846115621d5485187770c7d108e1c6842305760eca784cf090bd63c62316c1210cb218b285ac0c5017a) (ReplayFast.packedGroup 6 0x11ac23485910b0e0f5c97ec2f705ad2f3697e8b6708722f3297ec43f086a2dca97dc529041d4be62b684e8a5ef12f42fe42c188d6119c16052f58722112c20252f38432378a909c13324254bc61e98128a5df05241288126a5db431c37c83eca5d7146c24052e9867a02c2973c08b25cd40fe28f903ea5cf032c05352e585da431a971c5ef07dd4b862f483eca5bf08dc13852dd86ee0afa23cc02301810ee60d6847907714b6e17b82d4a5b3124c96bc2f905ad4b5617e82c0a5a70be416a4ceb99d6062a906d20d0de94b4614e82f505794b3e04680a6a59b1094965c38d08154b262ec8614a58f131428d855aa58b48a409452c38cca062a960c0f702514afe1c68406867f012419f52bd802a007404352258026006c04346c1a44a0442007c00f00120ca436080a6a5770ca4053521183ee136204ac13b2421024e04980950a054ae6019818b0cca199c328912f000a04320f2c1e524c948860199220a1f743ec60352b781e20e9c90b46c581e208dc085463b808e18ec355826c87a30f4408081288bff07dc0f7848085a30e2c2ff40018d8a431c00082d09e570bd479552b5838e009406052b387863252958c475255f1c5c39152ad812e42aa951c04d009e4822632c0cd18c94a66635813f196d2e9e2528ba6968b11a4951929905622d142508b3ea54712b42518b3d05622ec253cc46708d229dc53d84a514f133de67b8d1b05d23492767d2a31d9e334a955c143027631da954c0d3254f023405252a588ce11b49035295a52a2a0a951c1dd03ae32fa950c037006a332267bc2f105da3452622c0d301b63112673d2a119ee074c67352a183c2075c66a529f8aae4502894c0f122514a763a486b305114a6e63883a51a0d4a66233846917722ece5d584a117654a5e58a8b1109462c3a94ac4a115114a4e233846d240933fe824868e987b33fc67e832518794a462388cb0991701240228c8aa51f161c2c8846908d60b5c1ee528da51a17a42f58d00a51b34142f68d2ea517119c236928983e206b2840c51105624202943ccb1074a32da942c38507ed1c46388863a86770cec941c2fb057d4a06250927f99a631ec11b8d04a4fb1dd493dd03b050949e6233846900e201bc26b52779a4a151c67b52758b0e15fc17f85f4a4e716ac238823aa4e332b4653823718d549be0f381c6a4db119c234926b8106020426b50798e12437c142415782b2055c01746fba0f20fa21f5c26f0df60faa934c29d0581499e0f481c89bcb051c6f25265831e06a2931c49d09561252930c48703e2411292fc5550a9e140a92ec38507f9496e82c808709a217f292cc2b12471495e2e8845906f60de482c85f90bfa160425e8eb507ad467609383d8987f3f8420a919c8ac716c461f45618ac613ac2b0475588c21d5292ac54306bd494e11485cb0e5949460a4812ca49f111c8d7512187220f5a3b3d12f22410f2e3b383caa49b0aa4239524b897a1cd281fc5b3207d49262228a0ea48f111455f5245897214dc2ac52438a72385a920c4491be148fe3a4873ca47b0a8415e829d07ad48ee45e8704a47311cc19792378d961c7291ac4470c2548ce0f881b0a4631b4c1af45658ad615942cc911b0492099c2fc522f888a0f5a1dcc47b077148b68a481bd0e561a8c126522b89a2030c0435229820203fc2cb434d89d613e41a34345869a13c41a25227821609b4912c6ab0ca9485e170829b021a485c159522381a600c402280ef2443483431c46898aa2152c281406580ca018c02f868907d1487e28d84d88d830acc360864ca43b0be416d521b8af616241db521989d613e41a440a9a1e602a290bc6c10cad0cfe173912e8673176430b426386720cfc281425b84c6162c12d5215a1b61cf2909c0ef021911e623c81ac84ab09541278596a42303c4086520f87a60b52906c6510219482e122818d037d037e04780df018148262c9858704c1481e0f681aca40b07bc0d652038ba60972866c03f219931b6019803518d948060e981bea3ff0e441ed51fd8b5216ac2ce8a58a3f70e141c08ba2a3f3413481c51f78b7e16f456651f5819e033479c51f381b603446df411d83a204728f8cd1d19c2122c69751ef84a204b28f6c63b0e2212da8f5d1eb152216b45e051eb8b3e168452e477385ea1dca8bfc1bd22fd47a61aa83cea3cf14cc30651e582f6370a8f1c229231547862d291a4a3bf0e048d151dd8b4a42ea8e0c5112381476e3248652a3b30c1419a51d781fa04a28eac2290491474e0d085ab08e947462b8860ca39f16ec88b51cd845e071a8e5c27722d147260d0823aa38f16c48e2c2770bf1470e1c183f6a3830ac423b51bf8c5e18228dec3090a6a0d928c9c22d232546ee0de90d2a3731a8c2bc51b7817a0c0c109863509d10ffe2d783fea36b139c1fa51b38b4e42ea8d8c49f229146be2e68616a35b023c01751aba1b645228d4c7610c661dec85e51a78a62415a8d2c5150c11468e08f91a187ca0f2a8cfc3e50751467628a9086a337047c8ccc2cf079d465e2e485cb17b146560a38126a3271c2486f9040a32345d48c7d0ad229146362e490dd837a452486e8246a31711842e49116a31314d43a4518786120c145815185817a14d4107518382de3b228c0c59b0b4a2ee28b2c22d21a5454608f90c4a28f0e141c18b92a20f047c2e590c4a2070c2405e90d18a6a)) (q (ReplayFast.packedGroup 6 0x17ac1235409a0760a0aa03d091220245229f7c51b27dd50160de91b69fe70c0c7f950a5a14a084a9ccc1bd2731500e116838302aa464c1fe904d89ce413482054018a0e08648e99115a22a45e29ffc22b04814ff606c8766a7f706848e98491048133fe11581a1051233fc120534586ce4d129fcc43b017e479a9fbc51327e54fd688b870307e94fce1159039034211d29c2c155208241e4358938507f94fc638282150da6157c1b39102a7df12e42ad53ed8a6a4fae1818636a7d306848a553cfa79e47728d2c41723494f9e13a8298a7c70554209902d0d6a437c319876f27c54f961849188a7c718242709356a7c3146c822533f872e4cfc202538b88c24e2a9efc4a323a54f768e78702a7b703c491353d9a092410299cc46126714f5e10c9184a7ab176414681c4a7a7105c82953d189f210329e7d0d9050d1aa620384090b121aa2378c2490d461bc29e6c22d23be0e047ac86e88e0f11842968706a79740ec9d79030881b0e44225840ca5eb4bd427c93c09d573cdc75581751bc54f2621b8f70a78f42bc8da4f59a0763d62838c5dd1ba5411e8238f1c86ef0ddc83853c587b60f641c982d6a78710bc6f853c18896385a7acd3af0e9d386e05e843f1c353b2e7008ecb02ea3d629dfc2fb05894ef60aa90f6a60714ec24a504ba0964c0a9ddc03f007a121a10dc38304350e661cc836aa7730e048d053b786e6147420f830f06910e56230852d06121d22092c125072a04128e7c461239d157628d855d2087410c24053a1845a16949d053b58b4a4ec29d9c5a5164e2d0c9d8c3810ce94ebe2ba8282a7430e049d051ff8ba247fa9d6c431227d4eae01c803b02d94ea620991c2a6af104c9ab4fe58b5e3f928f4c11f0b9647a40c453a785624c0a94dd29b1a154e962e78494a7470c0c3a44673859e37ea0dfc673037d4e862e59052a73f013c028849ca73b104c9cdc4391ee14dee1c1937a87970e042de83e507954e6629184a50b76123a9cbc0f102154e060198037075542260aa9088a69f171c230830908620b3c9a786428ceb11849c040118cea00429cac369260541de83b84768a7f0ac42d4845f060a104428588bd0d921d243c1853f065d4e4e1d28f74a46f48dc8ec539188c214b43a4538fa1ce0a1a9c6c44522414e2e2968636a3b310448ec5389824605328cfc381233d4e1e35883fb270b139c88b5383a0f243da9c0c5c7222d4dfe10690a5091d4df629d85d5092d4d9e8539184a6b337940b650f788224d9a75fc2cf21ee1d52729cebf1ca64d629bdc30907f53dfe7bf8dd103023a629a8d35102b546862de91a0a6f300ac0ad5377a5a2120a9bac5db1ba53ac679e8de902ea3ac29b9c30306694dc61f28be89fe714643a44f4f9d2606046e54ebfa6b20e8c1d38ff29c77373474a81811ef537d66fa8e3a9ca7394c1d08e549c773d3c74481811b8137d66fa8ebf02f2365a6c0ce231c7606046c05089870610e4844536f88721d829b6cc25181e128c60d536b895a307a72ec3a71cb94da623085c9263b06f498e536787060c141fd53658e5a1c529b1c4eb09f20d0a9aacfe526aa0af29b0c42124914d7e240848505ea0a7428f82bca6bb07a40e3533ba67610129adc4a518194d668008e57074a3fd29abc38307f54d567f2808505fa06a424053538a1a081285cc52d059e43dc85c5351804e0e6a9a7c6ef079d3f96243926103513f667f28e4d074a3f629a6c1bd048e08349a5c6850d3d4d260a48128a68f08b40aa8385209a42429a2c2150ac14d0e2109341872e055c203840907324cfe18a802e872f0e5c1898404a67b11a446690aaa6771644281506386ea418a99cc52f25394cde2e68614a66b128c8a452478722491a7fbc305082a3fda999c5330e921acc382828b0aee0fea958c50709424ac499850f586f243d2998c4a122913ffe36986850a5202f48c282130a8e06cc7ff836288eb16ac35986b1117a1a4c23a85eb04752e9e2568ba6a36f14d48db475f88be1d7a1dcc1f707714ae609d92b887d705141f5522b899e48aa886c4612219409e1c59026800301240005227827a489a87bc43921ed43262de90c8a347172c8d142a580a20a9239bc50b0e6d4236025908ca62b0bcc98a5223826a488a916c5c92459477e2e591dea65f10ec8764fb188763ec210dc5a904354cb629d932c8d770bcc35d5311827a4c42362c13d0d894ad607092b4a58304ec08651c78ba6471a934c14725811d562968754a48b146c922520f85ee483a8fac0d123e947ce06e91f2a3df05248f74ed18b5e3b428d3c443234d1ce62e087389c1b0bd493444f785ee3ad2277c4ef09ed063e0c78e0c99cb0bd4672532d8baa498a6fac17502ee37d2842d0852309440e21c9102a65717347505329898e0ada993c5d91d414c9626285af0e694c8e2ee849ca6430afc01380b0a63f07b40d4531d8e9e1a6c12343b185ee0b6a1d7c3af0762165a98dc045027244ba98cc5af09014c5e07190a8a62b078c989c145225d4b8e1d091268d7705149714007806e1aec897800705654c4611b8110a61f43cc961530d8d1619a235cc0a70c9a1ae420c52e981ce4ba2985c09f013a140a984c5b325d54c1e07481f50aae0892813d21b076e0ed481383dca21714541828415065d0936116824d22160a0a982c5d703894c0e181832ea60317443a583d6a5ff) (ReplayFast.packedGroup 6 0x50fe1828748a7bf144c9ef44238b66108aa0bc5c3287d47062d491c0a3ff11148ff47838b521e0a8e9c51323a518ee01a863a8e37144c8e981a10e35502e28e855aa807128c6085399a12644049cc51a1845a505c84950a5888e13ac278902fa46a16242024affa12e424a378c4491c2d106e817946b205e1bc42cf90a528ca2bfc20d8417274251fc4f4441ba05e4294a32841b15ff5224378441b88362bfc58d843f2341436620b93a0a14b1bc4310841b0b3e16fc11690d9214a51ec59650d98826105c596502f8de2106c0cd822d2806436420b8b0921261acc358868521b6446c8c2940b042a2d0c9f7902ea1b3066c378841b0b3e51dc28a90d8a8ef51fc4e454038de2188420d859f033608b45a49383882e429628a90508de3500ca359403214a51943788bcb28924e0c1358a72a14b500c852946b8842468e2238454a14b1bc4a0190a517960e045ff859f28d614ec2ea8df1085e2dc48d18fff0dd94e0e1c0859f0b7e08b49c1824908c21a845fc86ef28fa37c2852d0a527830e4422593c128671084a11c4f90809500e0cd8b8d280652345f4540383361bc4a1c8c06a79b111422a5383845a0e0408f9484a6cf438435a51a188364f3458d502f83362cec52094531391298611691170e1b1ac484946f18de2521c1c1859f0b7e51943868411270d1c3620d859f0b7e508459246f18706106c2cf85bf045a500c0aa842f2706521c6f88b470836167c2df822d28662d0220dc6f1083646842cf85bf045a1c3429c851d28ca0dcca18855f085e111c10a84df279a2d749b3903889bf0e0c20991b50c12137c27091170e0640ba386c6f1085a18848d0859f0b7e51ec5308455085e4f3422394828de3508c8d0841b04d616fc116870d085a11542178447179651241c086f0a8470fc48d0859f0b7e508ca109476a607175498151a1a342523e216948b86e6116a75bcdef1e8605d475b51a1a9164684310819b1802491c5f18b87291b10fc9e6548ba34252262cf85bf28f70e0c2099386a343106c135819b045a521c60385bf248e2fa41c0811f171a092421f86a10dde4682a04c3730abd2986116924728ca112470b8df116da14845fa80bd281206f434082128e1b491ca3290a48837167c2df947b0836104c31086070e1a522453093cd085e10fca188a46957f111c55f470d8836066ca3d84130c4229d45469247286229a421793cc8837066c549947b0632167c2df822d2846299c1c09421083629cc38684470e9a37c4312943315092afe7508589157d4f362cf85bf27995226923946508922db46f8909317ea06f431854238b3e16fc116924728ca11248528df10706508c5c2943316fd521e0cd9423171951eea3d93a1290e10b4a3d8381077e167c2df8243023e4e1c539844707323b8c21f8a4aa90f51ec0cd93a115251bc637891a0a90b46e4124547d885e468aa3dc19b28fa29a42cf85bf28f62982a3ed47d0c42491ca42946514de508c5235485a48e167c0cd85bf28f629d2a3ed485248e51f2a42c19b1525520ea018bc6a903145c828547f8a2e4362a3ed4650b3e16fc852947b87064e1aa3cc447157d29862df822d14be111c6f88abf286229841bf943314c551de5e5942316c951c60419470a6bf063c9af43c98baa37c4981842f079151d605e8e00a8e712e4241504b8606412aa38c07b06f951be7ab81751bfd42962248e171be214845ff8bf916e202f49cc81bd214951b631a8212a8d716fc1168bff17f250ce2529432a8d30d9c22c5467a0920a22a32c44924850bde22c85d707b20bdc9e25463853a0afaa30d03b2081517e2988ff2a49b127c92652bf884a4afaa2ec5b3076d18ae1c3862aa74714549d1545b88be1444a2a5459888a2b22a2bc373248951562998748a8a71674116826b034240e4a0ed41d0d6151462868748a89f40ec848544d817a1b5205fc0bf0c19411ea208437208d512ea208437017d512608f8bcaa88f10ec8c983f8a83f40eca0f544585e644baa13d43d0ee9066e0cd90930b7e437c3be85330c1a10ac217845489870da45ac410f8986043a0cdc19b2126437c3be861b234e2d62a07d07907f54dde0d0851308e9066e0cd940f0b3e186c2df822d26ee0e0c7ac861f0eea51045c253778c3e2ffa0cdd40f2126167c30d839d0b7e08b435890df0d261df4a228383222e473c22f84e30c1a10bc21b90692862292c5bf8b7704d608ec25c94270a36066c9bb5445a1be1df430d9443a34e2dc2a20c531086e1832a07c61b281d50fe298843d0c19503ea1c943d0eea1ba42df917d0c1a14c4a078b64a87b40ec849543b89e213e42ad5439888a3b6aa1bc3730ac1126629b8498a86b3cac24c543388c248548a45431885a50be1b98456862302b41888348a85b176c1ed542b817a110c70151bd817a46f28eac26b23a94f469e893c0a1971a1486554298432080aa13c5370bb612e424a54258bb612e46e951518b7e0f9421a9150a82302f4a08541b803a506a9c3c22d02aa464c9c3828aa1b3424c86c8608a7df14dc9f75423a3264222a10c4352805507e0a79090873304bc1ef8398a83b1a4c11d531d88c24c72a0dc06d022d50162309404a83301ec1125417837a1ac488d8246a82b01eca09c2810531504618183690da9503e22091dea36b1da43b191170dfe46d2a06d229025d502e2df81bd2292)))) (q (q (q (ReplayFast.packedGroup 6 0x1a969488ca6815b15fc8e280ad093e54ca2fdd401143102b62fd80ad238a119c50c9401182d17ee54980ada38a02b413b951108d2119c269934f2526334c2fd81a10c42285a056d1c50486119c236846b254602b4a9092092502341463d813d2a6249fc6698a7f03b609b491386a501da03c487986512156329408881570122025c53a8c4918d252ac973553188ce11b40d75281a38a5484a9a520988ce11a401e880912ae4a044b74c158b0e15fc2fc45fba38a119c2bf8735182902b690480ad2a6211a423384d3239649a2056c03b2546482408990ab238a54dc68285fb085632f43938d31028202b43108c05082a2d32056c089063202b462480d32a774c3c0535539806a076c3b35537a38a54d62bf95338e6a4d3a904d1c508d211b42bf8de5241254c40e38081022e03e439a934f192a32940b78cbc8e4f11b42358726982b188460a5531aa56482211dc22b047554be63783a519d954b60d08cd2aa5707ac392552788ce11a403f807d09ad4b5e234846b25ad4d3e234934e8e4f055c393535b82be044c0b384fea69f4d3c25684a118414d3e233846926b630522fdc5870afe17ea960c385269d19d633a86b0a28708ac2d581a122f2450c11d46879962310464f80d302761a1a004c00925814716234858708ce15fca9391c509a5549e2338c1108d23074a93827708124a4c54684a319a654a60d08a12aa4f161c2bf85fb2a4b4a3420452ad81fa4ab2a91c1e7053154862c3846708d215fc2fc84d2aa3f08a4123551d8abe546e17f9500aa332a4453f84a3150d544e5de8bc1095a2ebaa88c621152153de30d861d08115306a608bbea963133c2688086a74b173c25d849aa6bf14ec2ea939ea69712f49d252f58a2e40c235cc3a30d7149f608c91ff0811465645188a1005d432e220844316c1422e22088fe9c2f17442fc4c27887e2e1a612c5af09764d7a60cd27d23cd2ff607b91949707434c9a5821295df08b4a584a898eea40ec3bb86930ef219ec45e8513045616ac0d091d32126080411d94d1048211dc17681e122a910265448c19184a08ac577840917fa10ec82d902d0d66437c303877d15de10245fe94f717053066204951097bf145c8c44aef9706309c8458aef08122ff40aa92f517be112470b8df10a4202f48488c1921961aca97ac40917fa10e41848c2721162bbc1fec155070a0ff438490df2121422e146908a841b14bc1064ed783e60892204c4210812309c22a84452a2510262048b8309f2111c91a92f51be216242ec8bdf183213542038aef059e0f7c21f811f1dad102622383971e0210245ef8df11706306416e82cf17063d047e6c43f1f99422e30585d921161c14369951917be2e0c30b861521ca10bc223852118322ff416780bd06120d92a8cc5d92a2f112430b5515888e4d0a701c1711c05544e5ef8b832a0e2a22845cc272116185c223951182aa2ff2845cc270c2e10bc224844717be2ff48458b82a99353243bc550f8456169c828550d8b861104306550b823e093284fc5c7213d54262e491a0aa0f40e481e94169bdb0e0c6f6550588720fe2853d185214e40b2a81d2f928810cde2b985670ada15d48294331866e1384198550188d2119c26c54ff8ed653f645e91d2a9f743940e354f988be144418186428547127424b82a325a5083684981bd214e0832a0ec22b2072169ca0e54f7a88215b49f254f583fa3a72a79c6ff0ee20fe41fb84e50ade183284fc52d213d53c6048802e8d6f15dc2b786b7050953be221860ca4ab14b416784610c8240c485186cf24aa1d529afc5d50a764c0c9af8496a9db0a3419c54eb88362b32259c41b15e10abe15784b308e553a62518754a9cf0e14a72c15507f9538ea7183fc8cbb10e40aa830927ca1acc3828c9c830b055418481850cba42bc81d8c9ca9c71c243308188a9c314dc93154c788be531a1a3c34302d60d1aa6fc685041920de2de8836884f0c3c28e8373084d537620d8af8a9b710fc5f454d98872301aa6bc4211e01535614690e4a94f06cca5354d3887611045c754d1840e035410054cf83362baaa66c19b15e1130e2618b16a9971d8410d87050bd2532645e8782a98f144c8c454c5852a1582917c5810af648baa61c36708b5530630f8bbaa97f10e4573504b8562412aa5ec413082a2c52573cae7227d52ee83c83fca973439c84454218b965082a5bc383056210441d54427884e0d0a8e8c53106061d24359877923a20a0a91bc2b1246e4702a5ac21925f552ce2508754a963047c8304ebf8b8e3afaa57d13926dd52b621a8fe0a957055487b8705117a1b2415887830a86442aa54c2590939154e2a98502875b00cc01b83aca94f085410654a58a7248d2a19c5810af6111ca199234a2733fa48814bb3851a2eca861c61f181d2ee621990c322712ece20d8ae297532ea45dc84a317612e9e5d38bb2a94712942508c1285ef112417b54a18b9a4712a4fc77123cd527629c949b8b9a48d2a4cc5cd22f51c4638884b4a92f1d8491d91c0a4c304541da43458b660aec1a2926120c5525605e8da4a9270e3420e8404a92309dc2e985f8890316cc240548d8b724fe2a44c12d024e1744914410f827e03c40875355804e00949aa54878f060ac491b5485870a10c478e54838552041c1dd46878d0e4aa2a3ec431187d410e28d93ef0972410aa04c51d2811) (ReplayFast.packedGroup 6 0x944152804d00be33f409e8033046e1b140858c9f000a00349568639007219bc62081fd034507a602f8cfd254a33243628ea9193d0696064829501923454152805f19fa04f401990c7008e336c0d280850e49069601980c91a2a0a9402f8cfd027a431c02492871a2503260648c9f196203ce0b8900b18c1032665880c9019a4c5c63040c980be33f409e818b00be33f422e86670192332402f8cfd254a33b40ef813d0066119c234846d08d64a2c0d68d1b010a0cfc93f40c98cce1a9c332866f0ca204f401981db046e4c44085827104da001400680f501e616fc2cf912f0346069439685130e2a0aba02fc03303d2341c02f829719da32c409d80d92256199c3438d1b03ee546c13b827f15e63ccc66d80c903a61d9a68bc51124711a1e14b8ced03c232c406c813b1a0e00cc96b912e80bf32c464f86871882017c87992a91a2e0a5c6764d07808e4a849338cda8d0f32c464f80df02e231820f4c1e919b60a5c676820918c2037c68c81e919b60a5c67681d3008e341c0198c411a2e1a1a68cc29719da07a466d82091e82318268bc46708da07f49028cc899f3059468c42959a2a094606d8cb080bf017c0f4c1e90e49032616f85870b261634234857f19f2345a02fccdb04a23224099805f008e00cc064829499f30b949478cf88193032431c8d0701c643fa683c2a51a290a56128934f191109460a4825119b6011c019829519da074c1048c61024e008c06080c901c632c468a813b0c720a961778d16852b0a546834251854a0944683405f80be450a32dccc9254a33b2152c24319b6011c32d8033191204cc0778121077e471467681d3269e0a941048c60a69f537487fd34f18c10a962c385930b1a11a42bf807f0192038c15290ff0c715376658816f2152327a8e2d1c5269f05d465852a1808e011466d8253191147163c28c60a28719940c58cb0a1ff34541718d12a187023c06480c099f30a946894c59819a036462c42ad89ea13b4156952b0ab5335e01d92a098df53dc8618c1298b711a423384d30812307c50a94a32a5930560f5951a95e709dc9334acf894612842044ab7a1fe05bc0b88c4c815b30540568cd7156e2bcc57c4ab7815a119c66b8ae515ee16742348aed094631bc27a859109da11ac2bf91c50abe0bfc57c850f06e62a9c15f8ab7226a2b0c62d83b3083a2b3ca3e8ada98df335c63780ad0526305467c8af6982b31bc60a4af3815a2bdc3108af2a1ff31fc0bd8c52812f00ec236846b012e03e401741c988d211b40f581c899f333e42f68d0a99af11a466b8467037a303487f8a1118be2a1a66bc0ad08d211b40e6828f19ad43fe234846d015a0734637858709ea13b42bf849f0bee4d3c2ad90ff0526335a87fc5870afe31bc24f85f7228602b42338469037a547460694532a313446a6e8bc298df31bc2c3857f0bea43fc9a78d10aa3b30840de8af6a8072f0c5de8621178134461488d10a1ff31bc87f52ffa5fe32ca9a7d34f08ce11a4204940318394ff60f984fd0b2213b42bf8349076e03947b2535b85ce0b94697433b88ce11ac19d52ff9952122c65e52d785da0bcc68b52a1a6b63792933c46908da499a943c46908d60b5a93fc2d71a2549e642681bd12e149b69438c6a998b0e9463d4c9995e6102420d8bbc8d4b1a9465e4c83aa5e33ca637d28b052233149fe846708d2320c8a082ff052e49e4a9381f724da433494592a105be1784056846d03924a7c22d816502d231bc0ec85471a46337c65a804724fd31be6798ced18de44a464c529f982254a45464c8399064a7c97f4c83a7fa133c23480ad08da07dc0e492d72a3a02b4234804d109a25c494781bd122a338464183c319b954769fe827f09ea13b42af837b24554a7e233846905fe4a7a9fec46908ce134c0fb93fcaa232a9c58c841b1699541633e8206a95707dca8d41f583ea54028a1c46708d2450c50552dd999a30e41928cc8842f31041938d14815b085c96e81f7015a09dc9fed51b25ff13d427682970abd4b7610b80ad21ff13d427690fea523119c23481f705fa136263ecc37195607f46534c4f98fa313c0ba8c96a44f07ac0e34cd383ce1c9210bccd32522085c91392a30b4e145c22e8467045640e482886b3081e22f48e989570e4e2fcc9f28b78a44f085c9488cd308ce305c62fd12323a5316e27a859108ce13b4235857f2812157c97f82ff089e317a10bca932522489c10b463b83b6077c66042ad88d211b496e4217815a161c2c9846908da4ff405684f509da0a4c8e2855f05fe119c53f8517015a090c22e846b06e6402c52682bf148202f48db8c6118a6316c62a8c5903aa0ab40a082170c754a464d3929114314ff612e829925bb08840e35291a5461174233846914161f34508850f0a5e40e4359950f0e92103c3938a010612276a913c46708da481c913528186125412913d227015a13d427691c503e2547293fc14327f9489e2c3857f251617da904c1df01b2087a19ec33d057d334e6699209015a161c2c982210e4a0a4c12e5209893e02b48e2c4f509da156a669c49f015a13d42768cd30ab5450e50b84a314213a3601f846708d60bec96e900e99a7099c24f80ad0b0e13d42c9846709da11a410a81f319a609d414a95190ab23a348a1895721e9450e8e284a3228628428e2d143142d34165db84a31781334e24f857f0e69)) (q (ReplayFast.packedGroup 6 0x11a425684a51281018e2d593fa80bf02a4006803f0b22119c234846b0afe017c17e92d5057e0e741db811506324a2c03180f302ba02bc32480f72a02135c836804d0096010402785e10a7a1aec15780891a46333c68e8c6719c20b8c01a8355023902263ab8ca102de3232031c05f0b2211ac006846725aa4a2c2bf83b70226045417e82bf015213f427683490676094437a8063015633cc66081430112072407181d119a9022600682fd09da119c23582bf09fa0d24234808906e64502071c2fd04a233cc235846725aa0e7423481c9024e33549478c85008e1dcc0718cee8113003417e84ed08ce11ac15f84fd0692094405486f525aa044c18c803f08da4a8c01780892a7502ae03180a900be003417e84ed08ce11ac15f84fd0692094437a859125aa15fc1db81130632045401f846d01560134093802f0112029c8798665031a11740c5418d85fa119c23491411d1a4a42055c00d007e017c17e846708d60afc2c8857f25aa0edc08a928b09da13f41a481bf00c602a412886f506760c641ce8469251e1aec3b9818d191e333c0fe80ab0c961a341368d01241214f40ba816f2a4e319c8548ca284db119c23491410a7a087a0dfc25108ce11a40e7863b03b2074c26b8cc306ee32fa0c6cc8b031a07f464080e31995063698780aa80c7017c00682fd09da119c23582bf09fa0d240318c4681c70b9432d4063801a0bf41288c3b251630e40ec833b0152050c00682fd04a21bd42348ce518860124172876680bf02a4006845b01e618e402f80d3201630ba02fc00d007e116c07985910afe0bec16083b7022a044c0718127048611ac236804d005e022423382bf063202a4234805f00c6050c22e8c472526094c67280a7199e33848f88647031a06fa02fc00d007e116c07985910afe0bec16083b70226038c31c846b08da0134017808908ce0afc18c839d09fe017c6348c67185e49a417980a7077e09b41f444ff801a00fc02680f3201613fa31cc00d08b60bec16085910afe0edc071804d0166335a071c45b08ce11b407181af01520334234800d05f64a3c3b986c50d76322c160839d01e60cec31c8c49188e30cc6218c390786077437d4639801a03cc19d80a9019a119c23582fb057e0c649738647062244ba071c00d08b60bec16085910afe0edc089811502be02a400680f305f60b041ce85910afe0edc234928f0ee61b14343803f08ce038c337883f09fd038e05480d3006211a400682fb251e1dcc645846708d60afc18c80f3007e11b402580e3005e021c04481cf0c711a1e6178c3300be1a1a37ac0d901a630ea31cc6bb0c711b169ad8d1d05e6348235dc143026a323a31cc63921e6029c619868782de30d2337c33b191631a46338c55185e313463182f302860774069865b87861bea32cc049008e33720fac1f51a3d1926042806f01ed11760a181411a010cee01a803118710c460e787251d9d0abe06d8c64835b34bc9598d2081ef00fc2c8846709da11ac2bf82c1057e0edc1888113215503be2338c5b182503862348a79055e2b3c2568a80815303dc0068c5301c203bc0d680a884db192437c41ad997a161c27a846709da11b42bf81ad254a07bc655855b195a17dc2a2845c8153329c07080ef197a119c23582fb057e0c64160839d01e630dc19d80e3009600fc2c884690afe32dc1db905d0bd2017c64b8373011a339420481150a8a0abc0438cab03ce07cc97f8cad18121aec0d080a90de903be0798c3700620bec160833b01c6012c2c884690afe094465580d501de32dc1db805f192e4a9c3238ce5196601249458ca703b209b4656864f83ee3d92077c46708da4a2463e40e181c203ba22ec5eb08110386233846b05fa0afc18c810b0bc24b541ce8cb50096161c27a84ed08d215fc65b85f905de450429e855f01c24ff49158341026230dc1f780d722090cf62a19276855f11a494a8a78854b119c2348c6f29ee41a46968d330bd22b3c60f41a38bd2102207bc00d08d203dc6728cb281ef00340d180f6852b16442bf90d484a3119c234825084db0b9498940f788ce11a42358cb505f60cec07982c1057e30dc18c80310116032c053864701ee54ac6548209195609462ab8fc681ef32f407b8cb6842f094c93340f785ce010c2c8857f262a0edc6569293194e077498d8c7f01ee4bbc65741f59a4e0f0c64941e987020eaa0d2c53d09ad068e1b3858709ea119c27684690afe32bc148829301de17e42af84d2821713d423384ed08d2134c0fa855e81e7119c23582fb067903be65e8cb7196a161c27a84ed0afe042a006ccb1001a327c07980ee801b00340af8c7481df03bc22d412182aa2cc2085c5f50ab217a42a1840881df00340b48c7481db161c2c880c9809a01441ee4097809646b202fc04b012d0036006805f19fa077c0ed865a801b032402f8cfd027a003464480ef0242042c14a80ec8243017c67e846708da08dc0d140ed81de011468a805f19fa04f4019846908d6193c3298659218e0b7c67b82e31a260b641df8121048609140e48cda801b032468a805f19fa04f4019804d054a06943298251001a3184021863921e607a466482370d8a042c64f80ed04da3104973821719f109b6236846b007253c20f4c00d18c24a9467684670356082466d400d88ce11b400681a3835e3322006c1a50ca607a467680c91a2a) (ReplayFast.packedGroup 6 0x68445e867b0d26452c23b8241283a081ca6882ed027a09a43cac00f24410eee1dd94530f8d0eee287822908de00ec01f90930836543c42f840f076901a63ca812b10124f5403488030fde1ff43e98517121616fc401803b007e424c116841b0d6241443f087b1081e117c83383ba80d304ac40493d500ee005c83f807300264cac89e80c100d12a06297831e923304aca408994921715ec0958017003201e4404853927aa1f4c849841b0d661ec486d93350fe6519416a926291af1764146861491a3102441a841b11a11a36343868c90e316ac8e4485f918a235c9bb87a490b7252c62f87c08f5701cc01e8077043206841128f908ebf06f484f4105820a382470583531c0d1d5e1b494ae8d0f12b4251895c863737c422482d4825709b409588df063604ac3438877060622b218dc12b0f8e04ac34388770eae0ac4288831b12f21d7c29986410e1e40dc401475782561a1c43b87c70a3204ac18d89790eae1d7c29987490ef204ac4c385b923ce110c456475f88be11844a88a6112d10c6e095831b10ee1a1e0958015002610b440193ab115a541c485924702b50c6e09587c7043204ac401850b0c3e261c292803d007e40e4359867b0e324d4c8bc89510b5e121425d849f12d21524230831b0e9106763fc82190f2904ae30e819d025609b4468412b84da04aa18fc51508be0c7a095c61b025614540ce803f0fc2235c299847f118a117c3d2831f83421a1c81b875f23661dac33d831f0e911d7e18e83292a0a13a2343c5150e2a1c7c38786370cfa1da4103832123650c7e18f820685b314dc9a5412b8256067430d82d91232030c343412b833a1eac09582d991a221b42149152825701dc00b824320fe01d401d8039002a006401e803f00f2217c89e847f0186147442a87d710c621a41688533034206f4095885b05b2359c74d8e3d0ebe3e1c13482cb24463c7a42fc61b0d0d1eae0ce87ab0c3653dc343c8d70d0e21c23f7c59b0b4e1ff23d8c7e10cde1fba3d5c19d0f56030c28e8855238e203a3d5c8d1238e20d20ceca810f56302401f847f10be105c617819d0f621fbc8ac91b2833b302401f847f10be30d413b8417007600f41588c390f2a1fac2108fa51fea398c157819d27b530e620b80c30a0a16948ad4c3590561e6441f87d2985f2a0442f843b1265217e60480c30a3a141427888510fae30bc42f94d72a0e216a617c5a5086e2b9a604c61b0ffa302416988709813105c604896308c21f048ee876b28be229a604ca61129620fc3e04a618a362982540ca810ec6412481c87f8950316948d287f910da1eec8ee84131246491c450950711fd1eae54094f715021eac2e2824300ea00ec01c8015084205b4116814f024e30648ff908a95031eac30d85a5007e08b44958427270621c2495c5a5007e11fc06185050a3a0a0c8289049082e246449593e910c529e601e803f0a36120c530849f2292258a530c03d007e51ca495c0c30a3a1f5a48cc51d0f351eae03a8073007e01dc03c861b14c2248c3f5892b08fe030c48c851d10be20fc3d54a618c36171453082290ff21ff4061851d27f21f5a530c3830c3617142d2803f14c21fe43fe853308fe030c3f785050a3a117c3eb8305247d298620983830c3617142d28a6114f22a0482388a09503104c2d280c30a0a182253cc5c5208e229a530c077002e090c83f85c50ed246d48c58649086e2284453803f08fe44f449f49338826169428a90870ec120fe1588417107d121e2d7803d007e147c243483fa366444481b4773836644f23abc03f12a211fc4bc4725918a106c41546fb8b8a298237ac5ed0bd640a2379c951095a25e2361c03b007e24ca316c0450c591aee93990368d1b129449f468788523a9a337c03d007e16cc28d84868c93117c88c46398a2a3fda27fc17f02f63a5a0becdcf02fa3642235ceed23ca3a2a22ec49f18bd107e08f856487d73d8c9c98e3887d306840a7822b28ce452a1bbc1411ca90d76167908e86b3106c4224349908a200c13589868677212c473841b131d0bd62d49080858300f401f851f05810b4e2168ea6858744548e942c1a776120c2d784da855f105c9e742a5856240da136c42b22a50946310898e842f013c02685950b1209920e4c4410886222a0dfc43b088622420c6c2f528c505761469516823b144492c4105820a40741aa901a820b0d741ac9016812f17bc1f54061801a0aa494d405d80ba059c02e816300ba03cc2c88593020a018455b8c9680c300e4236846b012d017608e80d701e6161c2c8805d07ba044465a405d823a0354079815d031a018465b805d18fd018600682a90b0e13d427e84ed06960dcc227841f1956184c07b80ad20ba0a9202ec0d501e60174030800d08ce11a46558cb301ee334c14d83c325fe0b4c58f8bcf0d860ac437983e8831b047406b80f319690576234846b05b9047661b80f381e6034c0668c2f20163112079c0f321860aba079c46d01e611a493780cd2186319c0888c63001a03cc07b8c6908da119c9038c5508e2161c234857f18ae122c08e85f51811047607b85e918d10446234846b25f903de17f825081e7316406f86f4801343cc3288009014d0256069809523b64b3a071c1110ca24b0a055c46708da339c9038ece8153196410b8c8a80bf03c4910400d80be0034233846b085610b4161408988ce))) (q (q (ReplayFast.packedGroup 6 0x1dc35988bd0cf640dca6892e480ef1784849826e80bf08ac0d085ab0a261dac3b48763117a19ec3499049206e0804a68823b04820a2417681df027a017a03acbaf1782544c68285371786127c0d085ab00ea068428986950d2622f433d8769206e080410391b3042a0ca4a058b1880eb17ac11d4073845209ac43840698a36131498c403f8026013487c40398b4a104c8439356803312fc2ac4017806e0c941748fca802b05d469a4013802a00fc284852900f20064095803921ca0b5c03b8105018601a400984d700e602e431080bb002e01d442840bb817a229a039c12b0072439400a810500d21a34039801712c612844a540178072005c095407390d212844314013825600e48728015020a004c03980c100d201dc03c82c110a208943cd80bd25e502e601c801300e603047024075a01a343c81c835b212d00fe03c812b0072439403b8015020a030c034887712d20b044a884d709421eac3e3403d817a381201cc1050256004c03980c100d201d401e807700f20a3401f8281007222b443b898706920d6405e88df207e1bcc26e8df68073005401f80390256030c01d8621033a258a01fc039025600540ce826904da030c1148105007e232c43488f920720e0424385cb0d62192449f403f818600ee81c820d0d6615148d5403982560a3400a80c3108a169c284822b2072414431086b1081e20f48a9819d04d2206c41793b5103d0056095806900720a3400a8834807301a401d8129128a04ac24f80b90d0e1024082886d002f00e401f91af266e13ac27c834d089e0d2a00ac069025600ec24f80b912ba06f42e489790252251428780170026005400c9195018618c481c40b9802e01dc872937d051a41fa01dc06912f204a44a2850f08be041443680170026005400c91950256030c03a807700f206740e382d709ae257411c8409007623fc2eb8449248e05744918835050210e40de826b1f7100ee2dd80c30b4e04140098073018200ec01c803d0eaa0b3c39190db1afa39a470a8fa90c5e1d7411a80bb017208dc2f8873d0c120e1435c423980d204ac0ce895d00ee04a403c84d700320b5c00b8013002a465403980c104d223fc16780bd1c2904a6082806910da04ac01e807700f2121c81f82c121ca0a344684105820a01a445088ad0256067409482390c42229a11cc0c3115a04ac0ce889b08c2169c00b803f0b9a3f9413484eb1112185491a85c7051a223c9a388148253041444d8069114222b428a80c30b4e04ac03b807909ae22542508621114e158c89a8882820b01cc03c806906320df40958013018201d400a8239020a1eec3e383690c421f048d78269051a04a43d38799017a047c6cf4105847201cc0348077044a01e418c837d0256004c0608019007e37c416b810504a202f401c803d1a7a375c0fe8de684a3146418180c300d20da4191897912ba169c3838608847308e409580c300d20da44bc85a70892111c47f947d124508e621780bd00e601a403b82250a6a0c0c03c831906fa004c06080c3007600e401e803f1c1234f46eb8d8904a2379c1b0832b03fa08e436791bf0f8d094601c803f1c120ca469e412b825601a44bf899511660b4c3b186ff04a2239c18d841705a221f218dc12b00d225fc45982d30ed61d8c37f825111ce1c6436489950a1214a401e803f0c42263c168887d06d24e9c4ab85af0f9a121410c849f0a910b46095899500d225fc310898f05a61dac33d80c300ea01cc03b8079090e43f43e6821922f109460958995007600fc8a9840f083a24e4a42891305a20942169c26d0256030c034897f11ce04ac4ca85090b4e01d4039807700f21824310840f082e263c43e93ab090e1f341f490fc818701a43fc8529100604ac40480730026006403c86210ffa03043ed80bd033a1fcc16b80c30ac61f8413487e7087e0b3c70a8e130a86111c2f287ea84d3173403c8019033a0b5c03a801502ba11248ce419d802e006403c94d506364cb2061c0690ff21f6c05e801300e6030403b807909ae0b04112819d0fae0df41b48de680d304ac03a8073007e01dc03c806904d211fc061851d05a64f544ca87cd21fa21f441f831f11ce14bc2d8924b12dd0b4e136826900d20cec3e3879905a61e9219dc077002e41fc89e80c30a3a00fc23f833b11be232c4628a8110a90cee03b801720fe44f4061851d007e11fc01e833b108a25444b48877034206f41588f84867708ac49542d3845224aa134c069025609a416993d5132a255c2d3866f14c208ac473896f067624e420989190f990cee09593d50a5e11844ca85a70256265401f8427116621f428a84170d590b4e134806902560b4c19d882b1096146c1dd93ba86770b4c095807500e601dc03c8483067643f43618724867704ac337851b27760cec1ddc57b29490b4e16982290776120e4a59093220229e21ddc12b00ea01cc03b807904d616fc20d83bb0cde424c35a91a10c6624fc87e88f31be10eee01e803f118a146c53084831196127c86e42d39056211441e88250cde29842d3822b103620bc20983830b76414a134c06908de09a41dd93d5108a1e3c40d8c3505a6203a3c7d3d5108a1e640d0883d0d862094115850f08ea4102361d4330d850eee034812b132a263c28793f30f9909a603482290b5611bc1dd878f130e143c849950f0f821acc358904910b6) (ReplayFast.packedGroup 6 0x1c54452852d27d500060868511063211bc0ff8031006e135c2d1839f0e3a1c7c36586970caa1e8c3c480010b620cc420e83bd031a0eac443830329860cca1d5c5d127190cc601a803311da208c8b487e904ce1efa000c10d03fe135c32a87890a220e7c38e86cb0f461b9438a87210b4600c401b84f7066a0cc4203830109ca000445b94d71175000602a805700b6016401b8033075a0eac1f6856f0df21b6c000836d0942123227bc40f082e22dc45d85d11e02111489084f708a11e26288839f0e3a1b2c01880370f120c0c2038333081e530a3d5c44120ad1e8e0188037060a105419a47898a220e7c0ff87890e2a1dc43d1478d806e00cc3c647a38c7e22c23c4c511073e1c7436587150e421bfc2d180350b9a1e2440994ad25622234a52889e8f13101c3aa909f082e127c2b181bd1031195626b85a30a220e7c38e86cb0dca1c7c34b87150e4200dc01986550f121e3620b81e88f13174c13b91670b461e3232ac6550ba609dc8b387890f1b1ec43ef478980aa015c02d8059006200dc20b8335080e0eb427283ed0bfa1be424f8001091919562e9827722ce15bc2e085c70caa239420b93808cab174c13b9167006e4f540ae888711fa22dc20b800689af135c42186550b56200232ac511006e00d423b871f0d2e195438a8721236217f232ac0350066099c3df880089af00c401a82770ba6459c46e8349238224c438a87710e42135c4c98447051a46ba26bc2770bfa127c2e985f90e720b1c31f922f121104360ff87ab021a21d426b89310caa1e244c985c1085e479c3bc88ab12620c24a6387c48f13112445589090b8e0d3485c84a1037a25dc9ea88428cab135c49884610caa264c99588ab12ee141c32e465589ae24c423780350caa242440085ab0f12210c958943112ed1e2601b803304ee472c8b593011bca383421d8e6489af135c4c992471212195631f877921b622ac32a8755037a127c421878784ee17f226bc03528f2111c8d7838d26560a3446e8977108616a4958410d8f6e043428785a3073e1c74372842d0f360e7438a87210f4611bc0ff948b0f0e1eec2fe8fc709ae07ac0f885fd093e45243c488331046491c40e94b310251e2601880350066174c2fc858304c237946a28e3d1c7e037c1048d828f0f11bc0ff806f0f1a135c99885fd04ee1e22086c42d021a522c28785a3073e1c5421687a30e3e1a5c390846f0f0d1e8e1b8845a8f0f471c01a80330f4617f413387bb0f0e1e243dfc229047d1eee13f827d0e7a116a3d1c1ff093e45048a491671066173430e8848821b143c1cf871f0cfa523c467810d0f451e6e209879a8f6f143c1cf871f0d2e168c3d887d48f572614287839f0e3e19f43d587be8f6300d401993fe8f5700c401a820683ff07fc4b347a7806a00dc2d584768f370e0c9c04799870a170c82341ff913207fc4ad85090f6e043433b87278cfe4f5a203c031006e4dca0ffc79b11321c9c3cc89610c3625b429c8407281207fc10a86770a6a02f433f820e880f519447b8899087e4f54416811f081e219c20a8417123a23241c68447080e3f7480583df292907fe0188035281208540ff87b68f331e6c3cc8031006a081c3db47998cf219dc3878771073e1e6449e47a584fe17f23cdc5170f6d1c9e44c80370e4e1dac3b48763117a1b8437f8771073e24f43cc89610c3625b49ea9465105a23dca4283bb023e10fc48e88c9071a10742238edf080d1e6644c949912da4c948d3882c8e4f18242d387f0873f00d401b85a308ed04360188035285103d607a839f0219004e00987268f2b004ca58478f802654521a2c01306891d96009933e8ebb004c9a1473d8026418a392c01326811c6e009933c8e33004c87a41578026055a379c01324b51b0e00992568d73004c80746b7802643c2017c013005d021e00980868d5b004c82c465b8272196a243c533090d1aae2c585f88d1b24dc48788af069a25aa343c1bd0ca919be04f83168953168c2544655a13e42b4a0b45f1a01650aa2f2c5910b12163c2c0940c8b0b14b4960400981a6002226ed4f7298112fe2d294be890f170c5dc44858b4a2b9a241c5a528f5018e289806280f30da403c415d8bae057219ec36706790a8e27c82a287d314cc35b43d78a6253ba1ddc59f233d0d662d494b6869b14b475f434b8a22521a1a4c511246d0cee21a91068657175ca8b41258462049211dc38b04750c8e21f91e8863716949f142d38b561c6a168c5ab19fd0b06301933a802f2d1400640078a164e52001c325000e191c05380030016005a080c26504ba04049a4426da9fa1de2134c1711b4509561c580b884a315ec2c083dc847301440268391047108ee028804d047317441ee42358ec248ec3c1420182920f4412a8127025a0f54914419d817a14a41b18547230904ae260913a8253141c2848ae2820b0e2c2e883d681e316f429382cf094a030e246858506bd030612d91cd04bd02ee2cd85a70ec902e62d883b680f30c0c293835e80ef08247e140758ba2453a02fcbaf18be08ac5d781a10b56144c4748bc300ea017c8d980790476090403b81e3027a0a2435988bd0cf640dca68820705da1e5203cc51311d2017c8d9849f03421a5445e867b206e080410382150a8a0ca45de9437163101de28988e9045606842d588e5047609040f1813d01e2043432986550d56)) (q (ReplayFast.packedGroup 6 0x1c7c4f589d12172103238fc44904951bc60de852f045a129c820444b818e0314012807d20fd103622389f6807b0a348728a0327aa28142068a0709a612944e8803d20161e1480885471fad10362ec828d04ee10340d9825d0b0617e2206c2770bb20a3430a89d10a424394501824b017a084c3418681214642bc84f89eb089645a44fb908913c1092e12594ed1365092e6f88a030a5e06f41258a070b9a184c4e884f9017a08b41098b830d0227ac81d90912082053c20689f6849737c4501824b27322812125c22d1be2280c0de852f248627ac5c180bd13a1082e29d820b0de227aa105c9d1017a14d418484390f5e1ecc38f87050e061c2434286d322361bac330910306ca0b8c16382cf1406175429d849d036653544d9811f0b960cec10581870496051406e872183be1d9a38fc38513a20c2421c94e48e27165c1d982a900191b7e9188704894312848e946d9817a2e2a31bc5290c6d1afe158907d23811a5e35691688d2b4e7c4b24655845619222b1d1fd14f616b45d540fba596102c07d81168927124c0f592b48a570af4a2e82be89ef1184167873689cb139427193f489af5144359828687ef10ec1fb44b788ce16bc2cb448d8b9e12ec2d785f6880f173c25e85f487734e3c9bd4093812602c20e0c1c1098241c21a0c6b70abd0cc628d855e847f00c401a8037006639146a283411c8508462628558840717448bd41ff8b6218f20f4c031006a35b46b783c31a950436a38845280f30dec22d405b859e3f3202cc759054101569578738800307fc000810d00aa253c2d78059132617342fa85f91002127c13382770406210a02cc1ff00aa0434000894f00b2242429585c10b5e01e439a85fd1086099c02d880080f3016448485af093e01e42fc85d3108614ac8c787aa80f314ac2e0826704ee2004421805b8452047c88e87aa80b316bc2e887510bf2200424f826704ee210c02c8777234e22aa02cc2290b8200d40198693223608fc12485ad023223741c5910c80ab0434000805500b607fc02c821112aa16bc03c8751122101e62d7873510920ee42e484610662239481085fd10f607a434a86d311620b3c21f807886630e0419843b98452201a198c5a50e5a1a3c0f485fc842307fc2e6916f0ac60cc446188f10b4a0e042e385fd0fda099c13b882904524c7202cc05b03fe127c02c895511260cc4478834d0422245c461839f888e526c199c4f929250cc60ae87ed007620a2108c5a511261d5439186910f621fb202cc5af00b2524442488b1093e07fc05e821104321f2a0f4c0350066099c40385a7047d016626585af093e07fc01b800d03d20b6c19980590b9a17e41338277073d016622385cd0b5e127c2fc827704ce0cc43aa834d0e46208c3488058866716bc24f8332875b17242414333a35e0a342e685f904ce11648058333073f204c10187d8866702f419882cf087e384a198c81d0fca080e114918c83d31734300833280b707fc2308037001a016c30085cd03d2127c10185af0996131444f80bd06620cce0ae8449278a4584a444331913e07fc01882db11fa0b3c21f834d1242111c6bd80df1c25080e449894328ca5294478834d122d07a62e681ff0ac607a44a188c328ca52949ea88f1122e20a42e3848283d317348b7405b806200d401b89550f2625f426281e90f9622c443d851706064fb433b86c704064d141994055821a000402a889300b6110444385d122f60cc202dc1ff0002043402a88930a5617043c5805b109e07a4198c61d113d07a62d784c5286e4ca43d286b680b700c401a85150f3e18343bc867b040d016601a803304ce01643f44055821a00040ff805503d2016c41491a70eee0cc42d387ec866314ac2e0803500661a4c851848d093e17f413387bf0fd907a602d88290b82118401b800d058e0b3c47885d107561fb448b85a7045210dc0f488c30b6245a41c5807504fe0f74093948917fa00a41dc8c6c83d30e0c39f913e80b709dc2e9916711861694221805b058e0b3c47883ab075a245a02dc2770ba6459c46185a50a5617042fe849f0fda123439186910f6101662d387be80ab18740ff810d03d216bc02a849f098a0164a48883280b31d548518777234d015e13385fc80ab04342d787350c3a07fc0f48001087a17048f3843d059e14ac2e0846100aa016c02c87790eee1b4c86d86eb091a12dc35f87130db21be402b811f0f2e02f4a2f836f06c5015e02b805b079e0f341c083ee83d307a430e88fd264a45fc40e41e98b5e17442fc917b04ce09dc30e8035006620cc3fb85a7045208fc3478771234d043600081ff130a25240f48905066226342e0839f12522294086886f216623541c18413208d0eb63cd8f73227d0e7e198898d248e21bc452810d930a14542e0846102190cc64c2846102ba5194452883b081206f4284865d125246dc923886e83d300040ff88a512920cc446a8985073e26340f486e30dbe436c37f909f275a24a422381bd29da20ea0f4c5a5006e00cc3cd81e91252103c8d1439f92920cc446a89850b4a00dc01994f7073e1b7c3c681e910de103ca45439f8ee2505a198c8a5066221bc21190211252127c1a643318b8e26142308515021b04349f686c6821b0c0c28a8031006e1e8c20383331252103c1b38457088e2634a2a877907ad00060ff8461021a14440008985073e) (ReplayFast.packedGroup 6 0x52e481644a98952143c9f2876a91e70ac45f848f1845a08ac51146f1817a1bc2476d03d23cd23a6287803c91cf14c428c903923a2437c2b68eb891cb0684824914a91bf143ca8748c99c76232477181751c3d227e0bf8dc290770ddc6e386f39d1e05ec778437786ee36d40ba8e7a86ef05c40b78d9c82fb13fc0be86f302ee20ea0eac155113d06ae0ee81e303aa06ac7c6400381ae000a080c595020104ee09d837689ff053c27f48dd887246f246ac5c7217123460e8920a830b10e40c2482d83be20b23f3c13b0fcd233e0f781a8821f00cc08740c38a5a030a465d4f51a9923260bb81791b4523160b981791b71230e02480431c2122ee7e782371f1d22de6ae81fd1e45033e0678dcc9167033406c8de89163194490980091a9d22b60cd8ad0915708644e1422783ca089c12e48a78276395a18ac3152595229601991549143141c286803c8fdb1fb47bf489f870643a244dcb7f06122fe240ac7f11029206e18280388303206c0c048998e9a188a44ac5a5284111f60c8847d0a05224e20093508ff30a4c3fc44df8b4a137a447c30924a9206655b8c4e8fe303643f847fd90321ff243bc621165d1fde43b888f02e21fda447cdb702de367a446c277051a210a444c3852709220e149878508d521f65928aa528422cc241ecdc5107a05c40b78d9a8ff3220c43b887d0ff1220e2a387ae90fb220c43e48878a8e378a42acfab10aa39aa441c17102de151c6cf47af8f5e21f643e817102de365243ecdbf02f63a1a43bce911b9205ec7794869870a43aa134c8690f3e09a48ae407780ee3f5219ed277067a1514678486d8b4a51fa3f6c7ed10da369a43ac091016106561178195240513f681f90b103ca0a8a0cbc49d265a065c835434389da13f41a1486f81be11aa3f9c0450fe521b60bb8e2090d31e7c740407780ee3802433c14120f5218e22f84611819217e95e922502b5216e0aa863889af055426b440d881a3e8a42ac2371ff92146a51936b181521160128844903b00cc01b80311a91037640e80dc909f05d46fe47f380921fca40ec0d91039037640e80dd01aa357a18bc84b062d00d6019803500623512425c02726f120963528c7d0079076e41281db03c63eb2424c1fb108b00a40ad48438bb20302414c045105120f66d981751cf120ee0bc8d8e906b036c17887669033036440c47fd903203743fe400b806e44bc32383292576002c7e54833a61600ba417c1cf24ca0752416c1db03c63e42415c1db046e1b02414c0470086364a412cf9503ba400a00ac16f00291f1e02287c683cf013c0f380869047010c6d1481f870a4e1a3e3c0431b210dde3da837688d711ac3e3481d903a034c06d8d70903b356406b8f38902b20546df80cb1ab1034640f80d11045206e40e881a81a3035c0688d369047357c0658dc8903f034c06d80cd1a7920760ba81771bd5206e6ca81791d6520668fa91f31bcd1f963f28d86830336fc74381811e7d205606980cd1a71204e2e59346901f200c4c5861f1331202617e829d031a12ec16b48038a7a53dc31089909003389471881751b0904ce09d81328d8304f436082708ffb033c6e447f99b6e1fde0ba8e7c8fe7010c6ce47f1819e035469b47ef9df23a640bd8dd08cb7011432d47ed82f205d477247eb82f205d471747e982ea3552099c13f02663a4a3f3c135028638aa3f2c1751c4d1f860ba8ecc81c704ec07147df8b5e41123edc0371f951f6602380431b791f5e02480471e5d075e0eb8fcf03b23e520ebc1db03be3e3a0eac1d503ae07840e98fba83af07547d781d71fa507560ea81e303be3eca3eac1412a711f4e2ed83dc8f9b0c1478a47c79cee3bb40ba8db088d711ac0b8816f1b3113fe0be84ff02de05cc6d2417d8f8e13fc0be47c79b5239bc0c08ef680070ba400147b7837a1eda3e2c1bd023e3a923e0c38520e652123dfd049205914062e58385082a4e1a27dc50109f6111c81747b7817a14d45c145ef85e6078c2f792ec832306440d447b5827e050c0a28e3089ff05c427f47b3810250623d8c68527ad1ebe6d68ee902ea39ca3d5c9dd17262ae48508b908943117c11585c726ca12823d2cfa11fde08dc72f47a3936e5424506474f8702172c8cd46e9859e1d3c374908e84670094119479f823245740b781751b711e6e115822d145d1e5e1168a1a88f711ec9194233804608ca3c6c309213107ae02781eb010d1e2e0d8923304fa17f23c4c5a90b5a29fa248c871092240da3b8c07f010a089202fca5d00be279a3acc037006a00c46b5473f8b9a3ab414885f880af127c02b46bb8456317c81c849f0d661ac42fe88bd0d26099c35d47379e863c8c11b8e328e6b00b40fd471f805600b411946f39d0605d46dd4471881a11c47f5440d9cc208dc7f8431b88e20bb48f6420b86e642fa01eca090f6a00f4505840d0c36281c10589b304ee471c4f08533063627dc4d0903921be1df4a8689eb23fe111409185fd08b2134438c440d940a00f42068a0a862b0c4c18a802e8d8737b4381440d8c3a2822125c37b06f21ab42fe85570531082e3da820b13c210ac22d807906f21ab43799167022a486a105ca09041610bc2d2822d007a282c2e287b52862271420b90d920a627ac1c186c329ae27da105c03d14161714a1e877523cd00f6125840d007a082c501403d807a26cc12585c9037a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58432c816b01aa44bc33380030222058463881650316043a054c4f50b0e113c30980ad007e53dc234846709a60a5400684dd10a202a2070d4f710a10256a7b8ab8800705a40b5842b085a108401f858709ea13b404a92a505260a5c30a8459015a10bc0018559251a0384a7b80ee800731c4174803f001a119c234810b09a60be429e82ad0afe0cf465a8c3718da0744001433d801a0aa4079836f25ba1f5461e409582ca05ac215842d08ce11b40d7803f001a0aa42c384f508ce13b4234855f0cb6134c148833d104a185404a8c4f015a0ac4637410fa4e2043a04ac00d0df2349463d8c49012a329237cc03f08ce11a45d386f881c300fc233846909a64a34070895c8fc7003401b80f30ecd0dbe3f181d1031619a436d836f18c11f8e006803700ce1d9c36e836f19691be601f846708d22ea232dc03f09ea119c27684690abe134c19e95248c77296c51f82b114f917d61d0865a81f303e4006457f99a61962087c295196e31ac64b8c6d0fc6043a06ac0f31956035461b40f987420e9c63b40a9998a34ba01fc5870afe17e401f86f9029603e201fcc7118ce0034154858708ce11a42bf85f524ea03dc0fb914106f6044401f80a902c201749458af30c76316c0e88c8318c52176006846710ba22e415888f48df3161c2bf85f918ce248c0a5858708ce11a42bf85f524ea07dc8a0837b0e3200fc37c4c658606030a491c5870afe31942fc41619246003207cc0f90b1a045c0b0859283a3329c0e88ca898c71784006803703161d9c3339113224e333c0e88ce08df3012c40c463b98e217840068037218e1d9c37c8cb718da449a0eccc630c76076466142e9801a0ba41758d2298e34aac94c4c6d801a0aa49364c6997462d645da834d172d319e2bf85870bf2116c0b2816918cb0a442f0800d1a1631c48948c9a98c718ec6744c6199be07446664c5b83b2074c65f448b891623ea62bc4f509da315c2ad4c5980e201bca804c57a956157a4a5c5391295154e922894a8a9b15342a943318a720cc2617c2ef185d2426301906e84cb24241328dc102f63a22132c17102de365a12fc26504bd31567a182451e59068e2a281a28fc338143f08f5c98a7020c0428280989b17a42f68ff09297158490f855e92470b841758d1c828b248c5a74137828a252c09b8f4a838f0a3c0e385df04c1310e62685ed1885313e5a394f71691313672a85e91cb10fb62f683ec8967102464c94f70965311e7ba85e91ef931162e8874b07b9310e2f58e6c89e713cc88748a7988605044534c439e9a04f471c4c41806600c46a34c3b8b2a0f7261cc38b07b930d60ec81df03a63e025c8c1fd1e2d1f9e0e981df1f6d04ce3f38132909315ec2c083da8f6b0b84172901e819f22cc0674139972229c2099c133109204e4711413b82761ed461a41458286051261acf4b027a050471b4c2f85ca0bac80b47df89761f7a604c1f1035112ce2598bba97df011c0218dde9773127c3aa8a8286bb171c1ae4a2794aa106c5134b9194a2106c51146c38d863dc2265c21913cd084628d8210887b08ac60c42b78b5e132c15b4433887a10dc2198b60887b2db421e8bc6968b1184297943e95cf171c2de8c2095732d1c30f8b4a956f0c2455b856f0ae640cca204ab786123c7482387050ada4622540c61f180529ee0de8fbc94f3166c54885a7185529865628b8f08362f2252ccc0508362b6a505cba103362aea504cb6f08362ab2503cb0503362a52502c45f2095280e5f294eb172d2146428936c93ef17f4983829893d70e044d948ad915a2fba4f0c33723a12746516819b151d27165df819b158126ce11585ad23f104ae04386b7025526869d186b2932b070c151498f970a187c5c4498d970e18845c549879802188460244a988be12a24c2c5b327c125fe1c285bd08620b3c78e87c10e0a436c2f4875492fb0c2484c948492f3131403488cf0bf925de3bb8775278e37b2132d35d04c925be179910892db0b3c06149698bd217ac7f645938b0e164a4b3c3812429258e2e5822d222d23b67f9803c912723b481c482da82e40f414341ab905a06ac7cb81d91fa521263f381331c6d06ae0f081aa8e273d3471c82371e4d040e08188928b2715fc2c985910e25027604e884892ab25547ab49618992131c043495192a23d5a4aeca7b14e2296411a8a3c92b70ed417d902484c7006c00f81fb04c5255e7018f1081ff03fc12b812e9293153c4a44955a3063c324a8cf0d02e237fa3f5c7eb1b191fa66b287e91a85253e72e9004828b04e40a2433f83c60cfa0a2c1451d11252e0a081351d7525262aa8918928b377474f81751e510ece2c483b281730e3405c49438b9e0a8a060c5d3018124fe0738874826f04dc749493d8b4a168c2d38a5292732c9c08f8aa691d3145c47449319eea3b740ba8e1892573444615492984ea09cc04349239696066c552492188be08ac9b29036923b3a547b583c31ee90ef62d883bc8637077418d491981ce024a421c19b1535096e14690e51086548c12d45db8bb6538248bc1e103b2074c7c549139b62082477e49118a5e3082485d03729060902419c845109603f441949099cea36bc0ba8eea905f20bc79e80d51ac520be06c80d31ae5076e41781da812b0c9404a49058456447c9ea8a8a91ff16842cf8a5a91fb387c0b88f1a91f313c427c855e91ef) (ReplayFast.packedGroup 6 0x2b6413b87870bf2127c2d78bf105621e0c38e86cb000e2dc23a7c42f28222dc2363c03908421b1c216872f965a103c28a950f14dd1be6181944c8d8f187401c8421085a2ccc28a840f07ef543c53a40ab8b7e475201cc421085610b4207803901561b1c0908b1707060fdc38490df0df228fa363c0ab0e9e1f5421d87610c661dec397917518361b1ca4684088d8f09dc3c38a8b091a127c2d686c7181d1f561828bbb02aa1494285843b07f21f06382870921be19623a7c3050e361d3c05a919327791d3e182871b0e5f142c292830508761d8405f86330ada190a38dcac102aa511a055c71b0e5e187430d84090ba609dc2fc85af01551cbe30e80b516261714241471b8a2a0c1421d815520bd00e6215842d00722f0c5a793bd0e12437c54986f984564102362cb4f1786174c13b8a930bfa17e42d6849f0b5e1b1c60b4039885610b420786c500722d242848a410d9b1694115860927b21d8a01cc6c50a2a0c140aa80388d8f0c1415882351a2e10bca3446c5963214540aa8a5d0b4e18243b1904921051b0611a8c168c732f0c31c8b1885d32d3c1748b488d7f479c1c28775215e3f7a233c5cb08cd026e04d848a8d57144428c803c8d4b286c20d8a3c8d2b19745a84689a066479a32cd0410aea50fa2f9cab3037a2df207fc5e524a204b407f85fd096e49aa076c0ed0be617a432c465b83ea10d45f2405580aa1e0a32cd1310fd918562e3896c8c272acc5ab886d13ad17d62218b048be703b42f68df482f3110c0bc4597a9ee261a2c9c261029a07aa2c8cfe92909000e00189088b1b000c344454d80061532131c00304c5161e00189488aff000c48c4503800620ca27ac003258911f6001847c8127000c04944ed80065222269c00326150ebe00183ae8943000c92f448f800648a2245c0030a05121e001859688db10dc28a8ab688d3145c28a89c888cf11848dc91ba875b2544397895486870d0c5aa436f96be2aac1d68b50868b0b3c46e43438c422d5a088c11108110cf630e8b9e8647106c576431d8c362e8218dc59b0b4a2f0218bc97720ad0c46181800706d21b1c3668360832f175429d8196835b41a40d64201800617448b4807504020be640483dc85d7300421a8be285d318845a642ad97962dc45fc8ad9052b08b43db41f581ee300a0eccdef1bc209146cc41d182aa121a0dcc8d9221106b65f48435180d05e62208b5c82ef31344b4901482e72ed43c18c0a82c32c945528b07168228fc11487b6822330040cd8ad4821f533c611410b92fe464c5754101823e0c8c73e40f9885e2d948608ab481ef2f948608af481e706e424740ef8fd63602076c0ed1e9e05e40bb8da081db2ac47bb40e181c203b444f8eec81db05cc0bc8db081c3255c7ad40d598564dc45e140ad8b061aaa055c61d166a237c51d40a9800617cc100409f8b56248201fc429007d02262c4810080cb166c47f40618b56128202ec5c31f6100fe28f8344802f027c18b401388621f02007c43f0e9d00362d486be8017186c58b40038016004c01f8c5900a20134001800d0b1a119c0768593002e01741b9800f10ba06b403084170562254a030c01d003600fc233871b11b6128c463405d802e16340018593007e3164028804f009a00342c384f501de02ac02e86f901120e848f8869480bb1b1402e800d006e34bc64a85f51a41005e076803f18b20144027804d000611a46988ce31a3e07d42454013807e002c62c84f509da1564009400f80a2013401f8c590b1a000c2c980ed10ba06b4027846910e621ac00783e523e1004e0058003001a0aa41a180030b1a164c00b400f807e119c23492968017000c22a845b00c2112406a800300c2116c009800f022201942c680030b26116c007837301f231c42c384f50c2a1154224811102c200fc23384ed08d211b4054855b0afe1e14952926f1d9e002c8f7928d0ac62e545d08b57162a51f45df400b801a00dc02e8819218e002c0b186531862484c61940658006349c0068c79074a347c0248cb901e631c429e803709ea13b4054855b1a624a942f4831b19a10186001845b00261154088858d0b26161c2c88061089a37941ee40618006116c009800f08aa044422683bf00ca03e463884f509da02a42ad92a5055a0a4c7678061195d0196001800d1972349c0328c78815331c40b0803f01ee52ac60a928b03b219643f18cb718d632b493885ed0d81003e001845508b604441b3842f015202b4224800f08920356934815f20162062007c03f08d2119c26981610b1a000c2c9800d18e2035407980e101f21be46348d2118f6042c90b92b7001e32940b18c48821700fc0068469063a10545a98b8f173a2e7c0788ba081c300fc234846709a616340018593001a349c6988c79074a1be2054c03f08d2119c269858d0006164c00680a902160e840708d2e821700fc26e40a9807e11a423384d3000603846984065874a01940544017809a014401f8c5901da21740d6846701de022400b894c81df03b401f8c5900a2013423384691206251c4af8acf0359035614a8c6d0df232f2054c00d074a0bac07992b880c305842bf87e2800705a400180a901ee04440b0857f254a31c414a803f001a0aa42338293052e0184946831117561f8c35240a982d2000c01f800d006e13d42768c7101520de42ad8c572a02305408881cf03e2)) (q (ReplayFast.packedGroup 6 0x23b43824187800e00dc0c3842b28ca103c0da831b0d8e133218dc421085610b42078b0d0a2a03fa0dad465085610b420781b50636113c7508df10b6e0dbc05d848309522a5454c8aa312fe2a7a18dd46508b210bc198831a89531d84319876d217612a218dc8e906350cc629c851b248a156424f833112662a5454c834d153d12a64dc89b5135625fc4d74331926612a424141b5a8ca1084215842d081e06d4227837b06f237c406282db14c2282421f8e1b017a0f9470982cf17ed06d605d9465066204e40da8a9b15a220fc4d843318a72146c19892450ab21e1490e84ff158a2b5c5568ad307ca0b3c05e8e0e89ff02ec0da4187800e00dc210842b085a103c995844f030d12a62e585c9163d061ea4c893d1d5a4cac217946501e2127c4748187099a03fa0c3c8e9030e0c6e49984fe830f23c4a4084b6806f00dc0c3842b17861084603838315f2001c2078a930b5a08a42548c2b04d64da461185010e060c6a280c26b0b7e08a41c1911b0dd619241239151182e06cca128be8895300dc0c3842b178610846038007081e0c6c2158bc30842301c2d6838315f21c1438186d323c6308c16c82c711ba2e3218dd39b17190c460d9913d17f1061e01b8421085610b4207818717462c5c182871a830f00dc210842d030e2b64552843b0ec21c2486f911f2081061e207818707064cba0c3c037084229cc81c90df0efa510a01bc18708560c442168b190a2a103c01b43118952061c188842b085a103c18d95110a2a106c3668a2e86372bdc18d947f142d12a62108187062210ac52c8ba4830f0c44210842b085a103c0c38a0b0c36278c5ab8b150a2e10dc4f0418786221084215840f030e0e0c2d284a8830f16940c344a98952186c30944a9a08e186c2b885c5290226e20c3c61b030e2b5a19bc337161212a459d43378a2a47843b586c922160ac45bc833727c9130e28a850f16510c46210842b085a103c1888342896f270c89b803c8687087447880ff0b4a543ca40899e8623001c147831104961162188c40f085e133217bc2030899087628b8515138503c6a6285fc80b317048ba90470eee2a548f18a308073016425b4037aa1e2972003c007007200dc10e8421085a2cc45ff8b7106d20c0c0ae94ed29aa15a45e5842f17f203c4601421d884210b45ff82f708422f2c56c842d166210ac5d1840f0836300c5b882ad0a4e02f421f8c2511e60c4201bc039000e00dc10e8421085a0574a7694d50ad210bc1a1862117910d0e43b83430c4213dc5fb43438c422dba01bc039006e087621684210e5d00de01c8007085a0bdc210842b085a103c1a18036836b106c0c3d47f13f900de207842d085610841dc8a610a52282401b8a9b08362cba01bc0bd087e1424181836906c20c4436886d7006e0aac88d86610c6a18844968ad7023e172c116950f22ca083c0c38249036a087443343b98c422e821a1c50901fe0d0c1dc950f146d0ee629388f10b4a1424181950f1446297c3db83810b9629b491f8c2508be29aa1a1d50f148903fea878a508073001c01c80ff08562eec2078b8502aa0ee207fc343084210b420780ff02420ee458340ff81fe0d0c285815d07ea14a43a74343868610ac2078b5902aa4a021a1c70921be1c14215842d162e142c5ac85270cb103fe215842d01fe2d1c5dd80b506860bdc5f04343886a047c3b087030dd6454420485cd0aca508207fc42d05ee03fc210842d081e0d0a1fac43508722d921a1c343147e16b443e434387061d5c55a86cb16c903fe215842d081e2c5c07f8bbf05ee0cee56085bf172e0e1421a811f1fbe1c0c88d86eb067608b49c385e7049103fe34a8b5909862e5c2c891028073001c215842d081e00e407f840906860574a7694d511ae461c8a3842f0a420fd4382870921be14045818b2112fe2cf2280c5150cb10d0e21680b505ee10ac8c08409085a106c5c98501162503fe01c8007085610b42078509068653b421780ff0be21b343108a3c81ff142407f80bb10b50d0e003842d06860bde22485d705ed0d0e01c8007085610b41a187c10faa37c4217815527521c2486f862121222a8a3eac621160a2a8c3788b3e8f8314a43ea93c30f811f5629487c106df10d421c836e8f8314243a7c7c10ec10d0e01c842b085a103c1a18b0b152e0e14365c43521d90d0e182834308720da40aa913907f100e6003842b085a103c2b48695007202d43658b13112a2c82365c0b50a2a1b2c28a85a50d9a508453146cbaa1e295a34ac5cd08920bde6f8845905ee51c40938f0500564bf22b4c2770f0e535414694a1053216bc3b88fc680731424215842d081e00e427f80fe8a8f02f434286d32206151c97d44ff8b4a1b3450d9421146903fea878a328073001c2e686010856103c34a8df108b246bc80580ff007213fc2b490f6807300e4363c43508722d4234ac5cd0856103c21780390be31d842b4c7050e12437c28485290cb100e628480390d9e42bc7ef94ad0ae61a5201cc0390be215a43818fde8be300e42d38a1f083e293a01cc30500720da4293909480732aa42808b50800f108401c86c717fe301c540842100721b1c603842d166210ac5d1840f000e1de445e85f10ba609dc3c385f9093e16bc3c18bf08be32cc46038bff0d961164603828f0be22dc2365cad90b8a1d3a003cbff0a4a54345e585d12886) (ReplayFast.packedGroup 6 0x1542b0837906f61ab202ac0530bfa07cc2e887510b0203243c3827f01e21c6422d4053897a133c02a8053291e01641018b29093e28dca478c5f138501662688239099e02a40298105097a127c101948f0876016458b8afb16222c3c42b85a301f214c418485c10a1e01e422d808706ce04c406182c705920b340b98a97234e1de436a88bd21b602dc23980f30fb505ce35c812318890166054805902e6014c101948f167216a425e8b410b8245cc298838308761cec51f4173815210ec20984cc80b30e0c054843b0472014c25e9465291e2c1c58085a5082603e422a818700b102a6029810504065194a478b3b16322d3c28784bf1611014e0548105047212f426784d128ca523c277805300f2116c35685510a96092c05680930556311416b802d038d014e11c80a900a60c1408284bd093e080ca32948f081e03e401b86c5087605cc0aa83f882e71c1445e81730c661dec12742ab9bca140c0b6424f849e45d4360424f978645d45da40a9899e12f402ac3ab1d6a535a029c24f085e041411c84bd093e080ca32805308b603e41fb4053849e10bc1ee81050472133c25e849f040651941b3837b00a61ab462282c7015201545fd8c0717e62dcc2968515140901561558b6900aa2daa155c3030a620d7c36890e1214653e439c8bea81532e745d28b530b823192029c23909a21c640a3824f07a613bc054844f0262155c1ee948f0406133c08282c50bc212f400083bf06860fac7ec8e5301b2062c0ef86670556444c024805307da408a1a1c23909a21c640918105291e0d0c5d142ab87d63f6406c87670f6a0aac80c424f84721344127884908b2120c0918718849f174427785f9049e0e4c11c84d1097a1164241871925fa45b2127c5d1090e0f6c0a4824f09d90416101948f09de16c41c585f1031a080408245f18b6210ac76043dda91e13bc20783dd0b620e2c760820108a90f76a32840f097a127c1018455085e0f741fbcc0717e22fe431c8ba287bb103c22a842f0bc212f4000820328ca105c45f8b9b173a29445d291751512277a11cc4cf09a212f424f820328ca523c026804b00d601b41fb823b047210bc2f883dd089e184c3248659082a105c460465990be09a2324c85910a621ac432886108264f2429884610a1e1e321eed48f0406127c11d823907ee10bca3285f1009a174402883dd06fe12f422d840f0c92214c43588610b82411a324c45b081e523ca328203093e08ec11c83f7085e17c402685d100a20f741bf84bd0c923f7c3828633117a1dec8ba88cd0f062502324c91b123e230431cd4c922e918b642f846a8b1f17242c7461392a6238c49b823510f117c644088eb127608d44ac45e78b9a071429c82932811175e4878999115e25ac34388468b23172c4f5458f8a5e06f49bf4583889211522bec449090515a61358eba8ab3047c05545018b96207a27fc435111113960aa8385096f461418487010d0112a62238482891f055421c83091939120e07884548867458427a43f7809a45da1fac48f025d0cde2e38336862f139418b43f38b5e174485a43898a5a11841848517253a4e2c91f876307e642ea0e9cb250137026c5938a350456074c590850915fa0a0ca8786b3081e151c8d18b1a83a728d44e08afd01362c9c1c485cd0bb217540e98b228713145c04d8b271d4252942178b1b02aa0c241b7d0ef0ae619720e9ca99163e09aca84409b8136074c30d8b23238e4c945858b1d138228d411588e52071074e57e8a351532171422188928137187459040998132026c063418588720c2429a80bd205a055485381850d661ad487780d90d0a1b4c32f838904262374881818903a60b8c09a862c868314dc6e994a70ab50cee38c8340866f11841c28309209e48fa198c4610b8e259c3aa431d894a0d3218dc5c7037a542a085c57d0b1e0eda05dc2ad081e10b4215842101760c6c30d810b08761332085c21d02150c6e23486090ec6412481683f682c303c40b093d5000d0586210842d055a103c07f84cd02c10bae21982ea85ef10d421f8b6c855b03e4003425d978e2db414a8bf483eb05940be41b58b0609720bcc2cf002503fe5e6817908762f3207cc0f10ba645ec210842b085a103c9ea81b504ee1e1c22c85f9093e133c268836706f623a4043816922c6048c07c805f066e0fda07cc93d11d218243b1904901f240b407f40f981f210ec0bc40f9927a23a43048763209240b407c41b5800e1084215840f036a07d4156842b085a02ec21782f70c36055431c42f790b62c52156c31d174907d621782f7127a23a407f805f0c121d8c0aa94f2836b001c078840f085a10840c3842f099a1084216840f02c308740b04187885e0bdc3c3849f099a03e20b0c10b0c360fda085d50f14e103e647485a5096e42eca40950f0ec615c4a4f8a7481ef2b6420d8c0281e3001c01b8421085610b4207818701e203dc6f8844f248a37c421790e50a72519450181f500ca03e45d1833b162d03e68fb85d517660f94373887c81ef519429e8421085610b420780f9089e3a842db8a03055a0fd40b080f7070a0cec2cf8905270903e6a32842108561164156840f1406196c07c810b290903c60c38007006e4cac756844f036a12f407841b5a656113c210842b085a103c99594991d5a5194078849f18d20ab48b9842f01f205847b88535046a))) (q (q (ReplayFast.packedGroup 6 0x1341f884150c910afe215823b057e0c7e2268454857f10ac05c83bd057e057c4b942bf808201ac00f802100e20df44bc82be836f1804131804081db074c08f8810808303b402081b7130625ec00e801b003e00848ca84430a6253dc18f860d0eea40ec81c87fa863f013c02685b70b8a170c41c890304ee13b413041b781da012c02681b70c3a22bc22180bd216e21e41b48303062e1fdc36a86cf029e15c493d42178f92080e3d88778836f203481c86b3116a1a149eb87d0830b266447588b5090a24ea076c04101d904064b581bd108d03b60db801b003a03b422c844702b6012c02687f881db0614080935f00960134038840901da06fe9af895f00a2007400d8449088e240c493815b059e0d340aa85e91e250616010801f003600748ca8101115218844574101820222bc22c845b085e111c216842b1122214c4998884820306fc9af8459088e040448188fb11de118432e8509121d040600d801d08b2111c0ad842f02020b3c1f64101803600740ad935f009a247c0aa8309070a497438187090dd619840808184837f0144026844907b106de9af832b036e080c028801d0036012c02680bd1bf637f41a981bf1ea5080e00e801b0096013440b8339037f111c0ad846a836f013c0268243036e22743e2888a836f012c026845d017a080c08f8d98830b4d7c026806f111a20c2020c1bf008206140db8ea3088e085ca478852842f22440e285d91d5a4c149af82170b36259442081bd063d085e9828217063f0144027804d1d4a3ef466c8fc0842f3a8c21781c50bb24c149af8c3f040720840de88fa836f010445a81bf0082186c0db41bf808222ba0dbc8b5115218e43434135859e02f46fd4041830a080c22e80510082012c0268791063e26641ad884708a625ac2e081b71dde06fc4879417059e1de4762900921b604d441a8754837f085c028804d0bbe0f8422281bf0cb10d6e22e8051003e090c1ad81bd0bb625aa22ec051009e012c2c5435b84860c7c4cc80510bae0b641aac19b13150c7e028804f26be4c149ea896b121e211c1678a7a842320343e882c312b1080e0c28211063e080c48a844306b5080e025804d030a080c0288eef08ba0d540ba8ec488bb012c026818504060144235801d003637ec1a98f5307d311140ad431f830a0c7a1adc05100963d4c1a7c5f108990c7e1df821100a2012c026846b0406053c1f482870d6602f462e8dfb069e2f7a108c21100da01ac025804d00de01c43164211888e3a8a0c2c06f00e206149af82110526252a108c1850a724d7c22e85e7042252741ad828d11d2197448f831f104d0d6e22f846112810d46287865c863f17240de86312125061622e85e7030a0c7c029948f00a20b642f8835108c20d6c236c40f08b50d6e298835b03a611b4477435b8a62505c3bc8775215e52149d1886086a3184c47d8799123d0c7e0c2845d0bce014416c89710a5a1184a4780531102245418182930ac2127c3aa872325ea1f420c2c45d0bce196c30d8293063e14dc4b884610a6a1e4c2b0849f06a2090c40690390d66436c9d18755110224540c2842d285e111449d435192e21184426927922921c8c39586350fa214d4028804f25ea084c1ad83511f890c7e29a806f00e21f44149855328122564440831f1019196e4c8874111b6116c207842d084221cc49784370706411c8d485c11082114c4b2464982b609a222ec45d00de01c4324845d0bce262c4cc85b908861966449880488bb179c22e89990f92014416c896b08c2523c0298879121e517c3bc941688bb14e41088953052620142b0845d0f91179e45786590cb61a1c45a85390422225c2f388530d2a527411d888b0b4630fc4484695910a527449988908d0f014416c889d22ea1dd485788af291e014c429888b1fc217c44484659915e22a403780710cb1196e03780710c7222a445786598c3622d4324c29326be252a31cc42f265622d402981c88c27247c20a886a8be3108422d458b9bc23ef41aa8fbe89db0144026858b1875133e2dc889288a7014402783f78a6e4c8a1f6c0510096013441d43e98f421f4441687a8831b16cc0c643dd888653dc4c743db888653621d9c98f1719039e07380b0875716b49d84393888e1aa21a1c5332a190c962e086d4862f149c181836906c10b3654782c5855629c4162844729da37c45158a830a5e08b40de8a49017a1edc1098a650d02507c9e842c988c240cc8ba42c5855629c416284450ffe02ec22a42c594922a4453294170ef21a1486d82c5147a0b241b99185042a50242b0853717710b26a7b8a90858b1454a0b877520764ebc181941728aa1de2155c2ab152253dc164948f14790aae1628a6502ba28ac84d82aa859329241628a6528ca2a4420a8515086e055432e83e90ada411a162c2c5152214cc02e42c5a1360b1430382c9055628aa164d4d527aa2a0c524888f08110b1684d90c1145653549ea8a8314921024184850924a90aae0aa87ff0486424435a86330afa2994867925c849f001c22942398282036439042039eaa213c76341f39e6e378c0b88efe83d721bc0b641c78b5a0e0c2e28229062d061e0aa82d082e7145440d41058af60eca07cc143288903ce17f81ea81870e2c4ad40b78126146c99040a99e8a356c1928f4880b3155c22d4055882e4782029c5d100a61d442c080c90bfa) (ReplayFast.packedGroup 6 0x41dc1d442ada3860fe418282ab84c62c6415581d300160cac1468a9724822c4401d8a328557098c58c800b14662bec21f90390d661a143698547033a098416784471be22c42140c16108b5098e005861d162d002e58b8263162a0a040058b1116264f54a328a97161608b43db8afa84c72c5c0058b1108c22c4c1318b1929325274587826106a22bea131cb1300a62c2c0058b11088245d43ba903b207228ca005cb1300162c649ea89bf00162c642ea8a3304c62c5454b81c505264fbca298b0e8017098c0058b14842f006429b812b00fa085a00cc53706f20062140c61b1631098e2e7826316325294029826116162bec1848a33265610bc0aa822b20f24972131cb1705b24b4423f8b0f0b46117c89e81b300a62c2c1408263152d0a0625e878684c714cc2e190930df6093486f83c51d7109864ef8261173e294481c86b30d0a4f5c5a9426184c2098c5d24261a7aa098455d4263974614cc19e8a512072437c3be861b2a1a2e840298b8e84c32e8c528824304c22e942e28a0b0c3a2e7c02994d3112509865288ba30456277c28b90390d62446c1318261173d098ea328b8f023e434c05581b3174244f4a478b9d16a650145864261877217345a9903900761acc5ce853b1be210bc7ff424b8b9e08ee0be91668037006c2414225803612a210ec01b0af902ee00d80ba806f006c01b40f1803603c210bc01b0675058600d81608423006c15641c980361a5a095c01b025506fe00d8960836f006c49441878036140a0c2c01b0629060600d824a82fb006c3dd41578036193a08bc01b0f29040600d878e807f006c01f40ef80361d92064c01b0eb9026e00d873c810f006c392407180361c62037c01b02ad01b600d90cc80a3006c35b402f803600ba027c01b010d010662a8e8a804339c40ba8daa803f14e4245401b8042007c4bd801b115e013c10b9416803f006c457804f0b86007c020836706e61be443c4021804201b4027853100820dcc00d85c3003e0d9c02891e7017a1de436a86d30c360c0c1b18873059e0b64435406d8fba007c027801b009b170c449404b8eea40ec81c40218042228c00d804f2a0e1fea010c61d009d006e00d888b0036013c487801f00820d9c02880bd0c3a186c481890706e60b640e988fb06060c9200fc01b00dd007613b82608037014402683d9003e007400d83e8803f013c305804100a2012c026844f088a09a400f823b0716203c3e980c90b6e177c010837329ee25ea010c04f00e2186c30282c50c2624bc45488410f8608a41c4401f80960134134804108d6013c305806d003a006c010880f003e0dcc077401f803e25ea010c051009a0a44622401f803a006c00f80210c3a181c4939195097e234a038c355108d01be0e4804e80c336f40bd8ee6809f0184027406b88420e4a030c04100da01ac00e801b00de01c4030809b06e65274756932b089e217c07680ef822e039c0b640ed852207fa04dc04100d601c41be842d013601b4035806f00e2468c42f409b80e20104030806b06fa10b4026804b02fa11ac30881b702da0a440ff941a80c3018429c93d528ca01041b9935f06ce03bc04d8447294a108427d90a5058216dc1c9855b0602053c24f80ed113a23ec41880bd087e2bba076d407102e208421f896c81374d7c0c0809b12d622bc487810111a9026e9af818510d6026c3ce885301da145c2c241858a2a10540c2818711162d1438294ac830f118420a85150a5a25f4a028820830b012c026889d11f620c408f8535017a312c4be4181926e247c4488861043a501441340ef80c214e402083730c02006c00f80210aaa0a4c751902b03f6122a030c06b00de0894038804100d60df4216845500e201ac036804b009a01bc223885f00c20a44235406180de111c036807100d601041be842d10be11249af84db0c020a64308826302da041ca0d902103020184077892f070a241a0c0c941123e1fd40c387b880c3111c22480610f7a1eb43d487c3063a1e82030c447089203bc497898b120e25341558061081103be223844926be007400d801f004203bc0df919481df1294310868c809f0a04020899901de10bc0c08373130614240278915088a0612027c04103020dcc4c1880f133222d4077828111d616940368051003a01340278971059e08441ad83a3057e127c3c3884d022e047c71442bf866208ac4064211859e010422780510096013448e8e1102ea3b52027c051009e173c24d849f09761f4410c8210830301040778999050223ac0108071057a06044408417089e0f841f28991110201ac0288071116a0df416c847f12e2256416782b12031060614088eb110201040778367122a111449d94af116903be028804d01de0f6448a40ef916a007c025804d00de05f421f816302be20343e881a90fd203bc4a2823703fa37d414b818085030d342158041057e0d4c44083e1050224ec20a899885030d34020806b00e20afc1a9835b28b20df4140891487c3012c0268930850322d4036806f1322013440682cf12e2114c4268281023e15a21adc051009601347b48ed302ea383a1a9c373101e260a1a6c999057e26442f485e3085601041b38051009e0084401898308aa0dcc21788b511020c0c1a6893b28b224544b68971093214dc25c849d250604121a6c041057e200c4c18373110210ac00e801b0096)) (q (ReplayFast.packedGroup 6 0x25604a82e88183030419e4355808a208a1a9c40f069a00dc14c819504c60a3a1a6c27d06990d467618df902ea3d421a6c27f00e2116a1a5d46f1d910d2669d8d4d02ea357219ec45b0677098c078433582c2115a0c6d21b076e0ed40c68494865f186c16643258a12029a18ac0a70a0a05541c2821b27e212da188c49d25a6125a186c70f0d26474c2f5887085f7354c0ba816f1a824c5c6ab42b98a4a017214dca5d152601545204263a64a065413b94910bfa4bdc8e38599093e014ca4782630536084422a842f057240e444986b30b82170c45e8bcf23a627b2170c417226e520401e42b991d2017c115950f2072105c9d986b085370a6c170917105710b864f986bb17a90ae6220889284c7523c029819504c62a4c54289a50c76299c53e851308e6453431f4263a91e014c0ca8211050211541b3842f0572017c5278a5504c60bec52142b985c20ae45348a4d14820bee181861485c329dc89b8a38857345d43bc877521b618bc02a81d30eaa28c214dcc170d762862033c45f0b4e08ac1c0872d00cd05ee116852f037a4524a03922d0e5605eca3641958b9a3a842238194818309fc0604195a91e4f54a4c829b081e0ae4170819504c2160c2d2841715362ca40e9909308be0e04178c9630d610b8615c829b291e14f42098415032a002a15cc29b081e523c2e68ea1085e4f54a4c853d057206542c182e123f61f3459c8aa50016117c2d4881285c3074c2088b9685734f5456c90930d62446c18a8bcb06360c448b2429b8b9a3a8414d82b905c211245e542e18536523c2e68ea1085e055481686b50c660fe418a830503a50ae62e68ea1085e133414d948f27aa52642618315158a2f1411685a320a10a6e9ea85cd1d4210bca4782b905c215dc17887cd05350bc6170856b27aa1734750842f291e0ae461f88f085c3523c2e68ea1085e4f54a4c88690536130c434828320a21ac42d1841f15a10a6e9ea8ad9023e1734849831b05361ac40d98565227a14045fc42b985722a948608b3085730ae42668a9a8573047c18d84cd05361dcc59541958b621cfa060c27d00e100de01b82931d5900de0608195006d065ea6a819684bf16cc15c4231864a158a07ec231005203f412f41b1870625da02cc47d036100de01b80590bf906560608195056303c422d419584fe088403840c1852609dc2e99167264a13bc1108223042a1e1c24f81170aae12f40609161024606d491381950a9a0c0414090b708b2116c21082b1085e0b4429991710586183405f877928b62fc2168cc17001a301a161c893147d0ae615c81bf27c10afe20d8a56821f043c60f42459ca2391c1228e26836b15ec0da42b389ba500a158cbad14b60b0c4f2429b8b960932127c01b08aa001c210932701fd08e60038454840f0bec94193090579077614d82e10565067e02482e5047105ce3f28e32827f14942938b8c823b4ccc2b98575281d027e04f8bae82134824986912a81af17741188486814f0c2421c815506dd02362b9857529750036006842d2916027c0468a8d0a0e11bc3c48a930826028e30487bf0ec5023604f846f0f1208ac0468a131852104ca40408d801a141c237809f0f12023417a8a18811b08ac18c93d90342141c11587150cee1a3c8a587a723a653441208997095e12c4084808c813f2f0c287845f0cba2d6a033c22b2295003608e80670b5611bc02f800d10fe21ec4e48513034208ac04f80a322f253440f0808d021209048ab868e814708ac0d085130b5619e433d870f0d261dac23b8241074e46cc5a7408d8342144c8978647011a081c8ab8676811b0234053409f87060bcc17682bf08262d3a046c08d061a0b42006c46f00be0e0c08e80670b560ac420880d7034220fc1528349292e003438e803101461b9409f89970456027c24883c10bdd035e237805f08220ac42888305023a019c2d587cb0f9e286430481730ed61da445e86c90dc2470419a910b027e067c04682f101ae449208ec11d00ce077438a91d31391077608e81dd049e0c2458442f588261b32127c50708be18da10dc43529cd047603381dd049e08d420885ab060a04741b3842f0435093e127806683bb019c0ee82ab049f2f0c20a824f13cd07760ee8067169e104c4e4824fa9fe46ca0eec0670f060d2c38a86ff21ee10441c182f5060a16ac08e82ef01ae0774953864d0dba093a0eec06708221e0c38a870f0ed246cc5c686ff26dd019e2378a4114ba0c1420887890706019c21781dd06961e0c17a811d01ae1c5438e82ef06ce1bfc37290f706b204fc9cb86530db6086c127d36f06d9086e29e824e83bb29045268a5d03ba1c1487b86e306b211bc3c4813f272e195c37e82b1070610441d482f3290a4b820eeca5d0a2210441588305117a1b248e0832f03ba0bc452e82b10a221b248ec830508220cbc06b806708de1e24403880b08be50fc29f8357225a2a4c09f86e1226504fe1c1841105620d6409f83a880cf144452e841105620c14403880b0ec208d410d94970e0a1c0c0ee82f30d921b8419791d906b2035c09f80670e6614fc8968395299612d2168c38304560b4414486b30d6a22f43199037074e0fea198c3f517fa486a0e3c43b038d0c962cf85a10b3a294a18ac44926550b66934812f025a17941db83b50056020c7b742c5815e013a160c38108c2171c37442bf8b52) (ReplayFast.packedGroup 6 0x2c1c2dc90468017001c2278561093e1084216842f0676103c05d82d100162eb459c8b77182614c42dc80be801708c429e81ad00160c142888155023906b622f8383046a2d2c5838a3f0b7214c439d419d821a067421080bb035a3cfc22c900b1bd605940b88f02833b001c0298421085a043421580bb02f211641bd837901e23f9c0db85df1fa248f40b485ed1fb6393c1d28bbe82f30f6c5b8843b1719043600380efa7aa03c201dc5c702f100ae117803b021a10d4237803b021a08bc28480ef00560674a6a82cd0456169c1c280a7207219d45be419d821a08bc284802b014e2aca086c0ef005604340ce8b6f15660a2e22394ec833b03bc1218225033904fe291813e833b04340158b6e821b03bc015810d033a090c112802b01de04340ce803b087e2fdc2ea853b045a3ffc3598282833b06742238ad729aa2fda0ced4ed1be22ba2086c03b059e10fc01582cd20724d9c1b1403b805600ec5b1802b01de00ec145810d005603bc01d828b156614a418e924116fa17cc5b7822d02f60674820431d80562d8a145c15d16c500ee11780ef0a1200ac145828d063a043401d80a715ad00ee117831d01de0a2c146802b021a490428482cd014e00ec5fb431d81de0a2c146822f0a1200ac053822517910a2e11780ef0a1200ac29e832b014e2f242238238827f08b409f422f8a5203bc015822f15ea53b45c48451088e300a117c24300560b34077822b045e2f942e5811f027e307c6f885d50a7610bc14581b3093a0b1c2238c0320820e1487186b085170b3411583e1170504fe8dd817b037a04fc34f422f80562e2422883911805089e18490392796437c3ba95028407080c1a1419d8d6604fe2a294de8253239c5c440ef80560b3401581290a7a0e5406bd0390f621aca015c61f0056188454980d7048603bc603810d17d2047c29e839506ae04fc055869f0d421b4c32f86ef062e06248ef8b4f029e25cc159413f8c3e00ac31083dc811b023426b40ef8c3e00ac310822681af00ac30f86210a7a035c60384510729035e01586210c3e2be41458c23063a08bc29e841d07ba2a4c1ca838d0c0604fc60b84230b66025406b818501de053c217908326ce0c5a09fc61f00561884549822b027e14f41ca841d07524b34780814f17d20d5c84185bd20c21acc35886550d0a1b4c1e3819c8753141c22f802b0a7a0c041878643012a438418b842f019108be30f802b0c422a4c1c686030bba08bc24385b3182e12b42fd431d88424f3430f8621005614f4159859f17d216f41c08a93045628647ac868127ae2e32145c02b0c3e188429e831d152608ac1ca83a9248e0254285830327221acc145814f26c10ea630f862100562fa4252853d072a0d5c3aa82cf0e5243841b1431d8c3e00ac3108c07044f11445c6402b8c4200ac0ae92410722123c252817b092d00ae3108483085e111c11382430b7e08b418e8491091e047c2ea853b21ca0a4c015815516e20ea47ff869f049100ae12185d50a7600a43108491023e126424d4029825a04bc040802b005241fc188449b8a76175473f8eaf109621142a28311265a4b647704499823e08b42df85ed0492513c34d431d89064e64113c4470c4214f42488499091e089c146831d06b22dc480583b10269126622394d5092f2ad42288ad889232d942288bca891f2fe42288b7e863b16f418e8a4b09171684242c22b09fd089e57582271569120ea76801a844f0c7456c41ed83da089a23ec6ed079d11de21a846f8b964304302845288a3151c3598705091d0d8e05e852906c606742a1868321461d521ecc3eb07420e9c71b4397a99a30a21c8c445003504360868421088a0e5c1c8942d07b24bf4228445d8842283a086c53d084211149239249021a3cca22bd4610ee9114e1168385209a464c10d441f976a09845ac8b9706120b3c21886df24b90c567a18f0702e237ba0cbd26902d904a650b861d1429040e4218b2e8133066c4d8401395c6004c563812915be51942298ae480272b8c0948adf083e2b94009819515c1004e0948adf083e2b9429c8099157a004c56892350b1251e454e841702522b7c20f8ae50a7248d42c49479153a1454a878a248027026455e83e50b7a04a456f841f15ca104c0098df115ba05e4557401381322af4209843507ca17842da85bd02522b7c20f8ae50a720efc0788aaf02f24e740098add0e060b1c2ea86eb093a4ee40cb810308961e7a04cc12915be107c572853908ae2a7404c8ad1086a0c1418a8aae813304a456f841f15ca14e430083bf088e524c6f88aaf09e2135456e809900b5115e094948f15bd04a622b8ae5025208945684129955e04a405344578c3a2b8a20fc45715c2014c56385c30882523c54e8353083e1afc568441f883e2b8a22bc61b15c5107e2298ac70b86107c0a7828721be1df41eb8aae88a7014c30d8ae0883f10849248aaf158e505c3ba903b207228921fdce2d02ea362a17dc2fb1ac50fd66158c1f171245fc57a43ed818217f21f4c3e90bda17a46bc43e99aee17ac6bf43e1817a2e221eec0bd17190f164898efe8783393472482091b150ee6209841505550ece20b841504c10ea65398ad904d6300a1cac3b329ee26321c4cdf70bda38721b7c9c51255007e300801e86db0a4c751435b806e0a621acc00708b50d5e1ee94db07650ba60e9843f1611)))) (q (q (q (ReplayFast.packedGroup 6 0xb9c6fd407d803e0a64a099251010644c41e387e103460d2a00fc0c500fa505200bc0ef0656010414c9251002e0f0c2354017a1ca0a640e5832b24a207142c4857b1d46111c077853928123ab4425884502be005c04e88cf18a6007c28d9211076e04cc0c04041a1ca0cac0208ead0a723a8c0e292c9088e16dc0729065042a038c0b0813e81cb10bc3c2821501ca28745558ab309162ab20b0d185287a1a0209fc13f041a2d7a09fc477023e2dbc5b581bd0751039605e91851b861a0c34086eb2076429c1438283158a2b4c0b785772331038e21780e3159a2ad42728ad881c7038c5e58bdd0de22d92071c42f0756047c1d481bd11360ff45fc404181d2010405a80e3052e096a071c32b07d60cac00385d90c0249a40b687710f660a5c07281e6808303a4872832b04860ee40b083c900821ecc09640418f0a11ac12183b90f0a211412190651d960974209829702be4c7c0ec80411d6e0914066817501c608dc74e40e98a7a001c22d813f01d23b5c202413f8a7a00ac927813e880b00ac92785cd0a7a439409f85fd0bf20bfc76c41e783ce06d427a43eba3ae1ecc9f343c9888e185c30c8589284507ce00383c2827f0cac872802b000e0f0c09f83c903e626744e989cd139e169c11583e18b8e13fa1e4c32b21ca0f0c09f8509079107ce10c829903e63aac13b83de879302f40538de3110e08646fe89e913f20ec4339413f827e02f46f18451043227fa09fc02b16fe2d945b88a4b08c2171c09f838513662ad48e38b5887732f8405a8b85052a306a1d5caf5183e0a545c443a99d4a49447e085ed1f690e9605e8b62872b00dc96343938a6e146c2d993e10902063c9ba943486db10ac0b6431f80a60c7a192cbe9072a2e3216ac02b0b2e2ffa09cc39d027106060b1856106f250dc15e875901e20ea44148815030214f416a844d0c163aac7658917064a18943c08731225e19b48958f5e864b0c8c1dc88f104c204e45304323a97a2cbc20b826081f7057c0a580fa857f08b4578423582c611aa065c52f0b924d32052c0a50196401c1d18e5a81970e941d08e5e814b253c809408b8116032c32280a4844b0afc112802b081216941c0822d08ce508408f85cb0a720efc11a9409064637c45be8bf7087e02f4035814f15dd0c8e2d280f1088e2fdc5b78b2f0baa14d428a8417060600a4648923e844b0afc112843f156508960158225005610242668ad7294a16dc19142258812105c2098225157e2b5a191c5a50702414c11582cc857f0b340158409073a08ac15f8af721b2523ca8842bf8b8616941c08f590eea505c5598441217904e601d861b0b7a16941c08139057e29642099052857f04e420d83e50b7a00ac05a85a5070214e415f842f09be28241608ad321ca0a4c8299409082e2a6a15fc5390b4a0db4a049053082e104c54d4139883616f41c0802b027202d42238df10b4a529455f858920a6413c20784170726101454f814f06024ce209cc61b0b7a16941c083e120a6105ca8893b702c6186c20d802b04560e042d690530506103c20b84130d620eac32a801302720e4c56a8a9b28ae2b4a09cc3e12a22515c191403b859a0afc20d8a1d08de0fac2298539064a28841c083e50b7a28b421f848f02720c24209939d007643243818a27058e1bac2ea83c9093a431425580f1089621143cf448f859a11bc1f58453057e0c9420d8a2107ca28b4a528abf0baa1a94513846106ba14b49d186ec88a70afc166841b005628a2192c2cd08de0fac15f839128ca04e420d8a1d08a228a215fc2cd08de0fac2298a5b143e0e44a328139057e0c945214453859a11bc1f58a4f00ca287c2df845304c208b42238df1144e1edc521446f859a186c4e843eb945e106c52e43e1805612ca1edc5d929490f6605983770de50f1e8468eaa8787402c22d43a9a62e116a1b8c5ed1f910cd6224844516e22dcc30e861b16da014c5b7422595420d4c55141c9844a0dc44db8353137207244d7840f1376186c4de8539135610fca4789a9082a0c0c4d88447214a0cd46f8836d0ab60d9c4da849f0c290dc64dd83c307510726112840f13760e444d88413082a26b44d4845b043a082c1ba8371137a26dc0e4861f137108964dd8225137a0f1c30e89b6878f08941e383d91372014c226801a87b308944de861b13750f1e11289bd072226bc2e1844123ce1dd481d9039133508961e3822513610f1e1e189b728ca26bc4dd89ab087e13321e1c9bb0a1208944d880a713550ea630e89bc824f0964093439595f21d7c611436386c636420f2c1e52466374a191c32318410df60068a7e86c7372c1e18dc686af474c009431d870216a44b142ad89720d0211ad0930d661a1410a8293041a43948c28b7c8463317c0d085130b5608ac35986b1117a19ec349903722f25344438824105da077c452422f83421c3c349890a844f14c411341b7a2ce17f49268104835b055421d902d21ce0ab20cec08500fa0df20cbd1d7032d02fe1ec83eb1ec20e8c71a400b885604340ce800708420cec217800b0176301c6018b710b7242148f3400b800e113c19d842d085e103c005851b27de157c29080bb017e2e346158bc3152647ac6118f71070608ac9ee40bf885e02fc5df8a5b0b7208ac08ec155183102fe2178383017e1d84319877b023a45d460f411d885e16e430640bf9696) (ReplayFast.packedGroup 6 0x30a4052c28d000d023e5f08441151601345f0406185464b3202ec24300c20174614406197c2172c121860b0882479c3ba903b057e0a141cb840917c230a4220815517fe180c0a780b5170a469c29887790eee1b4c88d9165036610840308bbb0b624b3419883bd0602250c7958c1b059e0f641b24061a23645940d986eb023e172c1c0800f01c60f3c60d8c0f058e4e9202ecb8517c202d402e8bff088e37c41dc405d887e0c241fe405985c63fe47d382371ccd0016a47800480a345d404740378b72170c03b400580a20294002829300b200dc10a80cd00c202cc06480d101b601742d3947d0c3601da02ec4370a62017406940db84c203544ff906911cd03568ac805481a3029402880cd042a0a4c01b805900c20324115800723d6034460382611402105ca4040d18526001c02c8037014a001402880cd042a0184064822b016603446158be901aa2f0c87d85bd086234ac36140d18526001c02c803723d6029402880cd042a018406480ff01a103260668eda81670a4c0038059006e085411580b323d62e2c5c68b6716b616f409f40b38a6640e43598685041e02cc0704061800e0aac03080c9160a2c2430d8b068193074c00380c92a0e2722064c22b03a6541c0e983810b5a001c5a683e50b7a060459d82e9169e0b0426f8b43166612e483881c301910336149800700a203341a740d391ce27ca068cc3f12662e62066c44f00a20014149800700b2088c22680c50c0611ac2c3935880a302940028293000e016401b8221044603344418de5018a03844a8844507a60f5402885570aaa153c038844f092a048c0b683f50afe0c8c6864051852e01646f2813b077e0a4c158845b024607b40b580510e6e034416f8cea819b001414b8223052603140bf40a58526001c14b8037042a0b3405281770aae116422d8445017629cc8538a4a814b016401b80050526088c05282cd000e031423580e10c3604642178a6905360f2c52e40a5806e016416680050526296c53383e50759018615581d3028a0184112400582ca057c002406180760aac0e98145045604e2002c293052e016422d855706f20014301884510964c7c15e8cfb02ee31cc052882b198d001622a82970442116c038814d06f2153c2aa8557052601642698187088a000c1ef819103f641d401681b5057a4bac0bb8059006e0a4c1668737014a00142388baa80b308843a083730856155c2aa854f00e21154066815f24c2042c03084d30942016407481fa819b08843a080710a9e15541b9842b022a0db4085857e811f16e460f4049891a2f52023c2f3114900167cf8005081a012417793071f3900167cf80471f260bcc0f18004809339047c98f9f008e072c0e28efb0f0a05c46ea40478396390406680db01a637547ce8d6902c6023c77d92e922523e62002cf9f03963e4c720813d000a1e9402480470bfa262400380ba809300cc3b3400580660e8c88483ef000a4832023c049008e010c7cd8f83092637520e5c5ed1f2507160838737046e04f47cf81c502ca1e920e2c3a30ded068e60b8a1903422a4a0cbc6b32071060622f91790cfa15e20bfc3150bda254208dd0cb023505868be8b8c82b7037498b8814827f0e049e94135858a00fa030c403053e19ba010c13500c205bc01041359d0a39c40b88d928237309c5f140fd84aa16c4760838b05fa055c22a845b06ea080207bd465010903be4ea8a0d00b627ba074c02d040d03960728ef51b9a05fc7bd40e5918a23f2071c45f063902463ef8f2b07fd0216224823880ef01dc5f38be529ee27c428b8533059a40e4359867b0d0a021422f846117a62f6c28d84b9208615ec1a0408580ee2f9c4f88be5059a40e435985330a2e1d24180808503a6517c5b1408580ee2f9c4f88be5059a40e486f877d0d661a1445e853329ee1474a188373068e10bc154889322ea40dc2db8bdb055a2f4a03ec517287e1054359876b050615ac85d407780ee053c3058be50056102429c93d51596424435986850c4e010439883df281219b45b18f41074a074c8c2853527463144625811b225501de5f289f10a2e01ac5e480a716c501061498006803f12e41c9401781ee0982003d0e5065603a400b85d9067207142238007170a2f8460d8bff06120d1436790af0435001e00b8339088e17640e280e921ca0cac00f807d1096001c16e8084800f005c2ec90e5038a03a419580070c0a181c05380410456291a020c0a716f60f845b0400780fa005c19c84470bb2439407e815b01220cac422801f038a001c020807729f602040cb8eca80fb007c00b85d9038a0ce4003844725921484275804101d24394195807d01c651d45b640e382aa3c3a03ec42f0c0a181c03e8753010a055423583c504a60a62042cbc716da04d45fa407d88d6046403e85770aea15c40428bc716da2fd459682cf274611f2042c415014e2c0a03ec07d16da2fd4596828308c2268203ec41516062cf419b81d2803f005c2ec81c503e5005e00b800707860cac87280e9002e007c92791af085e1784020860b0c4e1dfc32880b504ba465c1dc8299045a099c92884df1d561e8c11a846b108a057c46781732426232a00fc0f1065643940748041002e007c1dc80b50792097403e8299010a073c0f781f704ce494416d8ecb1d561e8c11a87e108d6104c45b88cb102a057c3f292b902ea)) (q (ReplayFast.packedGroup 6 0x72097cea10039047e25c801c823b132400e40fd898e007207bc4c5003903be260801c81d3154400e40d38a960072065c5390039032629b801c816b146c00e40af89a2007204ac3730039023e1bd801c80d70de400e40618ab6007202ec5610039016e096812f00f611e201fc58f00ae032a00ec05b003a029405a805d08ee00fc02d801d014a02d40aa90910d6a18cc02e80c916c2023c30380a6807f03dc00ec05d00b6034c20a80e9003a03f401f80610c0a103c05780ef012a08ac82086b308ea22f4204806b036d046e221944c812f078c04b4095812a4a7a088c4030cdd042e214824a80c30254030410988564982082c08304bd0406002943681ff170c57340fd812a2ef2077c095151903a604a8b4881b7050408440d5885e093a04bc2f3012d034e02e80af012a2a342d386090ed61b4c02d835906ce440c5c340c980b610d421c8b60815f025402e85150a1e018204ac05b0876007402e809502aa295c115905b0c0e089c5aa409580ba53dc8e380b50b8a016c2998fb0811310ac1c585d10b62025403a406b885605f2030c01d177a2d2401f8c1080b702240358bc700b6090c03081110812047c11685bf21260c6c12686b117ea06cc88d86eb0baa14ec24e824905ee0b1c2f683cc80d7018402e806b01aa53dc02d806108122a34057855880d7111c02d824300350186064805b01a61734044801d00d601841cf80d280c32d54a4d829500c101ae00e806b1725032606d805b003a2ef40648b5481b7016c06a811f0b96034c02e841d0172041c06d822d01d2092434d8691151a169c11e40e984ce459c2fe85cf093e05ec60e40db80b6035408f85cb045a036c133869c81b7036c02d91670bfa173c24f817b16f5036e064805a81ab022402d8be301922d82069c0d504ce016c0698c0101120bac00e826122ce17f42e7849f23222fd206ac05b01a630040448bc7023e172c5b691a70eee446c124822914dd034e00e826103fe099c0448bc700b6047c2e586ae815f50f434d4089810a022402d82430222007404482610b6217441c5805b0486017403a91690422025611d80fd0216025476040898112016a04acbfd05f10226121839080b7016c059808880b7016c044cad5014a0b5400e91c704c101ae22383332469018629d8bb080b702d4145808900d62e1c05e8535015e1acc34282130366017402d84090b36437c3b786d30d62046c546822b01a6025428a8303274618241b09391064e30742ee80611e82058c61640d3807e30441868a12815f40e4546408980ba016ca7b406b8516016c00e82b280b700748e38b93014a2ef41a18775207640e452b401d80b6034c03580af003a0bac02e808908260742044c5c3112629ba00ec01d00b6034c03583430eea40ec81c8a46803b035402d80d300d601741a1877520761de43428777070214cc30180af0b4a02f410981b301120a3c074836b0b0216542c494f708660072044c0db01120dac074c14f050d036e05a8399023e321c4b140d580d6016c06983430eea40ec81c862f00b6017451d85a5082e42ec4d1406b80b602bc08d80af1202016c069805d13de186ca7b8a632072224c2e285c1016a08c45ec8277091a2f4202dc0db00b6053c035839d01d2001c0578a6f20720a3435880b50836038c12e8409184a2fb202dc0e901b6001c02d8b6d05ee02f457780d480b703a4057805d0202111c01680251be20b7406380ff00b60abc077405b9606016c59e40ff888e1d6a074c0db000e02bc5e3806b088e053c6f88bd916c214bc05e82870d661a1410981bd01a9036e057805d01b6033453140db80ba001c2d2942101ab0a3405a40d3815e2f8c1c0805d0b4a2a3411580d5183a40e435986b101a61b4c88b84e709c6046c5c380bd06c20d9c14040d5870211842e389b281a726042e585bd016a102413b848d182208c450940b3888a08e2057c0af010a0174059841301a62a3421d861b0812524452385af02aa0c24474905e81a70174066c15505ea08ac270828921ce4d5a059c085016630045469247019a2d22059c0b300ba29bc2109247088a4d847a08a3b148e02f420b84431c3d02ce11580cd01a6491c9b08b03029e110c05e80b281a727ec49280af0486017481c861b29ee08c45f680d18b5e5242066c0d500b902be066805d082602d404280af273618cc3b6877b234e2a348d98a12819b02d41c8808518022db4064d427234d02be0428b87038e291a033c1a100cd023e1fc928506122d8201fc03f057610a41da403fa04200fc85984291fc610a481f902103e20aec26d8105085240fc81081f109fa045404d403f856e0aec2d98429020a17e48108157029602bc01f405d81a20334204805d02ba30a42dc80c9151608ac047811d17fd03360478bff00ba2e141848085185214c406480cd0ade0d641b380d3058e0d7c36790af29c9034e068805d170a03342b7835906ce034c2ef808f17fe30e46228bbb04f209eca57809b168d034e0478bff0612032408c80bd02aa538a066c05d170a023c5ff808518520c2406480cd06b10346578805d010a30a42e280c9011e2ffc5c282b1061203361b3944c8193023c5ff84391709023e02e808f0722057461484431709023e02e8445170a02f402e8a8b011e30a411580b3029e1172059cc1920c216e493e408fa782017602e8af1011e) (ReplayFast.packedGroup 6 0x16bc3c5815f006a0a341ef813702ca053c40a81ff0bc2127c305884b108a4b5425588290906088408892d305120d9c09581cf033a0c64007818b0ece002433387b500420fec35392df1f4d003e29480bf083e09840e887bf08ee1c541278a1e801304dc0c586650cce19ac35e86a70e9a188c0078e53100222c400481dd1ae9003e1378271001e098423b81d0801f08a42098285001e1ac401e80e313d1003e1438c5f0d622da45e28beb0dd6003a06bc203134901360268b6501ae27ca06ad3d716f102ae0d087272295012629285e11f620ae48169171121a299c1188048814f08540ca80f2814b009c42580b102d900e601c813e810b3b440334065856e40fc81082bb03e2042409a40118a5202140089439180e019c28580a717190046042806700220a3c0524011810a05845f48993132e019c285824300ca2e341ee8303062e1b3c36b903b206218d423184650aea461410982852402054c0a8801080cb01945c640a58a162e340b083dd06060da418b86cf206234248058c5c810b029404281f300ce51ac066850b01560ac406a820b025a03b45b883fd16c903b6294850b017a029c18b94490d9e312c81840cd86060c145b840ab95b2029c55a407996fe029c5fc406780f2019c5a7946b02ba005204ec42b042e0274126406780ce51ac00a8007051a02ac155802b0b4a021414580d503a60e04148863d0b5e033420981d4819b2a6c4558a3713862ca42e581808157019c003801501da00aa033c079148201e42d3822b020600140558215169a045c15580cd16663b6ca1c842f03a62c242de83e505822d0c0ab8b3b00ce272208bc079042a2d34002822b0b4e21ec43f839d139211a481c94810d661ac49fb8b3b02ae2d0c58484610b764e448e793e50c620c04183830b166610640dd94d70e1618ac0e940ab820602ec2d38079154e045c5a69511139201e4553826b0456514c81c8b3b0d6216cc349911b047a02ac0838f471271045e03c823528ed040e03c8b0901ae272203cc0790242187430d8215059a17d403c8215024240e486f877d0d66001444991750ada00dc59f943902ae2cbc5828b370a1e4f9203cc103024218741458053046a074c11d822520aa0aac8b385fd00f2486c08a81168207048430d89c70242186c1668a070a2e541c11381d32872040a079c23b051e03ca090c12103a611042e182c282430484a1c815d966211445834121a8722cc421d8053169616e4090843d147d05566ed82091f1104be5fe846a82570bfc0d241118c22001a017c199005d03ce11282228197066c00940b7800a0a6204ec421015e02e41de8079022a01b2049c4470471023688193672081019621f84f680b7055404640219e9a00846f98f4100b63c2c0b78ebc804305c40ba8f0b07be3af200bc39d0766104400b401582f6001c12480cb0c0204bc086860f013a00540b6800502ba06540bf807908b602c4049806b004e008c11980b5016e0ed41cd8280802b04bc003817b24d20274307810d01961804305800502ba06540bf81670522005402e8061201602d409b826504d21ebc40a81df00ca0ec40798021107a4a0c9df871f075d03ce3f785eb000201dc31383630f020cfc1ec406584ca04dc0bd860b091207949818f2b107a1d6401087c70fde17ac17687108043062c333866b22261d3413d86271e1217ac0b88388802b04341e180070522059c065800502fe06540ae817b24d2041c04e810d0492099413487af022204dc01081150076098c13585ed00ca072481c822b0d621a4c12081fd1aa200546b0402181d201ac0478005102a1ebc03880f3025607c441480210762067c03b85ed0412097c69f8dd903fa036a0cfc1e90412077c1b1837703161d9c0cf8663059636846ec867111a104460ae82b0813b057c124884b02f6043422d92db013a4c0c422845b00d601e40bd8007019600140ae806107be073405a8291035e05340fc804e813b04bc3008249021a116c0be884b02220274100428b84561e5a097c12f00350926223824900350a262ea8310850316d4243408b9e6a356c6e08f2103fa022a13dc5ed25c505860b0917d29b504be2ec812e84f3486c1da8c39053a409a133c38f204903062ef838b0106045409183b501824092131c32318062d2c2088bbe84bf372c79882091e75097617282f31ff5096e45d8e4c84ab07240cd8a1484a7086450c424f86ae0722060c29d187102ce29e80b2803b030400e4005800a0072126c31f0039007e00f801c83e714f40f9424ba6120072042c53d010909261ed801c848b0fdc00e41e583ca00720cec53d033908e629e823884770cec00e423586a60072112c34d0039088e1ad801c844314f41ac421b867a007210bc3ed00390856131801c832b065400e4105820a007200cc01900390406080801c841f085c00e40b7816e0072029c0530039082e29e9470840f261400e42018b1a00720f7c4f3003904ae095801c83db0e5400e41bf837e00720f3c8f90039078e105801c83b314f493541d18a7a1eaa03cc0790039072e203801c8383070400e41c7a8760072034c06900390716838801c822f045c00e41b7a7c200720dac427003905fea04801c82fb523c00e417ba8ca00720bbd375003905769ea801c82af4fbc00e41458aba0072038c071003904fe23f801c827b44f400e413989de))) (q (q (ReplayFast.packedGroup 6 0x66003801e801f1184297800f0d4613a2008c30302a50036003800d02de014c006816f03b2001c004817502e216fc09f826b0452054403982d30d1e127c251869902ba05dc0d98246801b0764006800902ea054409f817100e61a3c34c8558801b07640068145027e054400885ab001205d4114837f070205ec21285b1045e1c32008c00902ea172c2d5822908be47e2006c00902ea04fc2d5815108be0e1400692530d1e01cc0b885b1000e00240ba813f0452119c0e5815c8013001c008817b001200ac0b84009827e168401e816f0b7a002424281448013054c003813f045600f4008817b238e05c4004815d00324b340a78045038a091408f8f2b03b206d40338511034611d401f4045827e06cc0fa8535094e420a00cc007008a177421284f1061e0c4c20182a30386061400c811304cd01162ee8425010e265484e4009827e00f40b7800903b253a4391871727be0542004c01102f604fc01e816f0846019c0a88007060616cc167852d08c21094115851927164a7432186410cee053c87090a3257e4b2c3aa842f09f2127c004835e807f420c09f403d802205ec0a9813f045650e4215814508b60d9c046402b8ba60352008c007002205bc009806702a60c0c0b0802b02ba0b3c296821502e220dc37686d303ea0d92015c01300ce00ac0ec8151027e448c152402b800e00140ab4011a8720042009c00702f90046003821502e2167c002814507060e7409f81f30456055c0a9815d239e1c0c84440078092001c09f815104061434003804900220c6401585e120721acc33d8685040a52d497388990c95001e0248045000e168c2d380ec800f0124003803f008a027c01591c70112077401e801303a603b40e6804b212500f601e81c902220a0c025c45f070a0bc2009c049000e00fc022809f0056471c28482190096035c0098415041a019c08580e2809708640248007007e011404f802b238e077428481a12802015c8a24045808a03440154045809200ac2d7803f000e011420a806700ca147c10081d5041a00a425d875101210116024803f000e1424015804b009a159c2d3804503a604ac294820d00fa021402d404d809214240ee9050807f001c20985a50a12028a003c02b007e52443c385af093e0134024802b238e52442d7805f0b3209dc3a580ad0f0e084422a8221000e02aa026c049022e066ca0080f2800f4c1c1b3849f00921424294804d0a921d1c3a287430e1e18bc33f860900aa001c033847306d60e841d3815f1c950136015827701660bfc983842f2466127c02485d30486178402281f904560b84033836b06ea053c0af816302b6420c09d8593006a1ad408c82590cbe060c61a8189008644ac3b386650cce0f8c87986a725ce09bc6bb403f809200ac01f82112872088480581d1015609fc13e804d24a2026c235829700ce057c1e3841701720802055c9f7005500fe0248195022e08640158211033608a401f8199041601240ca802b033608a408b808907e609840c080ab01e5035ea8780ec80b71424024950f025901360e8925120163b2a025d50f017d0126025804928721874026404b8c3a0124a1c8a4b01ae299a024c61d005601242928a7302f2012c82b917515b22fe413b848d13fe1aec5f8404b8092012c539404d82c20132024c02b042609dc02d861d043a127c0248e17149627642d78c5f16ed0126015821304ee0ae4121861d009227ca10ec7870055084e02d861d0876149455a9057045a115a02dc3f100b6067411c405b81120c2430e843b0a4a23dc02d89e4811300ac2e891c70112459a105c19d08a907e610c8110808b08640954007800e00f2021c0450086062200bc3b3002e07e206ac01d22cd001e00380d4813b001c04e4209800e1b62101c00704a5080600384ca82c3001c0b041a3800e068a0ffc007064907f6003837c83f3001c1b74179800e05e2087c007021d07d600383dc83e7001c168409f800e027a006c007001902ee00380ba83e3001c53c40ff800e03fa0f4c00712550796003891083bf001c431405f800e017a0eec0070f3507660038c1683ab001c56141d3800e28ba0e8c007051d07360038a68837b001c5c041bb800e2e2a0d2c0071809067e0038c20833b001c226419b800e29d20ccc00717f506560038ada8303001c5b9417b800e2f0a0bac00715f105c60038c2a82df001c5f4415d800e308a0a9c007171905460038a18828b001c603413f800e2a4a09ac007149904b60038a868257001c4d34121800e276a08bc0071401044600389f4821b001c5084105800e2f5a081c00716f103ce0038bf281db001c53f40e3800e303205fc00714b9024e0038b5a8083001c5cc4029800e2eda010c1f511910056082804e800f001c00a400f84d616fc0de951e80130d9c0a24007808207cc0038009052217f4015400980560a3410e800902c605ac01082910c7a16bc2e6800f04321eba010d46b052218f42d7859903fe0a340e4803d08be008407182910c7a16bc01e845f051a07242cc81ff0052204c4ee4029852218f42d785cd0826003c1344009852218f42d788a10b3207fc2e6828d0012024c086800f04d21ebc2a08219039200f4010845f005202fc071c26113d216444cf40bf86122bfa014c9cf0826272a010c9ff13ca50844f9400f851a04b40ec853b00510026a3582910c7a) (ReplayFast.packedGroup 6 0xaa000c0070046000c02e8455000e0084000926907a6051c03881cf1bca0e741df8023003a005c41780df1165005e001801b2006400400b85e9028633aa00dc1410316199c353801a803b002c12180031e9a3df404b8f748003001c01180210016000c0178095016e009412c81db006205b407280e7004e483c00088b3019e3cf2000c0070006002c0e280011186229c00e801e800300cc62180008063001c001800b004202dc12c802303b600940178095127e20bc4538003003e062c33386a7003631048018bef01f2400200dc00b0486000c00d401f8fb2007a017c007004600ba010c007000a00ac010402f80060172015c0070016000c13a827300e20172012c00700060092010c007000600843c28025a0160172010c007000a0082011c00700090086003800b00060174010844f008a3ac41aa81db026e058c0af87f105f6053401880710382007c00e83b125fa50e4425401f8016090c0018f4d1efa38e47ba8c47008d007600582430006062c3b386670d4e005c00dc6f504dd005e12e90008017001c0018217000e000c002810100ba071c0e880b701e2002c00f801701f607aa00bc00700060404002805d03a202dc00d800b003e03c400e800701e2023c0b38016803f03c45fe816d01ce008c7b6401d8786007a005c0070006001408081d100ba006c05b915f011e21d4854815b02be04cc00e839d001603c41da8f2b0fe61f841a48eab069600c40f085e912dd007600381d1016e457c001800500ba057c099808f2152040443a815b01e21f841a48ecb1d5605cc1a5803103c20e8c2f482f30371002e00380f1011e50e400b400380160a44003800b004a05f400e808300f609d40a4814b0006006c078801783d642a40338ecb033a09e400b4003800e05f403382b101d2034c00d80f10c0615fc148816d2016056420080031d9600ac39a852a80570d241948350804b009401580bb001100ae01280bb004a00ac2108178805700bc01b85b9005500de012842d00ce0074094402f803a00942158421081e27644ff8a1513ca10dc2dc822b0362479a012c007001607dc038845a8023004400cc4cf183d00462e088928017001c00e849f0016103c0098067004a023c0358011287200bc20b8019006e00f40498121007e317c0df8102807b001c005840f0026009400894391db6019c0178417003200dc24f842f00d6023c1b3801d060600f401f81bf00821854071819f27ee0432020c077020a4fdc088403f810200e426c403d808218540144039871a0454a2e4037800e03a406980b7041e047c02f8109022a3cac0a690d729520b6200cc011003a50e400c402f803a0044a1c8009003300dc76d842f11250046003802500d6023c00980670016103c00e8011005e00e400481790032013c06084cf04c500e6003802f00220094047801300ce002c207801d082a0ecc0608ac9037e10bc01a861b16de239c4fe4035834a03cc9fb811680230044005842f1e310046003801d0026019c0058017004a023c2078011014a030c017c00b081e082a008c007003a004c033800b002e0094047849f020e045403881bf002210541158039005e018c4fe402f8456018c04c8116804b11b4005c007000a002c216809502fe032490c936301be059c23d8ce511861ff4453823f0e2621540eb80590ecd002e00e802528723b6c2178049000e019c005811d0d56543a012c00700ce002c08e86ab2a1e0066003811d0d5603bc00e8009019a05e48b985332066002402891e68023001c004811d01de007424f8011003200fc087400b806a1164003804b02d605a40b28005001610ac210803501e202ec0ce9389004a00bc05a80fd023e06fc07580c7004e4d5416b8250805f02ec004842b0842127c0d68bf118be27fa012c007033a4e2409283bf001214cc09d8243085e001406e81ef03ce019c05b92f107a2049c12b8245005e01fc07580c7004e009415e8c09103a00f461a8c2f009a02a43eb8370809b002467587670b7224d49fc88e0807b001c0668009000a03743f3804d225619a4335868b0e9a087c31485190b7200f403c404d800e001406e8f671e4a35843eb8b90805f001c03680c5037e0a9c0509233005d012e22d8035800e01c400e8035084203c40b4814d017605e40918049801200dc0154035800e01c40988067000a00d465d8d2919ea340c06c818b0bda036c33585190e9a543c3144035800e01c401a814702be402c1344045878609a201ac007000a03a4069857f105e1154038813100d6023c0a6816d2152134c0c394390802000c0c8897503ae00d4389825b03f600b4969852b11861d9c1e081550f6a08dc7fc401d800e0074029817d02720854057823b008a034c07480710afe402c024814d07be05b2024c007013a08ec11a8de502be09a2022c007043500fe1369174807b11843444039915a03ca015c8930011007e097816c803300240658c1280230954004400f800e029a006c56f1e290026003800d001e07b4003800d001e01a4004818f027a004c008815100ce14640ae84610a4207fc0a990a306061902008c007027203dc2d78069016a174403a80390bee064c2ff81a8801f00440ae800f02de00240ba829502a5003e004800f03d10046003800502ae0032007c00d216600240ba817102a200340338519002200640ae800f027d)) (q (ReplayFast.packedGroup 5 0xcbc00081350006001c0008005017e078c033830308561154217874106ce04ac28b8535017a4f2c0084005800204d40008003000e00140298235042a07349d081d2800b0004166839d0076001c0018005082e05f403340058006001c0118001000a066ca1c8edb039a10bc1f285bd025647743b486e10dd60eec1ae82a9025a06d406481570bba019c37380ec800b008c003800100060e740fe8157025a0c2409591dd0a2e1c1a001c001000a0024001845b06ce292c0058a670b86046a005c0070002000c22d8a4b06ce00140048053059a16e408d4003800e0004004801300ce1084215823b00050016000801300ce0c0c5254003859a29cc52d8a4b0b72512a000c00700060014080805d038e023c0058167016221d401380150002005c0064001800e01ac0338001081e002400c819d01860eca00cc0070002019c0048417081e000c20592cb0b020a840db805e802f10bc26740159e320002005c00700060014015800b002a0fa4006c007000604040008235001a3b6c5648262801b001c001810100ce14cc2178017060a00347d84017800e000411a80030a660404033822b0506437c3be950d00ee005ca1c85151805005e217950d0c1a01dc2b691d106690056003800b0006001402e8367005604040338001046a103c81c86b30da611541f4842f0376082418190d08017001c00280030016018405a802b00ba071c0008235002a00240808067082a00d420b805f259a057c1c6840f1db6256c01681af035606340ef813b029e10bca1c81f1004a2054115908300821ac435a80ff0cbe445c0218387002e079462180f5244219441f3866503163de42f5808a802f001c1158015000600140058061016a0404000840f046a0024033832d082a00d420b805f071a071c966815f031a077c0a783212672005a00ac197045640d429980070efa000c002800b00c202d4080806700020cb419082350e924be422f83d716ee186c5ba400b800e000c080806700020cb41908521019208ac005800905064f2c35990df0eea1d2497c846107ae2dfa005c0070456032429080030202019c000832d064208d420b800b0c360a0c9e586b321be1dd43a492f908c20f5c5be400b800e002c0648521000604040338001065a0c8400a90972071005e0de810d1fe6065a00ac0070006001402e808f038e0004207846103be0664014820700720ad400a824b034e01bc96640118d9e0d82005c00701921484001810100ce00041968321046a1054004843b05920062000c0070006008c02e80070006000410b844f08420084005900b002e09640e280bb001205e4008401782ca0382000c0010046) (ReplayFast.packedGroup 0 0x780010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28943 : (runProg 6 (evenMask 217) (s28943,get4 s28943 0) p28943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h23 h29 h64 h78 h87 h94 h96 h103 h108 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u93 := (R u29 Z1447 29)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u31 := (R u29 (R u23 (R u15 Z1567 15) 23) 29)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have u128 := (R u64 Z3264 64)
  have u21 := (R u53 (R u29 (R u23 Z1038 23) 29) 53)
  have good : Claims4 f s28943 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4305 u90 90) u126 126),(R Z7723 u108 108),(R u1 Z7 1)⟩,⟨(R (R Z1098 u21 21) u30 30),(R Z5171 u86 86),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨Z2334,Z5834,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7005 u31 31),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z4512,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1444 u90 90),(R Z5408 u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2608,Z6178,Z2608,Z2608⟩,⟨Z3538,Z7184,Z3538,Z3538⟩⟩,⟨⟨(R u65 Z428 65),Z4607,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1871,(R Z5658 u103 103),Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R Z6514 u108 108),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3735,Z7337,Z3735,Z3735⟩⟩,⟨⟨(R u15 Z723 15),Z4719,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u57 Z2086 57),(R Z5746 u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),(R Z6886 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3889,Z7490,Z3889,Z3889⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4336,Z7821,(R u65 Z27 65)⟩,⟨(R u96 Z1226 96),(R Z5318 u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5867,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u64 Z3275 64),Z7034,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z225,(R Z4538 u103 103),Z225,Z225⟩,⟨(R u65 Z1694 65),Z5450,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,Z6270,Z2667,Z2667⟩,⟨Z3578,Z7215,Z3578,Z3578⟩⟩,⟨⟨Z517,Z4633,Z517,Z517⟩,⟨Z1933,Z5676,Z1933,Z1933⟩,⟨Z2806,Z6646,Z2806,Z2806⟩,⟨Z3784,(R Z7400 u80 80),Z3784,Z3784⟩⟩,⟨⟨Z882,(R (R Z5082 u86 86) u90 90),Z882,Z882⟩,⟨Z2147,Z5765,Z2147,Z2147⟩,⟨(R u57 Z2950 57),(R Z6912 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨(R (R Z4148 u86 86) u103 103),(R Z7535 u31 31),(R (R Z4148 u86 86) u103 103),(R (R Z4148 u86 86) u103 103)⟩⟩⟩,⟨⟨⟨Z88,Z4360,Z88,Z88⟩,⟨(R Z1313 u30 30),(R Z5362 u90 90),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u15 Z2420 15),Z5998,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3357,(R Z7086 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4560,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1762,(R Z5471 u126 126),Z1762,Z1762⟩,⟨Z2699,Z6354,Z2699,Z2699⟩,⟨Z3641,Z7246,Z3641,Z3641⟩⟩,⟨⟨(R u4 Z563 4),Z4676,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1968,(R Z5700 u126 126),Z1968,Z1968⟩,⟨(R u64 Z2868 64),Z6727,(R u64 Z2868 64),(R u64 Z2868 64)⟩,⟨Z3823,(R Z7432 u80 80),Z3823,Z3823⟩⟩,⟨⟨Z952,(R Z5129 u86 86),Z952,Z952⟩,⟨Z2195,Z5787,Z2195,Z2195⟩,⟨(R u57 Z3010 57),(R Z6935 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩,⟨(R Z4178 u86 86),(R (R Z7600 u31 31) u108 108),(R Z4178 u86 86),(R Z4178 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4484,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1391,(R Z5385 u90 90),Z1391,Z1391⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6070,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3467,(R Z7143 u31 31),Z3467,Z3467⟩⟩,⟨⟨(R u68 Z366 68),(R Z4583 u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u4 Z1822 4),Z5496,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),(R Z6430 u108 108),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3710,(R Z7285 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u78 Z685 78),Z4697,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z2001,(R Z5721 u103 103),Z2001,Z2001⟩,⟨(R Z2910 u128 128),(R (R Z6788 u80 80) u108 108),(R Z2910 u128 128),(R Z2910 u128 128)⟩,⟨Z3868,(R (R Z7463 u80 80) u108 108),Z3868,Z3868⟩⟩,⟨⟨(R u4 Z989 4),(R Z5151 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2241,(R Z5812 u126 126),Z2241,Z2241⟩,⟨Z3052,(R Z6962 u31 31),Z3052,Z3052⟩,⟨(R Z4274 u90 90),Z7671,(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4310 u90 90),(R Z7776 u31 31),(R u1 Z12 1)⟩,⟨(R u23 Z1135 23),(R (R Z5181 u86 86) u126 126),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2345,Z5854,Z2345,Z2345⟩,⟨(R (R Z3183 u30 30) u61 61),Z7010,(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨Z175,(R Z4518 u103 103),Z175,Z175⟩,⟨(R (R (R u29 (R Z1472 u21 21) 29) u30 30) u61 61),(R Z5412 u90 90),(R (R (R u29 (R Z1472 u21 21) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u21 21) 29) u30 30) u61 61)⟩,⟨Z2613,Z6202,Z2613,Z2613⟩,⟨Z3546,(R Z7191 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z456,(R Z4613 u126 126),Z456,Z456⟩,⟨(R u53 Z1885 53),(R Z5662 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2755 53),(R Z6577 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3741,(R Z7348 u108 108),Z3741,Z3741⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z4723 u126 126),(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u57 Z2102 57),(R (R Z5750 u103 103) u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),Z6895,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3914,Z7497,Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4345,(R Z7844 u108 108),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),(R Z5323 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2385 112),(R Z5871 u126 126),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u64 (R (R Z3290 u32 32) u48 48) 64),Z7046,(R u64 (R (R Z3290 u32 32) u48 48) 64),(R u64 (R (R Z3290 u32 32) u48 48) 64)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4544 u103 103),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1712,(R Z5454 u103 103),Z1712,Z1712⟩,⟨Z2673,(R Z6298 u80 80),Z2673,Z2673⟩,⟨Z3585,Z7225,Z3585,Z3585⟩⟩,⟨⟨(R Z541 u79 79),Z4637,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1942,Z5681,Z1942,Z1942⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z6676 u108 108),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,⟨Z3791,(R Z7408 u80 80),Z3791,Z3791⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5090 u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2157,Z5775,Z2157,Z2157⟩,⟨(R u57 Z2954 57),(R Z6917 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩,⟨(R Z4156 u86 86),Z7550,(R Z4156 u86 86),(R Z4156 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4365,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1364 u31 31),(R (R Z5370 u90 90) u103 103),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u112 Z2433 112),Z6022,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3376,Z7103,Z3376,Z3376⟩⟩,⟨⟨Z334,Z4569,Z334,Z334⟩,⟨Z1771,Z5477,Z1771,Z1771⟩,⟨Z2705,Z6370,Z2705,Z2705⟩,⟨Z3675,(R (R Z7260 u31 31) u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u68 Z580 68),Z4681,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1974,Z5704,Z1974,Z1974⟩,⟨Z2882,Z6740,Z2882,Z2882⟩,⟨Z3829,(R Z7438 u80 80),Z3829,Z3829⟩⟩,⟨⟨Z967,(R Z5137 u86 86),Z967,Z967⟩,⟨Z2210,Z5793,Z2210,Z2210⟩,⟨(R u57 Z3014 57),(R Z6940 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩,⟨(R (R Z4184 u86 86) u126 126),(R Z7625 u108 108),(R (R Z4184 u86 86) u126 126),(R (R Z4184 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4494,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1396,(R Z5389 u90 90),Z1396,Z1396⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6094,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3472,Z7156,Z3472,Z3472⟩⟩,⟨⟨(R u68 Z379 68),Z4587,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u4 Z1831 4),Z5500,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R u53 (R Z2736 u21 21) 53) u61 61),Z6450,(R (R u53 (R Z2736 u21 21) 53) u61 61),(R (R u53 (R Z2736 u21 21) 53) u61 61)⟩,⟨Z3718,(R Z7295 u80 80),Z3718,Z3718⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z4702 u126 126),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨Z2033,(R Z5726 u103 103),Z2033,Z2033⟩,⟨(R u57 Z2917 57),(R Z6797 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3876,(R (R Z7469 u80 80) u108 108),Z3876,Z3876⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5157 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2264 u48 48),(R Z5816 u126 126),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u64 Z3069 64),Z6978,(R u64 Z3069 64),(R u64 Z3069 64)⟩,⟨(R Z4281 u90 90),(R Z7680 u108 108),(R Z4281 u90 90),(R Z4281 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4324,(R Z7785 u31 31),(R u1 Z18 1)⟩,⟨(R (R u23 Z1154 23) u31 31),(R Z5186 u86 86),(R (R u23 Z1154 23) u31 31),(R (R u23 Z1154 23) u31 31)⟩,⟨Z2353,Z5859,Z2353,Z2353⟩,⟨Z3257,Z7018,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z206 65),(R Z4524 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5416 u90 90),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2639,Z6217,Z2639,Z2639⟩,⟨Z3564,(R Z7196 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R Z466 u14 14),Z4617,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u117 Z1907 117),Z5667,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),(R Z6594 u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3756,(R Z7367 u31 31),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z843 65),Z4728,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2121 121),Z5756,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),(R Z6902 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z3966 u126 126),Z7510,(R Z3966 u126 126),(R Z3966 u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4352,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1277 121),(R (R Z5352 u90 90) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2412,Z5958,Z2412,Z2412⟩,⟨Z3335,(R Z7071 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z277 u86 86),(R Z4549 u103 103),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1729,(R Z5460 u103 103),Z1729,Z1729⟩,⟨Z2679,(R Z6318 u80 80),Z2679,Z2679⟩,⟨Z3593,Z7234,Z3593,Z3593⟩⟩,⟨⟨Z546,(R Z4641 u126 126),Z546,Z546⟩,⟨Z1946,(R Z5685 u126 126),Z1946,Z1946⟩,⟨(R u53 Z2820 53),Z6694,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3799,(R (R Z7418 u80 80) u108 108),Z3799,Z3799⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z5094 u86 86),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2182,Z5779,Z2182,Z2182⟩,⟨(R u121 Z2975 121),(R Z6923 u31 31),(R u121 Z2975 121),(R u121 Z2975 121)⟩,⟨(R Z4166 u86 86),Z7572,(R Z4166 u86 86),(R Z4166 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4470 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1373,(R Z5374 u90 90),Z1373,Z1373⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),(R Z6041 u80 80),(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩,⟨Z3413,(R Z7119 u31 31),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z341 4),Z4574,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1787,Z5482,Z1787,Z1787⟩,⟨Z2710,Z6386,Z2710,Z2710⟩,⟨Z3683,Z7268,Z3683,Z3683⟩⟩,⟨⟨(R u29 (R u15 Z611 15) 29),(R Z4686 u126 126),(R u29 (R u15 Z611 15) 29),(R u29 (R u15 Z611 15) 29)⟩,⟨Z1981,(R Z5708 u103 103),Z1981,Z1981⟩,⟨Z2897,(R Z6759 u108 108),Z2897,Z2897⟩,⟨Z3837,(R (R Z7453 u31 31) u80 80),Z3837,Z3837⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5142 u86 86) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2228,Z5803,Z2228,Z2228⟩,⟨(R u121 Z3028 121),(R Z6944 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩,⟨(R Z4188 u86 86),Z7640,(R Z4188 u86 86),(R Z4188 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4502,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1420 u32 32),(R Z5394 u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2576,(R Z6134 u31 31),Z2576,Z2576⟩,⟨Z3498,Z7175,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z392 1),Z4597,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u4 Z1837 4),(R Z5504 u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),Z6470,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3724,(R Z7300 u80 80),Z3724,Z3724⟩⟩,⟨⟨(R u15 Z707 15),Z4708,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u112 Z2067 112),(R (R Z5730 u103 103) u126 126),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2922 57),Z6823,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3880,(R (R Z7474 u80 80) u108 108),Z3880,Z3880⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5162 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2295,(R Z5826 u126 126),Z2295,Z2295⟩,⟨Z3076,Z6985,Z3076,Z3076⟩,⟨(R Z4293 u90 90),(R Z7703 u31 31),(R Z4293 u90 90),(R Z4293 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4329,Z7799,(R u65 Z23 65)⟩,⟨(R u23 Z1186 23),(R (R Z5192 u86 86) u126 126),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R (R Z2370 u14 14) u48 48),Z5863,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R Z3261 u128 128),(R Z7027 u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4533 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5445,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2662,Z6246,Z2662,Z2662⟩,⟨Z3572,(R Z7200 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z493,Z4626,Z493,Z493⟩,⟨Z1924,Z5671,Z1924,Z1924⟩,⟨(R u53 Z2763 53),Z6614,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3778,(R Z7390 u108 108),Z3778,Z3778⟩⟩,⟨⟨Z859,(R Z4732 u126 126),Z859,Z859⟩,⟨(R u121 Z2128 121),Z5760,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2946,(R Z6908 u31 31),Z2946,Z2946⟩,⟨(R Z4130 u86 86),(R Z7531 u31 31),(R Z4130 u86 86),(R Z4130 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4356,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1308,(R Z5358 u90 90),Z1308,Z1308⟩,⟨(R u15 Z2416 15),Z5974,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3351,(R Z7078 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u23 Z291 23),Z4556,(R u23 Z291 23),(R u23 Z291 23)⟩,⟨Z1752,Z5464,Z1752,Z1752⟩,⟨Z2693,(R Z6334 u80 80),Z2693,Z2693⟩,⟨Z3613,Z7241,Z3613,Z3613⟩⟩,⟨⟨(R u4 Z555 4),Z4646,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1954,(R Z5696 u126 126),Z1954,Z1954⟩,⟨(R u117 Z2834 117),Z6719,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3805,(R Z7428 u80 80),Z3805,Z3805⟩⟩,⟨⟨Z926,(R Z5099 u86 86),Z926,Z926⟩,⟨(R Z2186 u108 108),Z5783,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3000 57),Z6928,(R u57 Z3000 57),(R u57 Z3000 57)⟩,⟨(R Z4172 u86 86),Z7585,(R Z4172 u86 86),(R Z4172 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4476,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1384,(R Z5379 u90 90),Z1384,Z1384⟩,⟨(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),Z6054,(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128)⟩,⟨Z3422,Z7126,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z351 4),Z4579,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1815,(R Z5486 u126 126),Z1815,Z1815⟩,⟨Z2716,(R Z6416 u31 31),Z2716,Z2716⟩,⟨Z3691,Z7276,Z3691,Z3691⟩⟩,⟨⟨(R u78 Z634 78),Z4692,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1986,(R (R Z5715 u103 103) u126 126),Z1986,Z1986⟩,⟨(R Z2906 u128 128),(R Z6781 u80 80),(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨Z3854,(R (R Z7457 u31 31) u80 80),Z3854,Z3854⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5146 u86 86) u103 103) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2237 u108 108),Z5807,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z3038 121),(R Z6954 u108 108),(R u121 Z3038 121),(R u121 Z3038 121)⟩,⟨(R (R Z4269 u90 90) u103 103),Z7663,(R (R Z4269 u90 90) u103 103),(R (R Z4269 u90 90) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4508 u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1429,(R Z5404 u90 90),Z1429,Z1429⟩,⟨Z2601,Z6154,Z2601,Z2601⟩,⟨Z3530,Z7180,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z418 65),Z4602,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u68 Z1854 68),(R Z5508 u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),(R Z6498 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3729,(R Z7305 u80 80),Z3729,Z3729⟩⟩,⟨⟨(R u15 Z714 15),(R Z4714 u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u112 Z2073 112),(R Z5742 u103 103),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6837,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,⟨Z3884,(R (R Z7481 u80 80) u108 108),Z3884,Z3884⟩⟩,⟨⟨Z1018,(R Z5167 u86 86),Z1018,Z1018⟩,⟨(R Z2319 u61 61),(R Z5830 u126 126),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7001 u31 31),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,⟨(R Z4298 u90 90),Z7714,(R Z4298 u90 90),(R Z4298 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4306 u90 90) u126 126),Z7728,(R u1 Z8 1)⟩,⟨(R Z1099 u21 21),(R Z5178 u86 86),(R Z1099 u21 21),(R Z1099 u21 21)⟩,⟨Z2336,(R Z5835 u126 126),Z2336,Z2336⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7006 u31 31),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4514 u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R (R (R u29 (R Z1469 u21 21) 29) u30 30) u31 31) u61 61),(R Z5409 u90 90),(R (R (R (R u29 (R Z1469 u21 21) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1469 u21 21) 29) u30 30) u31 31) u61 61)⟩,⟨Z2609,Z6182,Z2609,Z2609⟩,⟨Z3539,Z7185,Z3539,Z3539⟩⟩,⟨⟨(R u65 Z431 65),Z4608,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u53 Z1874 53),(R Z5659 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2752 117),Z6520,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3737,Z7340,Z3737,Z3737⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z4720,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u57 Z2089 57),(R Z5747 u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2934 121),Z6887,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3891,(R Z7492 u31 31),Z3891,Z3891⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4337,(R Z7823 u108 108),(R u65 Z28 65)⟩,⟨(R u96 Z1228 96),(R Z5319 u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2379,(R Z5868 u126 126),Z2379,Z2379⟩,⟨(R u64 (R (R Z3287 u32 32) u48 48) 64),(R Z7038 u80 80),(R u64 (R (R Z3287 u32 32) u48 48) 64),(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩⟩,⟨⟨Z244,(R Z4540 u103 103),Z244,Z244⟩,⟨(R u65 Z1698 65),Z5451,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,(R Z6274 u108 108),Z2668,Z2668⟩,⟨Z3579,Z7216,Z3579,Z3579⟩⟩,⟨⟨Z529,Z4634,Z529,Z529⟩,⟨Z1935,Z5677,Z1935,Z1935⟩,⟨(R u53 Z2807 53),(R Z6654 u108 108),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3786,(R (R Z7402 u31 31) u80 80),Z3786,Z3786⟩⟩,⟨⟨Z885,(R (R Z5084 u86 86) u90 90),Z885,Z885⟩,⟨Z2149,(R Z5766 u126 126),Z2149,Z2149⟩,⟨(R u57 Z2951 57),Z6913,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R Z4149 u86 86),(R Z7537 u31 31),(R Z4149 u86 86),(R Z4149 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4361 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1341,(R (R Z5363 u90 90) u103 103),Z1341,Z1341⟩,⟨(R u15 Z2421 15),Z6002,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3359,Z7087,Z3359,Z3359⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4565,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1763,Z5472,Z1763,Z1763⟩,⟨Z2700,Z6358,Z2700,Z2700⟩,⟨Z3642,(R Z7257 u31 31),Z3642,Z3642⟩⟩,⟨⟨(R u4 Z564 4),Z4677,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1971,Z5701,Z1971,Z1971⟩,⟨(R u64 Z2876 64),Z6728,(R u64 Z2876 64),(R u64 Z2876 64)⟩,⟨Z3826,(R (R Z7435 u31 31) u80 80),Z3826,Z3826⟩⟩,⟨⟨Z958,(R Z5130 u86 86),Z958,Z958⟩,⟨Z2198,(R Z5788 u126 126),Z2198,Z2198⟩,⟨(R u57 Z3011 57),(R (R Z6937 u31 31) u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩,⟨(R Z4180 u86 86),(R Z7601 u31 31),(R Z4180 u86 86),(R Z4180 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4490,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1392,(R Z5386 u90 90),Z1392,Z1392⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6074,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3469,Z7148,Z3469,Z3469⟩⟩,⟨⟨(R u68 Z367 68),(R Z4584 u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u4 Z1825 4),(R Z5497 u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),Z6434,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3712,Z7287,Z3712,Z3712⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4698,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z2002,(R Z5722 u103 103),Z2002,Z2002⟩,⟨(R Z2911 u128 128),(R Z6789 u80 80),(R Z2911 u128 128),(R Z2911 u128 128)⟩,⟨Z3873,(R Z7464 u80 80),Z3873,Z3873⟩⟩,⟨⟨(R u4 Z990 4),(R Z5154 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2244,Z5813,Z2244,Z2244⟩,⟨(R u64 Z3058 64),(R Z6973 u31 31),(R u64 Z3058 64),(R u64 Z3058 64)⟩,⟨(R Z4275 u90 90),Z7676,(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4311 u90 90),(R Z7779 u31 31),(R u1 Z14 1)⟩,⟨(R (R u23 (R Z1150 u21 21) 23) u31 31),(R Z5182 u86 86),(R (R u23 (R Z1150 u21 21) 23) u31 31),(R (R u23 (R Z1150 u21 21) 23) u31 31)⟩,⟨Z2346,(R Z5855 u126 126),Z2346,Z2346⟩,⟨Z3211,Z7013,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z176 1),(R Z4520 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R (R u29 (R Z1473 u21 21) 29) u31 31) u61 61),(R (R Z5413 u90 90) u126 126),(R (R (R u29 (R Z1473 u21 21) 29) u31 31) u61 61),(R (R (R u29 (R Z1473 u21 21) 29) u31 31) u61 61)⟩,⟨Z2623,Z6206,Z2623,Z2623⟩,⟨Z3548,(R (R Z7193 u31 31) u80 80),Z3548,Z3548⟩⟩,⟨⟨(R Z461 u14 14),(R Z4614 u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u53 Z1887 53),Z5663,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2756 53),(R (R Z6582 u31 31) u108 108),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3745,Z7349,Z3745,Z3745⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4724 u126 126),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u121 Z2112 121),(R Z5751 u103 103),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2938 121),Z6897,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z3930 u103 103),Z7499,(R Z3930 u103 103),(R Z3930 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4346,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5324 u90 90),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u112 (R u78 Z2387 78) 112),(R Z5872 u126 126),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨Z3321,(R Z7048 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4545 u103 103) u126 126),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1723,(R Z5455 u103 103),Z1723,Z1723⟩,⟨Z2674,(R Z6302 u80 80),Z2674,Z2674⟩,⟨Z3586,(R Z7229 u31 31),Z3586,Z3586⟩⟩,⟨⟨Z543,Z4638,Z543,Z543⟩,⟨Z1943,Z5682,Z1943,Z1943⟩,⟨(R u53 Z2817 53),(R Z6677 u108 108),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3792,(R Z7412 u80 80),Z3792,Z3792⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z5091 u86 86) u103 103),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2161,Z5776,Z2161,Z2161⟩,⟨(R u57 Z2955 57),Z6919,(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R Z4158 u86 86),Z7553,(R Z4158 u86 86),(R Z4158 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4366,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1366 u31 31),(R (R (R Z5371 u90 90) u103 103) u126 126),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2439,Z6033,Z2439,Z2439⟩,⟨Z3378,(R Z7113 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z335 4),Z4570,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1773,Z5478,Z1773,Z1773⟩,⟨Z2706,Z6374,Z2706,Z2706⟩,⟨Z3677,(R Z7261 u31 31),Z3677,Z3677⟩⟩,⟨⟨(R u68 Z586 68),Z4682,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1975,(R Z5705 u126 126),Z1975,Z1975⟩,⟨Z2891,Z6750,Z2891,Z2891⟩,⟨Z3830,(R (R Z7439 u80 80) u108 108),Z3830,Z3830⟩⟩,⟨⟨(R Z968 u87 87),(R (R Z5138 u86 86) u103 103),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2212,(R Z5794 u126 126),Z2212,Z2212⟩,⟨(R u57 Z3015 57),(R (R Z6941 u80 80) u108 108),(R u57 Z3015 57),(R u57 Z3015 57)⟩,⟨(R Z4185 u86 86),Z7637,(R Z4185 u86 86),(R Z4185 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4496,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1398,(R Z5391 u90 90),Z1398,Z1398⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6110 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3473,Z7159,Z3473,Z3473⟩⟩,⟨⟨(R Z384 u80 80),Z4588,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u4 Z1833 4),(R Z5501 u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z6460 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3719,(R Z7296 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z4704 u126 126),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨Z2053,(R Z5727 u103 103),Z2053,Z2053⟩,⟨(R u57 Z2918 57),Z6798,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3877,(R Z7470 u80 80),Z3877,Z3877⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5159 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2266,Z5823,Z2266,Z2266⟩,⟨(R u64 Z3070 64),Z6979,(R u64 Z3070 64),(R u64 Z3070 64)⟩,⟨(R Z4282 u90 90),(R Z7697 u31 31),(R Z4282 u90 90),(R Z4282 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4325 u103 103),(R (R Z7787 u31 31) u108 108),(R u65 Z20 65)⟩,⟨(R (R u23 (R Z1155 u21 21) 23) u31 31),(R Z5189 u86 86),(R (R u23 (R Z1155 u21 21) 23) u31 31),(R (R u23 (R Z1155 u21 21) 23) u31 31)⟩,⟨Z2354,(R Z5860 u126 126),Z2354,Z2354⟩,⟨(R Z3258 u128 128),Z7019,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4529 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5417 u90 90) u126 126),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2649,Z6218,Z2649,Z2649⟩,⟨Z3566,(R (R Z7197 u80 80) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z473 78),Z4618,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u117 Z1914 117),Z5668,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),Z6602,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3763,(R Z7378 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z845 65),(R Z4729 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2123 121),Z5757,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),Z6904,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3970,(R Z7513 u31 31),Z3970,Z3970⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4353,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5353 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2413,Z5962,Z2413,Z2413⟩,⟨Z3337,(R (R Z7073 u31 31) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z281,(R Z4550 u103 103),Z281,Z281⟩,⟨Z1734,(R Z5461 u103 103),Z1734,Z1734⟩,⟨Z2680,(R Z6322 u80 80),Z2680,Z2680⟩,⟨Z3594,Z7235,Z3594,Z3594⟩⟩,⟨⟨(R u4 Z548 4),(R Z4642 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1947,Z5686,Z1947,Z1947⟩,⟨(R u53 (R u23 Z2821 23) 53),Z6702,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,⟨Z3800,(R Z7421 u80 80),Z3800,Z3800⟩⟩,⟨⟨Z917,(R Z5096 u86 86),Z917,Z917⟩,⟨(R Z2183 u108 108),Z5780,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z2980 121),Z6924,(R u121 Z2980 121),(R u121 Z2980 121)⟩,⟨(R Z4167 u86 86),Z7576,(R Z4167 u86 86),(R Z4167 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4472 u103 103),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1375,(R Z5376 u90 90),Z1375,Z1375⟩,⟨(R u112 (R (R Z2502 u80 80) u108 108) 112),(R Z6042 u80 80),(R u112 (R (R Z2502 u80 80) u108 108) 112),(R u112 (R (R Z2502 u80 80) u108 108) 112)⟩,⟨Z3417,Z7120,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z345 4),Z4576,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1789,Z5483,Z1789,Z1789⟩,⟨Z2713,Z6394,Z2713,Z2713⟩,⟨Z3684,(R Z7273 u108 108),Z3684,Z3684⟩⟩,⟨⟨(R u29 (R u15 Z613 15) 29),(R Z4688 u126 126),(R u29 (R u15 Z613 15) 29),(R u29 (R u15 Z613 15) 29)⟩,⟨Z1982,(R Z5709 u103 103),Z1982,Z1982⟩,⟨Z2898,Z6760,Z2898,Z2898⟩,⟨Z3839,(R (R Z7454 u31 31) u80 80),Z3839,Z3839⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5143 u86 86) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2233,Z5804,Z2233,Z2233⟩,⟨(R u121 Z3029 121),Z6946,(R u121 Z3029 121),(R u121 Z3029 121)⟩,⟨(R Z4254 u90 90),Z7641,(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4504,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1425 96),(R (R Z5395 u90 90) u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2581,(R Z6136 u31 31),Z2581,Z2581⟩,⟨Z3501,Z7176,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z395 1),Z4598,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u4 Z1838 4),Z5505,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R Z6474 u108 108),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3725,(R Z7301 u80 80),Z3725,Z3725⟩⟩,⟨⟨(R u15 Z709 15),Z4709,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u112 Z2070 112),(R Z5731 u103 103),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2926 57),Z6825,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3881,(R Z7477 u80 80),Z3881,Z3881⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5163 u86 86) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2302,Z5827,Z2302,Z2302⟩,⟨Z3093,Z6988,Z3093,Z3093⟩,⟨(R Z4294 u90 90),(R Z7707 u108 108),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4330,Z7800,(R u65 Z24 65)⟩,⟨(R u23 Z1189 23),(R Z5315 u90 90),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z5864 u126 126),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨(R u64 Z3265 64),(R Z7028 u108 108),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4534 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u1 Z1663 1),Z5446,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R Z6258 u31 31),Z2663,Z2663⟩,⟨Z3574,Z7202,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z499 15),Z4628,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1928,Z5672,Z1928,Z1928⟩,⟨(R u117 Z2780 117),Z6622,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3780,Z7392,Z3780,Z3780⟩⟩,⟨⟨Z864,(R (R Z5073 u86 86) u90 90),Z864,Z864⟩,⟨Z2131,Z5762,Z2131,Z2131⟩,⟨(R u57 Z2947 57),Z6909,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4142 u86 86),(R Z7532 u31 31),(R Z4142 u86 86),(R Z4142 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4357,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1310 u30 30),(R Z5359 u90 90),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u15 Z2417 15),Z5982,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3352,(R Z7079 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u23 Z297 23),Z4557,(R u23 Z297 23),(R u23 Z297 23)⟩,⟨Z1755,Z5465,Z1755,Z1755⟩,⟨Z2694,(R Z6336 u80 80),Z2694,Z2694⟩,⟨Z3620,(R Z7243 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z557 4),Z4648,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1961,Z5697,Z1961,Z1961⟩,⟨(R u117 Z2843 117),(R Z6722 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3806,(R (R Z7429 u80 80) u108 108),Z3806,Z3806⟩⟩,⟨⟨(R u23 Z930 23),(R (R Z5100 u86 86) u126 126),(R u23 Z930 23),(R u23 Z930 23)⟩,⟨Z2187,(R Z5784 u126 126),Z2187,Z2187⟩,⟨(R u57 Z3001 57),Z6929,(R u57 Z3001 57),(R u57 Z3001 57)⟩,⟨(R Z4174 u86 86),Z7586,(R Z4174 u86 86),(R Z4174 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4478,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1388,(R (R Z5380 u90 90) u126 126),Z1388,Z1388⟩,⟨(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128),Z6058,(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128)⟩,⟨Z3424,(R Z7137 u31 31),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z352 4),Z4580,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1816 u103 103),Z5487,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2717,Z6418,Z2717,Z2717⟩,⟨Z3692,Z7281,Z3692,Z3692⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4693,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1990,(R Z5716 u103 103),Z1990,Z1990⟩,⟨(R Z2907 u128 128),(R Z6782 u80 80),(R Z2907 u128 128),(R Z2907 u128 128)⟩,⟨Z3861,(R (R Z7458 u31 31) u80 80),Z3861,Z3861⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5147 u86 86) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2238 u108 108),Z5808,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z3039 121),Z6955,(R u121 Z3039 121),(R u121 Z3039 121)⟩,⟨(R (R Z4270 u90 90) u103 103),Z7664,(R (R Z4270 u90 90) u103 103),(R (R Z4270 u90 90) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4509,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1430,(R Z5405 u90 90),Z1430,Z1430⟩,⟨Z2602,Z6162,Z2602,Z2602⟩,⟨Z3531,Z7181,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z422 65),Z4604,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u68 Z1857 68),(R Z5653 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),(R Z6500 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3730,(R Z7311 u31 31),Z3730,Z3730⟩⟩,⟨⟨(R u15 Z716 15),(R Z4716 u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u112 Z2076 112),(R Z5743 u103 103),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2930 121),Z6866,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3885,(R Z7483 u80 80),Z3885,Z3885⟩⟩,⟨⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R Z5168 u86 86),(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨(R Z2320 u61 61),Z5831,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3102 u108 108),(R Z7002 u31 31),(R Z3102 u108 108),(R Z3102 u108 108)⟩,⟨(R Z4300 u90 90),Z7716,(R Z4300 u90 90),(R Z4300 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4308 u90 90) u126 126),(R (R Z7771 u31 31) u108 108),(R u1 Z9 1)⟩,⟨(R (R Z1100 u21 21) u30 30),(R Z5179 u86 86),(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨Z2342,Z5836,Z2342,Z2342⟩,⟨(R u64 Z3170 64),(R Z7007 u31 31),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4516 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R (R Z5410 u90 90) u126 126),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61)⟩,⟨Z2610,Z6186,Z2610,Z2610⟩,⟨Z3540,(R Z7189 u80 80),Z3540,Z3540⟩⟩,⟨⟨Z436,Z4609,Z436,Z436⟩,⟨(R u53 Z1879 53),(R Z5660 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2753,Z6526,Z2753,Z2753⟩,⟨Z3738,Z7341,Z3738,Z3738⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R Z4721 u126 126),(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u57 Z2095 57),(R (R Z5748 u103 103) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2935 121),Z6890,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3892,Z7493,Z3892,Z3892⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4338,(R Z7824 u108 108),(R u65 Z29 65)⟩,⟨(R (R Z1231 u86 86) u87 87),(R Z5321 u90 90),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R u78 Z2381 78),(R Z5869 u126 126),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),Z7042,(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4541 u103 103),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u65 Z1700 65),(R Z5452 u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,Z6286,Z2671,Z2671⟩,⟨Z3582,(R Z7218 u31 31),Z3582,Z3582⟩⟩,⟨⟨Z535,Z4635,Z535,Z535⟩,⟨Z1937,(R Z5678 u126 126),Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z6666,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3787,(R (R Z7406 u80 80) u108 108),Z3787,Z3787⟩⟩,⟨⟨Z888,(R (R (R Z5086 u86 86) u90 90) u126 126),Z888,Z888⟩,⟨Z2151,Z5767,Z2151,Z2151⟩,⟨(R u57 Z2952 57),Z6914,(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨(R Z4150 u86 86),Z7542,(R Z4150 u86 86),(R Z4150 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4362 u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1349,(R (R Z5365 u90 90) u103 103),Z1349,Z1349⟩,⟨(R u112 Z2428 112),Z6006,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3373,Z7091,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4566,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1764,Z5473,Z1764,Z1764⟩,⟨Z2703,(R Z6366 u31 31),Z2703,Z2703⟩,⟨Z3647,(R Z7258 u31 31),Z3647,Z3647⟩⟩,⟨⟨(R u4 Z566 4),Z4678,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1972,Z5702,Z1972,Z1972⟩,⟨(R u64 Z2877 64),Z6734,(R u64 Z2877 64),(R u64 Z2877 64)⟩,⟨Z3827,(R Z7436 u80 80),Z3827,Z3827⟩⟩,⟨⟨(R Z964 u87 87),(R Z5132 u86 86),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2202,Z5790,Z2202,Z2202⟩,⟨(R u57 Z3012 57),(R Z6938 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩,⟨(R (R Z4181 u86 86) u126 126),Z7612,(R (R Z4181 u86 86) u126 126),(R (R Z4181 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4492,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1393,(R Z5387 u90 90),Z1393,Z1393⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6078,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3470,Z7149,Z3470,Z3470⟩⟩,⟨⟨(R u68 Z372 68),Z4585,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u4 Z1827 4),Z5498,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),Z6441,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3713,Z7290,Z3713,Z3713⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4700,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨Z2003,(R (R Z5723 u103 103) u126 126),Z2003,Z2003⟩,⟨(R u57 Z2914 57),(R Z6790 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3874,(R Z7466 u80 80),Z3874,Z3874⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5155 u86 86) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2245,(R Z5814 u126 126),Z2245,Z2245⟩,⟨(R u64 Z3059 64),Z6975,(R u64 Z3059 64),(R u64 Z3059 64)⟩,⟨(R Z4277 u90 90),(R Z7678 u108 108),(R Z4277 u90 90),(R Z4277 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4312 u90 90),(R Z7780 u31 31),(R u1 Z15 1)⟩,⟨(R (R u23 (R Z1151 u21 21) 23) u31 31),(R Z5183 u86 86),(R (R u23 (R Z1151 u21 21) 23) u31 31),(R (R u23 (R Z1151 u21 21) 23) u31 31)⟩,⟨Z2347,Z5856,Z2347,Z2347⟩,⟨(R (R Z3237 u31 31) u61 61),Z7016,(R (R Z3237 u31 31) u61 61),(R (R Z3237 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4521 u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1586 96),(R Z5414 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2634,Z6210,Z2634,Z2634⟩,⟨Z3550,(R Z7194 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R Z462 u14 14),(R Z4615 u126 126),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u53 Z1891 53),Z5664,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2757 53),(R Z6588 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3747,(R (R Z7365 u31 31) u108 108),Z3747,Z3747⟩⟩,⟨⟨(R u1 Z814 1),Z4725,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2115 121),(R (R Z5752 u103 103) u126 126),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2939 121),Z6898,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3958,Z7501,Z3958,Z3958⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4349,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5325 u90 90) u126 126),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z5953,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨Z3325,Z7049,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4546 u103 103) u126 126),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1724,(R Z5456 u103 103),Z1724,Z1724⟩,⟨Z2677,(R Z6306 u80 80),Z2677,Z2677⟩,⟨Z3589,Z7232,Z3589,Z3589⟩⟩,⟨⟨(R Z544 u79 79),Z4639,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1944,Z5683,Z1944,Z1944⟩,⟨(R u53 Z2818 53),(R Z6678 u108 108),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3795,(R (R Z7414 u31 31) u80 80),Z3795,Z3795⟩⟩,⟨⟨(R Z914 u90 90),(R Z5092 u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2162,(R Z5777 u126 126),Z2162,Z2162⟩,⟨(R u57 Z2956 57),Z6920,(R u57 Z2956 57),(R u57 Z2956 57)⟩,⟨(R Z4160 u86 86),Z7562,(R Z4160 u86 86),(R Z4160 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4368,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1367 u31 31),(R (R Z5372 u90 90) u103 103),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6034,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3380,Z7114,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z339 4),Z4572,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1777,(R Z5479 u126 126),Z1777,Z1777⟩,⟨Z2707,Z6378,Z2707,Z2707⟩,⟨Z3680,(R Z7263 u31 31),Z3680,Z3680⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4684,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1976,Z5706,Z1976,Z1976⟩,⟨Z2892,(R Z6755 u31 31),Z2892,Z2892⟩,⟨Z3833,(R Z7440 u80 80),Z3833,Z3833⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z5139 u86 86) u103 103),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2214,Z5795,Z2214,Z2214⟩,⟨(R u121 Z3026 121),(R Z6942 u80 80),(R u121 Z3026 121),(R u121 Z3026 121)⟩,⟨(R Z4186 u86 86),(R Z7638 u108 108),(R Z4186 u86 86),(R Z4186 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4498,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1415 u32 32),(R Z5392 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6116,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3475,(R Z7165 u108 108),Z3475,Z3475⟩⟩,⟨⟨Z387,Z4589,Z387,Z387⟩,⟨(R u4 Z1834 4),Z5502,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),Z6462,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3721,(R (R Z7298 u31 31) u80 80),Z3721,Z3721⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4705,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z2055 u48 48),(R Z5728 u103 103),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2920 57),Z6799,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3878,(R Z7471 u80 80),Z3878,Z3878⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5160 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2267 u48 48),Z5824,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u64 Z3071 64),Z6980,(R u64 Z3071 64),(R u64 Z3071 64)⟩,⟨(R Z4289 u90 90),(R (R Z7700 u31 31) u108 108),(R Z4289 u90 90),(R Z4289 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4326 u103 103),(R (R Z7789 u31 31) u108 108),(R u65 Z21 65)⟩,⟨Z1182,(R (R Z5190 u86 86) u126 126),Z1182,Z1182⟩,⟨Z2356,Z5861,Z2356,Z2356⟩,⟨(R Z3259 u128 128),Z7020,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4530 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1637 96),(R Z5443 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2660,Z6226,Z2660,Z2660⟩,⟨Z3568,(R Z7198 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u78 Z479 78),Z4620,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u117 Z1917 117),Z5669,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),Z6606,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3775,Z7380,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z849 65),(R Z4730 u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2125 121),Z5758,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z6905,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R (R Z4126 u86 86) u90 90),Z7518,(R (R Z4126 u86 86) u90 90),(R (R Z4126 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4354,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1296,(R Z5354 u90 90),Z1296,Z1296⟩,⟨(R u15 Z2414 15),Z5966,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3339,(R Z7074 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u23 (R u15 Z289 15) 23),(R Z4552 u103 103),(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨Z1746,(R (R Z5462 u103 103) u126 126),Z1746,Z1746⟩,⟨Z2691,(R Z6326 u80 80),Z2691,Z2691⟩,⟨Z3595,Z7236,Z3595,Z3595⟩⟩,⟨⟨(R u4 Z551 4),(R Z4643 u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1949,Z5694,Z1949,Z1949⟩,⟨(R u53 (R u23 Z2822 23) 53),Z6715,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,⟨Z3801,(R Z7423 u80 80),Z3801,Z3801⟩⟩,⟨⟨(R u23 Z922 23),(R Z5097 u86 86),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R Z2184 u108 108),(R Z5781 u126 126),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z2998 u90 90) u126 126),Z6925,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩,⟨(R Z4168 u86 86),(R Z7579 u31 31),(R Z4168 u86 86),(R Z4168 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4474,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1377,(R Z5377 u90 90),Z1377,Z1377⟩,⟨(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),Z6046,(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128)⟩,⟨Z3418,(R Z7123 u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z346 4),Z4577,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1813 u103 103),Z5484,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2714,Z6402,Z2714,Z2714⟩,⟨Z3686,Z7274,Z3686,Z3686⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),Z4689,(R u29 (R u15 Z615 15) 29),(R u29 (R u15 Z615 15) 29)⟩,⟨Z1984,(R Z5713 u103 103),Z1984,Z1984⟩,⟨Z2901,Z6761,Z2901,Z2901⟩,⟨Z3840,(R (R Z7455 u31 31) u80 80),Z3840,Z3840⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5144 u86 86) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2234,(R Z5805 u126 126),Z2234,Z2234⟩,⟨(R u121 Z3036 121),(R Z6950 u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩,⟨(R Z4265 u90 90),(R Z7656 u31 31),(R Z4265 u90 90),(R Z4265 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4505 u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1426 96),(R Z5396 u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2582,Z6138,Z2582,Z2582⟩,⟨Z3505,Z7177,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z396 1),Z4600,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u68 Z1848 68),(R Z5506 u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z6480,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3726,(R Z7303 u80 80),Z3726,Z3726⟩⟩,⟨⟨(R u15 Z710 15),Z4711,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u112 Z2071 112),(R Z5740 u103 103),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2927 57),Z6831,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3882,(R (R Z7479 u80 80) u108 108),Z3882,Z3882⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5164 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2316 u61 61),Z5828,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6989,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,⟨(R Z4296 u90 90),Z7708,(R Z4296 u90 90),(R Z4296 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4333,Z7805,(R u65 Z25 65)⟩,⟨(R u23 Z1192 23),(R (R Z5316 u90 90) u103 103),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R u112 Z2375 112),Z5865,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u64 Z3266 64),(R Z7029 u108 108),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4536 u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u65 Z1689 65),Z5448,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z6260 u31 31),Z2665,Z2665⟩,⟨Z3575,(R Z7206 u31 31),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z500 15),Z4629,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1929,Z5674,Z1929,Z1929⟩,⟨(R u117 Z2782 117),(R Z6634 u108 108),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3782,Z7395,Z3782,Z3782⟩⟩,⟨⟨Z877,(R (R (R Z5077 u86 86) u90 90) u103 103),Z877,Z877⟩,⟨Z2136,Z5763,Z2136,Z2136⟩,⟨(R u57 Z2948 57),Z6910,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4144 u86 86),(R Z7533 u31 31),(R Z4144 u86 86),(R Z4144 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4358,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1311 u30 30),(R Z5360 u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2418,Z5986,Z2418,Z2418⟩,⟨Z3353,Z7082,Z3353,Z3353⟩⟩,⟨⟨(R u23 (R u15 Z301 15) 23),Z4558,(R u23 (R u15 Z301 15) 23),(R u23 (R u15 Z301 15) 23)⟩,⟨Z1760,Z5467,Z1760,Z1760⟩,⟨Z2697,(R Z6342 u80 80),Z2697,Z2697⟩,⟨Z3633,Z7244,Z3633,Z3633⟩⟩,⟨⟨(R u4 Z560 4),Z4673,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1963,Z5698,Z1963,Z1963⟩,⟨Z2859,Z6725,Z2859,Z2859⟩,⟨Z3808,(R Z7430 u80 80),Z3808,Z3808⟩⟩,⟨⟨(R u23 Z935 23),(R Z5101 u86 86),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R Z2188 u108 108),Z5785,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u57 Z3002 57),(R Z6933 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩,⟨(R Z4176 u86 86),(R Z7598 u31 31),(R Z4176 u86 86),(R Z4176 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4480,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1389,(R Z5381 u90 90),Z1389,Z1389⟩,⟨Z2507,(R Z6065 u31 31),Z2507,Z2507⟩,⟨Z3462,(R (R Z7140 u31 31) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u4 Z353 4),(R Z4581 u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1817 u103 103),Z5494,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2718,Z6422,Z2718,Z2718⟩,⟨Z3696,(R Z7283 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u78 Z683 78),Z4694,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1995,(R Z5717 u103 103),Z1995,Z1995⟩,⟨Z2908,(R (R Z6784 u31 31) u80 80),Z2908,Z2908⟩,⟨Z3862,(R (R Z7459 u31 31) u80 80),Z3862,Z3862⟩⟩,⟨⟨(R u4 Z986 4),(R Z5148 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2239 u108 108),(R Z5809 u126 126),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 Z3040 121),Z6956,(R u121 Z3040 121),(R u121 Z3040 121)⟩,⟨(R (R Z4272 u90 90) u103 103),Z7665,(R (R Z4272 u90 90) u103 103),(R (R Z4272 u90 90) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4510,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1438 96),(R (R Z5406 u90 90) u126 126),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2605,Z6170,Z2605,Z2605⟩,⟨Z3534,Z7182,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z424 65),Z4605,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u68 Z1860 68),(R Z5654 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),Z6502,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3732,(R Z7323 u31 31),Z3732,Z3732⟩⟩,⟨⟨(R u15 Z718 15),Z4717,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z2079 u103 103),(R Z5744 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2931 121),Z6867,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3886,(R Z7484 u80 80),Z3886,Z3886⟩⟩,⟨⟨Z1088,(R Z5169 u86 86),Z1088,Z1088⟩,⟨(R Z2321 u61 61),Z5832,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7003 u31 31),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,⟨(R Z4302 u90 90),Z7719,(R Z4302 u90 90),(R Z4302 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4309 u90 90),(R Z7772 u31 31),(R u1 Z11 1)⟩,⟨(R (R Z1101 u21 21) u30 30),(R Z5180 u86 86),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨Z2344,(R Z5837 u126 126),Z2344,Z2344⟩,⟨(R u64 Z3172 64),Z7009,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4517 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R (R (R u29 (R Z1471 u21 21) 29) u30 30) u31 31) u61 61),(R Z5411 u90 90),(R (R (R (R u29 (R Z1471 u21 21) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1471 u21 21) 29) u30 30) u31 31) u61 61)⟩,⟨Z2611,(R Z6197 u31 31),Z2611,Z2611⟩,⟨Z3543,(R Z7190 u80 80),Z3543,Z3543⟩⟩,⟨⟨Z440,Z4612,Z440,Z440⟩,⟨(R u53 Z1883 53),(R (R Z5661 u103 103) u126 126),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2754 53),(R Z6570 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3739,(R Z7344 u31 31),Z3739,Z3739⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),(R Z4722 u126 126),(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u57 Z2099 57),(R Z5749 u103 103),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2936 121),(R Z6892 u31 31),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z3910 u90 90),Z7494,(R Z3910 u90 90),(R Z3910 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4340,Z7830,(R u65 Z30 65)⟩,⟨Z1235,(R Z5322 u90 90),Z1235,Z1235⟩,⟨(R u78 Z2383 78),Z5870,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),(R Z7044 u31 31),(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4542 u103 103),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1706,Z5453,Z1706,Z1706⟩,⟨Z2672,(R Z6294 u80 80),Z2672,Z2672⟩,⟨Z3583,Z7221,Z3583,Z3583⟩⟩,⟨⟨(R Z540 u79 79),Z4636,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1939,Z5679,Z1939,Z1939⟩,⟨(R u53 Z2809 53),(R Z6674 u108 108),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3789,(R Z7407 u80 80),Z3789,Z3789⟩⟩,⟨⟨Z894,(R (R Z5087 u86 86) u90 90),Z894,Z894⟩,⟨Z2154,Z5774,Z2154,Z2154⟩,⟨(R u57 Z2953 57),Z6915,(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R Z4154 u86 86),Z7548,(R Z4154 u86 86),(R Z4154 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4364 u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1363 u31 31),(R (R Z5369 u90 90) u103 103),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u112 Z2430 112),(R Z6010 u108 108),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3375,(R Z7098 u31 31),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4568,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1765,Z5475,Z1765,Z1765⟩,⟨Z2704,(R Z6368 u31 31),Z2704,Z2704⟩,⟨Z3671,(R Z7259 u31 31),Z3671,Z3671⟩⟩,⟨⟨(R u68 Z574 68),Z4680,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1973,(R Z5703 u126 126),Z1973,Z1973⟩,⟨(R u64 Z2879 64),Z6737,(R u64 Z2879 64),(R u64 Z2879 64)⟩,⟨Z3828,(R Z7437 u80 80),Z3828,Z3828⟩⟩,⟨⟨(R Z966 u87 87),(R Z5135 u86 86),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2204,Z5792,Z2204,Z2204⟩,⟨(R u57 Z3013 57),(R Z6939 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩,⟨(R (R Z4182 u86 86) u126 126),Z7621,(R (R Z4182 u86 86) u126 126),(R (R Z4182 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4493,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1394,(R (R Z5388 u90 90) u126 126),Z1394,Z1394⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6082 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3471,Z7154,Z3471,Z3471⟩⟩,⟨⟨(R u68 Z373 68),Z4586,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u4 Z1828 4),Z5499,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),Z6442,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3716,(R Z7294 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z4701 u126 126),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z2030,(R Z5724 u103 103),Z2030,Z2030⟩,⟨(R u57 Z2916 57),Z6793,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3875,(R Z7468 u80 80),Z3875,Z3875⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5156 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2250,Z5815,Z2250,Z2250⟩,⟨Z3068,Z6976,Z3068,Z3068⟩,⟨(R Z4278 u90 90),(R Z7679 u108 108),(R Z4278 u90 90),(R Z4278 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4322,(R Z7784 u31 31),(R u1 Z16 1)⟩,⟨(R (R u23 (R Z1153 u21 21) 23) u31 31),(R (R Z5185 u86 86) u126 126),(R (R u23 (R Z1153 u21 21) 23) u31 31),(R (R u23 (R Z1153 u21 21) 23) u31 31)⟩,⟨Z2348,(R Z5858 u126 126),Z2348,Z2348⟩,⟨Z3256,(R Z7017 u108 108),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z202 65),(R Z4522 u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R Z5415 u90 90) u126 126),(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨Z2635,(R Z6214 u108 108),Z2635,Z2635⟩,⟨Z3563,(R Z7195 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z464,(R Z4616 u126 126),Z464,Z464⟩,⟨(R u117 Z1905 117),Z5666,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),(R Z6593 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3749,(R Z7366 u31 31),Z3749,Z3749⟩⟩,⟨⟨(R u65 Z840 65),Z4726,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2119 121),Z5753,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2940 121),Z6901,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3963,Z7508,Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4350,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1276 121),(R Z5326 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,Z5954,Z2401,Z2401⟩,⟨Z3331,Z7050,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4548 u103 103) u126 126),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1726,(R Z5458 u103 103),Z1726,Z1726⟩,⟨Z2678,(R (R Z6314 u31 31) u80 80),Z2678,Z2678⟩,⟨Z3591,(R Z7233 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R Z545 u79 79),Z4640,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1945,Z5684,Z1945,Z1945⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z6682 u108 108),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,⟨Z3797,(R Z7416 u80 80),Z3797,Z3797⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5093 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2171,Z5778,Z2171,Z2171⟩,⟨(R u121 Z2974 121),Z6921,(R u121 Z2974 121),(R u121 Z2974 121)⟩,⟨(R Z4165 u86 86),Z7567,(R Z4165 u86 86),(R Z4165 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4469 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1370,(R Z5373 u90 90),Z1370,Z1370⟩,⟨(R u112 Z2482 112),Z6038,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3412,Z7115,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z340 4),Z4573,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1782,Z5480,Z1782,Z1782⟩,⟨Z2709,(R Z6382 u108 108),Z2709,Z2709⟩,⟨Z3682,Z7265,Z3682,Z3682⟩⟩,⟨⟨Z599,(R Z4685 u126 126),Z599,Z599⟩,⟨Z1978,(R Z5707 u126 126),Z1978,Z1978⟩,⟨Z2895,Z6757,Z2895,Z2895⟩,⟨Z3835,(R Z7441 u80 80),Z3835,Z3835⟩⟩,⟨⟨Z970,(R (R Z5140 u86 86) u103 103),Z970,Z970⟩,⟨Z2215,Z5802,Z2215,Z2215⟩,⟨(R u121 Z3027 121),(R Z6943 u80 80),(R u121 Z3027 121),(R u121 Z3027 121)⟩,⟨(R Z4187 u86 86),Z7639,(R Z4187 u86 86),(R Z4187 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4501,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1419 u32 32),(R Z5393 u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2560,Z6122,Z2560,Z2560⟩,⟨Z3489,(R Z7173 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z389 1),Z4592,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u4 Z1836 4),Z5503,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),Z6466,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3722,(R Z7299 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z706 15),Z4706,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z2056 u48 48),(R Z5729 u103 103),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2921 57),(R Z6801 u108 108),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3879,(R Z7472 u80 80),Z3879,Z3879⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5161 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2268 u48 48),Z5825,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3072,(R Z6983 u31 31),Z3072,Z3072⟩,⟨(R Z4290 u90 90),(R Z7701 u31 31),(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4328 u103 103),Z7797,(R u65 Z22 65)⟩,⟨(R u23 Z1185 23),(R Z5191 u86 86),(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨Z2365,(R Z5862 u126 126),Z2365,Z2365⟩,⟨(R Z3260 u128 128),Z7025,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4532 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5444,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2661,(R Z6234 u80 80),Z2661,Z2661⟩,⟨Z3570,(R Z7199 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R Z490 u90 90),Z4625,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1919 u103 103),(R Z5670 u126 126),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2762 53),(R Z6610 u108 108),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3776,Z7386,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z851 65),(R Z4731 u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2126 121),(R Z5759 u126 126),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2945 121),Z6906,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R Z4129 u86 86),Z7520,(R Z4129 u86 86),(R Z4129 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4355,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1302,(R Z5355 u90 90),Z1302,Z1302⟩,⟨Z2415,(R Z5970 u80 80),Z2415,Z2415⟩,⟨Z3341,(R (R Z7077 u80 80) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z290 15),Z4553,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1750,(R Z5463 u103 103),Z1750,Z1750⟩,⟨Z2692,(R (R Z6330 u80 80) u108 108),Z2692,Z2692⟩,⟨Z3596,(R Z7239 u31 31),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z554 4),(R Z4644 u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1950,Z5695,Z1950,Z1950⟩,⟨(R u117 Z2833 117),(R Z6716 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3803,(R (R Z7425 u31 31) u80 80),Z3803,Z3803⟩⟩,⟨⟨(R u23 Z924 23),(R Z5098 u86 86),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R Z2185 u108 108),Z5782,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2999,Z6926,Z2999,Z2999⟩,⟨(R Z4169 u86 86),(R Z7583 u108 108),(R Z4169 u86 86),(R Z4169 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4475,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1379,(R Z5378 u90 90),Z1379,Z1379⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z6050,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,⟨Z3420,Z7124,Z3420,Z3420⟩⟩,⟨⟨(R u4 Z347 4),Z4578,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1814 u103 103),Z5485,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2715,(R Z6414 u31 31),Z2715,Z2715⟩,⟨Z3688,Z7275,Z3688,Z3688⟩⟩,⟨⟨(R u78 Z632 78),Z4690,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1985,(R Z5714 u103 103),Z1985,Z1985⟩,⟨Z2904,Z6775,Z2904,Z2904⟩,⟨Z3841,(R (R (R Z7456 u31 31) u80 80) u108 108),Z3841,Z3841⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5145 u86 86) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2236 u108 108),Z5806,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z3037 121),Z6953,(R u121 Z3037 121),(R u121 Z3037 121)⟩,⟨(R Z4266 u90 90),(R Z7658 u31 31),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4506 u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1427 96),(R Z5403 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2585,(R Z6150 u108 108),Z2585,Z2585⟩,⟨Z3527,(R Z7179 u31 31),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z415 65),Z4601,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u68 Z1851 68),Z5507,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),Z6486,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3727,(R Z7304 u80 80),Z3727,Z3727⟩⟩,⟨⟨(R u15 Z712 15),(R Z4713 u126 126),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z2072,(R (R Z5741 u103 103) u126 126),Z2072,Z2072⟩,⟨(R u57 Z2928 57),(R Z6834 u108 108),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3883,(R (R Z7480 u80 80) u108 108),Z3883,Z3883⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5166 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2318 u61 61),Z5829,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R Z3100 u128 128),Z6990,(R Z3100 u128 128),(R Z3100 u128 128)⟩,⟨(R Z4297 u90 90),(R Z7713 u108 108),(R Z4297 u90 90),(R Z4297 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4334,(R Z7808 u108 108),(R u65 Z26 65)⟩,⟨(R Z1208 u32 32),(R Z5317 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u112 Z2376 112),(R Z5866 u126 126),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u64 Z3269 64),Z7031,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4537 u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u65 Z1692 65),Z5449,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z6262,Z2666,Z2666⟩,⟨Z3577,Z7212,Z3577,Z3577⟩⟩,⟨⟨(R u15 Z512 15),Z4632,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1931,Z5675,Z1931,Z1931⟩,⟨(R u117 Z2785 117),Z6638,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3783,(R Z7398 u80 80),Z3783,Z3783⟩⟩,⟨⟨Z879,(R (R Z5080 u86 86) u90 90),Z879,Z879⟩,⟨Z2143,Z5764,Z2143,Z2143⟩,⟨(R u57 Z2949 57),Z6911,(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨(R (R Z4145 u86 86) u103 103),(R (R Z7534 u31 31) u108 108),(R (R Z4145 u86 86) u103 103),(R (R Z4145 u86 86) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4359,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1312,(R (R Z5361 u90 90) u126 126),Z1312,Z1312⟩,⟨(R u15 Z2419 15),(R Z5996 u31 31),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3355,Z7083,Z3355,Z3355⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4559,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1761,Z5469,Z1761,Z1761⟩,⟨Z2698,Z6350,Z2698,Z2698⟩,⟨Z3635,Z7245,Z3635,Z3635⟩⟩,⟨⟨(R u4 Z561 4),Z4674,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1966,Z5699,Z1966,Z1966⟩,⟨Z2865,(R Z6726 u108 108),Z2865,Z2865⟩,⟨Z3809,(R Z7431 u80 80),Z3809,Z3809⟩⟩,⟨⟨Z941,(R Z5128 u86 86),Z941,Z941⟩,⟨Z2189,(R Z5786 u126 126),Z2189,Z2189⟩,⟨(R u57 Z3003 57),(R Z6934 u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩,⟨(R Z4177 u86 86),(R Z7599 u31 31),(R Z4177 u86 86),(R Z4177 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4482,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1390,(R Z5382 u90 90),Z1390,Z1390⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6068 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3465,(R Z7141 u31 31),Z3465,Z3465⟩⟩,⟨⟨(R u68 Z361 68),(R Z4582 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1818,Z5495,Z1818,Z1818⟩,⟨(R u53 Z2722 53),Z6426,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3707,(R Z7284 u108 108),Z3707,Z3707⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4696,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1998,(R Z5720 u103 103),Z1998,Z1998⟩,⟨(R Z2909 u128 128),(R Z6787 u80 80),(R Z2909 u128 128),(R Z2909 u128 128)⟩,⟨Z3866,(R Z7461 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R u4 Z987 4),(R Z5149 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2240 u108 108),Z5811,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z3041 121),Z6960,(R u121 Z3041 121),(R u121 Z3041 121)⟩,⟨(R Z4273 u90 90),Z7667,(R Z4273 u90 90),(R Z4273 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4511,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1439 96),(R Z5407 u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2607,(R Z6174 u80 80),Z2607,Z2607⟩,⟨Z3536,(R Z7183 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z427 65),Z4606,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u68 Z1863 68),(R Z5655 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),Z6510,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3733,(R Z7334 u31 31),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z720 15),Z4718,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z2083,(R (R Z5745 u103 103) u126 126),Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R Z6876 u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3888,(R Z7486 u80 80),Z3888,Z3888⟩⟩,⟨⟨(R (R Z1097 u21 21) u30 30),(R (R Z5170 u86 86) u126 126),(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨Z2322,(R Z5833 u126 126),Z2322,Z2322⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7004 u31 31) u108 108),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,⟨(R Z4304 u90 90),Z7721,(R Z4304 u90 90),(R Z4304 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28943 ok28943)
