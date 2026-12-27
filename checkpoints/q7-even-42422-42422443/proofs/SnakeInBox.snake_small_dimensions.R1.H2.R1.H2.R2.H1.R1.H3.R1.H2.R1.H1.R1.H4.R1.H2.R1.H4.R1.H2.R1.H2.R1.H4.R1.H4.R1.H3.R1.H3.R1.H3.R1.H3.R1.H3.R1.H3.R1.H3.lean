import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s29531 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490077) (lf 7674674281662374150170) (lf 90117)) (node (lf 56628540137507) (lf 1035951068658057312) (lf 56628540137507) (lf 56628540137507)) (node (lf 5302231115) (lf 1135007169977974838) (lf 5302231115) (lf 5302231115)) (node (lf 123709890896033) (lf 1022408385615937568) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1812062219) (lf 3375445) (lf 8117414170323392626744) (lf 1812062219)) (node (lf 103915728511141) (lf 981886979388424220) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465169) (lf 9371954907919625748556) (lf 5436465169) (lf 5436465169)) (node (lf 1958059) (lf 122052435230782) (lf 1958059) (lf 1958059))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 9297942734051098345516) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882133) (lf 8412724221582542372950) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007219) (lf 747674508118507532) (lf 2007219) (lf 2007219))) (node (node (lf 33537051025421) (lf 1026920779524898870) (lf 33537051025421) (lf 33537051025421)) (node (lf 12617908384) (lf 8486430111093989425198) (lf 12617908384) (lf 12617908384)) (node (lf 138553499295948) (lf 1022435872064864268) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548160517701820) (lf 8117288049742616723476) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597575) (lf 3506477) (lf 846764695037116448) (lf 1597575)) (node (lf 8486322024707295297670) (lf 126451891093509) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140365) (lf 1144016568389894202) (lf 51132727140365) (lf 51132727140365)) (node (lf 107598678076773038304280644) (lf 124805576114212) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000833945388945089052676) (lf 3440987) (lf 8191327249606954909756) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169894) (lf 113255335444508) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 963883578008715342) (lf 1728595) (lf 1728595)) (node (lf 7315497005) (lf 1044959922079203408) (lf 7315497005) (lf 7315497005))) (node (node (lf 14429659287) (lf 117656670355484) (lf 14429659287) (lf 14429659287)) (node (lf 11511308765289750265880) (lf 918828890037256236) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1794139) (lf 9298167939321234718810) (lf 1794139) (lf 1794139)) (node (lf 8389566549) (lf 999876089398935564) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805797007) (lf 1135009369605242938) (lf 10805797007) (lf 10805797007)) (node (lf 97926681115941660810297348) (lf 9298167915131978907694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202833862875) (lf 1022435872199081998) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523817057) (lf 8191201126827155750932) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 122887) (lf 3326265) (lf 8560280130087163756576) (lf 122887)) (node (lf 11879653541) (lf 1144052852743716988) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132676) (lf 1026922977675739194) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 1022438072832983078) (lf 1908841) (lf 1908841))) (node (node (lf 1140973581) (lf 3408231) (lf 8191345269503022563398) (lf 1140973581)) (node (lf 11879702697) (lf 139646433132572) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632900) (lf 1144027563506466894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735087) (lf 6789068428839538032652) (lf 8523735087) (lf 8523735087))) (node (node (lf 5973155865) (lf 918828890909671468) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124557991190806554) (lf 8412697176895033917484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029609626) (lf 9298194964217533874272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114783975) (lf 6493974567954688507918) (lf 17114783975) (lf 17114783975))) (node (node (lf 53328528777233) (lf 113257751363589) (lf 53328528777233) (lf 53328528777233)) (node (lf 118211393151171) (lf 7896125297933001785398) (lf 118211393151171) (lf 118211393151171)) (node (lf 17114587351) (lf 1022435872601735188) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 8117288050842128351254) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384583) (lf 3211591) (lf 8560136018197622521894) (lf 1384583)) (node (lf 12550791339) (lf 1035923578652311580) (lf 12550791339) (lf 12550791339)) (node (lf 122609573945543) (lf 112158239785036) (lf 122609573945543) (lf 122609573945543)) (node (lf 893003) (lf 1022435875017654328) (lf 893003) (lf 893003))) (node (node (lf 11879587985) (lf 3424627) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 123153356161052) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 1035951066443415636) (lf 122610110881991) (lf 122610110881991)) (node (lf 663601) (lf 8117261023746805940236) (lf 663601) (lf 663601))) (node (node (lf 10404369013426366930962) (lf 981880385204600878) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 2072765) (lf 8486322024702932336686) (lf 2072765) (lf 2072765)) (node (lf 53332555767837) (lf 1022395190134030348) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007707) (lf 8117243013746342936596) (lf 1007707) (lf 1007707))) (node (node (lf 11476983971) (lf 1008923970718318597) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 9298122883533751631926) (lf 7047028805) (lf 7047028805)) (node (lf 53332555800609) (lf 1044959918186889238) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227925) (lf 6936696432321592819738) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3277089) (lf 8560136011600552755226) (lf 155659)) (node (lf 88859811120682653817520134) (lf 1135030260460388448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 8486421110491804434490) (lf 6107553867) (lf 6107553867)) (node (lf 1013431976714698912) (lf 124805307678752) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11476770955) (lf 3490133) (lf 8191327247407931654200) (lf 11476770955)) (node (lf 130304812916909) (lf 102262634922012) (lf 130304812916909) (lf 130304812916909)) (node (lf 123709085573325) (lf 9298194953222417596492) (lf 123709085573325) (lf 123709085573325)) (node (lf 1663147) (lf 1022435875822960708) (lf 1663147) (lf 1663147))) (node (node (lf 46731190542357) (lf 3506559) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 8264961094718503436332) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865689) (lf 9371954913417183887446) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056419) (lf 7674638245168773726220) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477269) (lf 100064484589622) (lf 33537319477269) (lf 33537319477269)) (node (lf 13356277955) (lf 981880382318870574) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701915) (lf 1022439170599796748) (lf 69825498701915) (lf 69825498701915)) (node (lf 69826438225983) (lf 6936723450620822208532) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1335443) (lf 3457327) (lf 990879885126254624) (lf 1335443)) (node (lf 3825541159) (lf 1135033558995271782) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114947084) (lf 9298122885732774887482) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9003074085041039229124) (lf 1022435873675477028) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 918828891648401540) (lf 3162463) (lf 972886377069330494) (lf 918828891648401540)) (node (lf 97318524477583) (lf 1026933971449659420) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933395) (lf 981897976518230094) (lf 5704933395) (lf 5704933395)) (node (lf 16980484301) (lf 1022439175968505948) (lf 16980484301) (lf 16980484301))) (node (node (lf 14429905047) (lf 125353386082332) (lf 14429905047) (lf 14429905047)) (node (lf 12416639129) (lf 9371873825534146887724) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357961290) (lf 9298185953719744233562) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2007269) (lf 8560226075896518934540) (lf 2007269) (lf 2007269))) (node (node (lf 14966595727) (lf 112159112200268) (lf 14966595727) (lf 14966595727)) (node (lf 918844288368394372) (lf 9298185929530488422446) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101321431) (lf 1022399588717477908) (lf 15101321431) (lf 15101321431)) (node (lf 1024097) (lf 990873288056487956) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1171591) (lf 3473723) (lf 8117396144929766834212) (lf 1171591)) (node (lf 15637815465) (lf 837764092583575580) (lf 15637815465) (lf 15637815465)) (node (lf 8707854107422429315212) (lf 9371981919621785370682) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121032807) (lf 1022424879364341808) (lf 8121032807) (lf 8121032807))) (node (node (lf 2214731789) (lf 3539303) (lf 2214731789) (lf 2214731789)) (node (lf 797232803100295312) (lf 1035945568885194780) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726248130400518164) (lf 1026938369496236116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040911023) (lf 8117234002149041668108) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563877015) (lf 963864887317676076) (lf 14563877015) (lf 14563877015)) (node (lf 9224218816401005428890) (lf 1008900882584829996) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555817045) (lf 9372081019704308629600) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577781943) (lf 747675607630135310) (lf 16577781943) (lf 16577781943))) (node (node (lf 1297089471455658000) (lf 119855693643860) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 7896134315035445444742) (lf 9298077847537477845046) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 53332690051161) (lf 1022401787874983958) (lf 53332690051161) (lf 53332690051161)) (node (lf 3293449) (lf 8560081966206000955414) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384581) (lf 3375437) (lf 999890383050096678) (lf 1384581)) (node (lf 6862972516324592599178) (lf 837769590141796380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122609439662223) (lf 8486466156383682871372) (lf 122609439662223) (lf 122609439662223)) (node (lf 909355) (lf 1022424880169648188) (lf 909355) (lf 909355))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 12685090965) (lf 125352379449372) (lf 12685090965) (lf 12685090965)) (node (lf 119311441649815) (lf 1035953265466703956) (lf 119311441649815) (lf 119311441649815)) (node (lf 958515) (lf 6789122472035066576908) (lf 958515) (lf 958515))) (node (node (lf 14698111123) (lf 95666438078510) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705591) (lf 8264979110216524578862) (lf 69823216705591) (lf 69823216705591)) (node (lf 68725718556749) (lf 1022405085738827788) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056411) (lf 6936669407425293664276) (lf 2056411) (lf 2056411))) (node (node (lf 55528357437477) (lf 117655797940229) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512069) (lf 9298140897932261146678) (lf 13490512069) (lf 13490512069)) (node (lf 6510288977) (lf 1022413882771505178) (lf 6510288977) (lf 6510288977)) (node (lf 3162391) (lf 8117288053041151606810) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 8560226083593100328986) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 1035953267547095140) (lf 100617059360931) (lf 100617059360931)) (node (lf 13893198019) (lf 8265069188806141919290) (lf 13893198019) (lf 13893198019)) (node (lf 827491) (lf 1022435873407041568) (lf 827491) (lf 827491))) (node (node (lf 11476885643) (lf 3490135) (lf 882808885621538876) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 963882476215304220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556937) (lf 1008919572671791182) (lf 123709085556937) (lf 123709085556937)) (node (lf 1024109) (lf 1022431477910601798) (lf 1024109) (lf 1024109))) (node (node (lf 10182981046451145187332) (lf 100064484048924) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1107986675685277862) (lf 9371765739143089799212) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123709622509769) (lf 1035945570093285462) (lf 123709622509769) (lf 123709622509769)) (node (lf 1859763) (lf 6936804511016068513804) (lf 1859763) (lf 1859763))) (node (node (lf 51131384602653) (lf 927843786745823290) (lf 51131384602653) (lf 51131384602653)) (node (lf 14161600707) (lf 8043744282121173909550) (lf 14161600707) (lf 14161600707)) (node (lf 52232909938767) (lf 1022405085873045518) (lf 52232909938767) (lf 52232909938767)) (node (lf 140204511772910) (lf 7674638249566820237332) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 106501) (lf 3424567) (lf 7674737335355692335136) (lf 106501)) (node (lf 7046766629) (lf 138547391594616) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849485) (lf 981886981401952314) (lf 121509793849485) (lf 121509793849485)) (node (lf 57731273252903) (lf 1022413883576811558) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9961593105863934074886) (lf 3514795) (lf 1044953867785797694) (lf 9961593105863934074886)) (node (lf 1071953480082866342) (lf 1144027563506122780) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14430134419) (lf 9298167932724164952142) (lf 14430134419) (lf 14430134419)) (node (lf 909415) (lf 5903597691702104670220) (lf 909415) (lf 909415))) (node (node (lf 2214797335) (lf 8926461980) (lf 2214797335) (lf 2214797335)) (node (lf 34638710399027) (lf 1026915279752036396) (lf 34638710399027) (lf 34638710399027)) (node (lf 104576584825607806998102042) (lf 1135026961187274842) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147479) (lf 6124985643284297842702) (lf 8121147479) (lf 8121147479))) (node (node (lf 14966513807) (lf 112159112495180) (lf 14966513807) (lf 14966513807)) (node (lf 1026932878649892996) (lf 9371981913024715604014) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 122610245099727) (lf 1022408384810631188) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260675) (lf 8191246162823429537812) (lf 3260675) (lf 3260675)))) (node (node (node (lf 139271) (lf 3309887) (lf 8560280132286187012132) (lf 139271)) (node (lf 3959791659) (lf 1144008871808172060) (lf 3959791659) (lf 3959791659)) (node (lf 44535523106831) (lf 8265069198701746569292) (lf 44535523106831) (lf 44535523106831)) (node (lf 66527500738633) (lf 1022438073504071728) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436088337) (lf 3457387) (lf 5436088337) (lf 5436088337)) (node (lf 3959840787) (lf 1008926169741606940) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 1144031961552699476) (lf 48934106488855) (lf 48934106488855)) (node (lf 7449944145) (lf 8117243009348296425484) (lf 7449944145) (lf 7449944145))) (node (node (lf 12416458905) (lf 94567060668460) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860077) (lf 1026915281094344748) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398294605) (lf 1135032458745413732) (lf 51133398294605) (lf 51133398294605)) (node (lf 8121131097) (lf 8191147080333092323342) (lf 8121131097) (lf 8121131097))) (node (node (lf 15100813465) (lf 126452763508820) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 9298086854736732602422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332690018385) (lf 1022413882503069718) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326221) (lf 990874387568115734) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646737) (lf 3359055) (lf 8191201142220318539824) (lf 1646737)) (node (lf 26941055082509) (lf 1008906378532012060) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 8265123241897275113548) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 109412288176133264657432618) (lf 1044959920737026108) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 846777896962130068) (lf 1135033558256893980) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 9076798002144061571270) (lf 126451891093588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007667) (lf 7969714092754625363980) (lf 1007667) (lf 1007667))) (node (node (lf 981886983751221386) (lf 1144009971790233646) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1432213954964668462) (lf 918829987132964910) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 123709890977997) (lf 1022418279878557708) (lf 123709890977997) (lf 123709890977997)) (node (lf 8389566557) (lf 8191048004439824875540) (lf 8389566557) (lf 8389566557))) (node (node (lf 11342749859) (lf 1135024762902249558) (lf 11342749859) (lf 11342749859)) (node (lf 14027399365) (lf 1008906380142968886) (lf 14027399365) (lf 14027399365)) (node (lf 123710025212121) (lf 1022424877887946778) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293463) (lf 6789149501329412243482) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 7674638256163890004000) (lf 1597573)) (node (lf 6715398561535624495238) (lf 125353386246244) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698504331) (lf 981886979388637242) (lf 14698504331) (lf 14698504331)) (node (lf 1859779) (lf 1022408385884373028) (lf 1859779) (lf 1859779))) (node (node (lf 24740957921293) (lf 3277145) (lf 7674728343549600366652) (lf 24740957921293)) (node (lf 34637904994343) (lf 1035940071326973980) (lf 34637904994343) (lf 34637904994343)) (node (lf 941365585509941392) (lf 8043744299713359953998) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7315693645) (lf 1044959921408114758) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256777027746147745798) (lf 113258757996572) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107986125593821334) (lf 837764096744439852) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123159866687640) (lf 9372081014206750490710) (lf 123159866687640) (lf 123159866687640)) (node (lf 8389599349) (lf 8191201122429109239820) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569869) (lf 1026922978548154426) (lf 51131384569869) (lf 51131384569869)) (node (lf 55531042054213) (lf 981880384332185646) (lf 55531042054213) (lf 55531042054213)) (node (lf 12913153249393756520526) (lf 1022418280012775438) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 8523849849) (lf 828743699457835028) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1155205) (lf 3178809) (lf 8191291205416773091360) (lf 1155205)) (node (lf 11342766245) (lf 139646903238776) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301325) (lf 1008908579166224442) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870068535266394310) (lf 1022424878693253158) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13892706443) (lf 3457381) (lf 8191345268403510935620) (lf 13892706443)) (node (lf 1450033) (lf 125351037141020) (lf 1450033) (lf 1450033)) (node (lf 64327672078421) (lf 1035941172046774350) (lf 64327672078421) (lf 64327672078421)) (node (lf 8523735143) (lf 8117206980551277395980) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410069) (lf 139646903238684) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 8412679162496524402732) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733373595) (lf 1026943868396666976) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523800631) (lf 8191029986742780477454) (lf 8523800631) (lf 8523800631))) (node (node (lf 122056529363086) (lf 1144026464598868044) (lf 122056529363086) (lf 122056529363086)) (node (lf 98531217785703672605851654) (lf 7896044233139708969014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14967070927) (lf 124804502372372) (lf 14967070927) (lf 14967070927)) (node (lf 3482023) (lf 8560262109091584475156) (lf 3482023) (lf 3482023)))) (node (node (node (lf 335897) (lf 3260741) (lf 8560081975002093977638) (lf 335897)) (node (lf 11611234467) (lf 963865983540641820) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929465414) (lf 981896874993287244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1049465172316979368) (lf 124806918291512) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14026940559) (lf 3375473) (lf 14026940559) (lf 14026940559)) (node (lf 1466515) (lf 1135026961187029020) (lf 1466515) (lf 1466515)) (node (lf 103367511405016791359471638) (lf 119854821228628) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7315726417) (lf 6936669403027247153164) (lf 7315726417) (lf 7315726417))) (node (node (lf 50031738724379) (lf 918829990421299246) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 1135001672419835948) (lf 12685107373) (lf 12685107373)) (node (lf 51133398229021) (lf 1144040757646000230) (lf 51133398229021) (lf 51133398229021)) (node (lf 66527500640313) (lf 8191327224318187470862) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2617548835) (lf 138547525812308) (lf 2617548835) (lf 2617548835)) (node (lf 5973286983) (lf 1144014369366638646) (lf 5973286983) (lf 5973286983)) (node (lf 53332689952801) (lf 1022431474689376278) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260687) (lf 8560226081394077073430) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7379454317793767374980) (lf 3490127) (lf 8117450194722365145136) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 918836583665713180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412365) (lf 9371927886321861476428) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941675) (lf 118753900298302) (lf 1941675) (lf 1941675))) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675118133396) (lf 6715398563727063498796) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9076798002144061472918) (lf 8265123247394833252438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 111830139851395718072385586) (lf 6493992581253686394892) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129505521691) (lf 927841587856785462) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416589985) (lf 9371864819434403758126) (lf 12416589985) (lf 12416589985)) (node (lf 123160135155916) (lf 1022425976460066828) (lf 123160135155916) (lf 123160135155916)) (node (lf 139104127525053) (lf 6936696429023057936404) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15369347237) (lf 119855693889626) (lf 15369347237) (lf 15369347237)) (node (lf 15638077641) (lf 1026920778652483638) (lf 15638077641) (lf 15638077641)) (node (lf 123710025179297) (lf 1022438072027676698) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244315) (lf 7674638252865355120666) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 8117396139432208695322) (lf 155653)) (node (lf 56628540203047) (lf 123154228772960) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167996995) (lf 1144014369366933558) (lf 5167996995) (lf 5167996995)) (node (lf 123709622460577) (lf 1022413883174158368) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 2885804043) (lf 3391829) (lf 990893079265787960) (lf 2885804043)) (node (lf 97318390243469) (lf 1008908577555300380) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 1026932873280389196) (lf 6510223437) (lf 6510223437)) (node (lf 1859787) (lf 127558583386174) (lf 1859787) (lf 1859787))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 31339772698647) (lf 9371729710346070769708) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769431) (lf 8486511197877514797142) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023651) (lf 8560036924712169029644) (lf 2023651) (lf 2023651))) (node (node (lf 51129237069837) (lf 1035927978779656246) (lf 51129237069837) (lf 51129237069837)) (node (lf 12349472928) (lf 927837188803641390) (lf 12349472928) (lf 12349472928)) (node (lf 1826911) (lf 990868890479984652) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 8191075026037589147668) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1204363) (lf 3522861) (lf 7674692299359418548256) (lf 1204363)) (node (lf 1384489) (lf 126452763656294) (lf 1384489) (lf 1384489)) (node (lf 51132458639373) (lf 8043744288718243676218) (lf 51132458639373) (lf 51132458639373)) (node (lf 107598678076773038304280612) (lf 1022424878559035428) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 774698310208405636) (lf 3473755) (lf 8560262131081817030716) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 963883575726948380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 9298122896727891165262) (lf 5839167571) (lf 5839167571)) (node (lf 16980484325) (lf 1022438076188426328) (lf 16980484325) (lf 16980484325))) (node (node (lf 118209782161559) (lf 117656804573212) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405189058262794264) (lf 9371864818334892130348) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 52233044189211) (lf 9371954915616207143002) (lf 52233044189211) (lf 52233044189211)) (node (lf 7852564565) (lf 1044912086343729164) (lf 7852564565) (lf 7852564565))) (node (node (lf 14966595739) (lf 1144016568860000314) (lf 14966595739) (lf 14966595739)) (node (lf 97926681115943860034904068) (lf 9371954891426951331886) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101321435) (lf 1022438071222370318) (lf 15101321435) (lf 15101321435)) (node (lf 1040481) (lf 8560136008302017871892) (lf 1040481) (lf 1040481)))) (node (node (node (lf 188423) (lf 3359035) (lf 8560036937906308562980) (lf 188423)) (node (lf 12416524453) (lf 1144052852273938439) (lf 12416524453) (lf 12416524453)) (node (lf 8117504253868195217548) (lf 9371972912422530613306) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047274597) (lf 1022439172344627238) (lf 7047274597) (lf 7047274597))) (node (node (lf 2214731791) (lf 3424615) (lf 8117540284307098763344) (lf 2214731791)) (node (lf 11879702673) (lf 981902372551442460) (lf 11879702673) (lf 11879702673)) (node (lf 102762089264516544363790356) (lf 9372081009808703979598) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7449731119) (lf 6936642381429482881036) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268893333) (lf 927836090298646572) (lf 10268893333) (lf 10268893333)) (node (lf 1126003273486450858) (lf 981879284820557868) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9224362949183415074970) (lf 9371981940512506298464) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114783959) (lf 7674566188674247294990) (lf 17114783959) (lf 17114783959))) (node (node (lf 1297054836503805968) (lf 113258624122958) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 127007486173379) (lf 8265060179407863906358) (lf 127007486173379) (lf 127007486173379)) (node (lf 17114587343) (lf 1022438071625023508) (lf 17114587343) (lf 17114587343)) (node (lf 3211529) (lf 6936723451720333836310) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646727) (lf 3260743) (lf 891803990382592038) (lf 1646727)) (node (lf 11745452171) (lf 95665565057052) (lf 11745452171) (lf 11745452171)) (node (lf 114912858267791) (lf 1135019264605585484) (lf 114912858267791) (lf 114912858267791)) (node (lf 892971) (lf 1022438074040942648) (lf 892971) (lf 892971))) (node (node (lf 14027071633) (lf 3473779) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 1135030259721961500) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 123153356161108) (lf 135804653084887) (lf 135804653084887)) (node (lf 13577299093589848621104) (lf 8191048000041778364428) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 10404369013426366930954) (lf 1008901983103090734) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16980091053) (lf 819750797746552878) (lf 16980091053) (lf 16980091053)) (node (lf 68725987057741) (lf 1022398488668962828) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007675) (lf 5903651739295679725588) (lf 1007675) (lf 1007675))) (node (node (lf 12013854883) (lf 1008923973335646294) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 9371909859828724056118) (lf 5973352521) (lf 5973352521)) (node (lf 6510321745) (lf 1022405086678351898) (lf 6510321745) (lf 6510321745)) (node (lf 3277077) (lf 720660606935629850) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3178789) (lf 972862187813453850) (lf 286731)) (node (lf 88859811120685952419553286) (lf 1144037459580928096) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893214411) (lf 918836586618650682) (lf 13893214411) (lf 13893214411)) (node (lf 1013431976446263456) (lf 1022424878290599968) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 13624254603) (lf 3408215) (lf 8560262128882793775160) (lf 13624254603)) (node (lf 103915460010125) (lf 1144016568389681180) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858316945) (lf 1135019264605880396) (lf 114912858316945) (lf 114912858316945)) (node (lf 9224444023323630321834) (lf 1022438074846249028) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10182728842672787832836) (lf 3539327) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730988573316399126) (lf 8412535047308448284716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103971162662587912732344344) (lf 8486529212276024311894) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056403) (lf 8117360102938608271372) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521685) (lf 1135007170581987382) (lf 51129505521685) (lf 51129505521685)) (node (lf 13624713411) (lf 1008901980485746734) (lf 13624713411) (lf 13624713411)) (node (lf 53332690001999) (lf 1044959917515800588) (lf 53332690001999) (lf 53332690001999)) (node (lf 115457101795695841518534718) (lf 747678906165018644) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3506479) (lf 999887084515213344) (lf 1597587)) (node (lf 7046766631) (lf 1144040757645852677) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939107644646129676) (lf 9371909862027747311674) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9003074085041039229092) (lf 1022438072698765348) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1171471) (lf 3277151) (lf 990906273405468734) (lf 1171471)) (node (lf 131403519221903) (lf 1035941170838618140) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 9298140911126400680014) (lf 6107619411) (lf 6107619411)) (node (lf 16980484269) (lf 1044959922884509788) (lf 16980484269) (lf 16980484269))) (node (node (lf 7896026202252887867526) (lf 126450682527749) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515689) (lf 963864884029325356) (lf 1515689) (lf 1515689)) (node (lf 104576584825608357357961242) (lf 9371972930014716657754) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023543) (lf 8560262104693537964044) (lf 2023543) (lf 2023543))) (node (node (lf 10403111055) (lf 963882479369502796) (lf 10403111055) (lf 10403111055)) (node (lf 8412634141899923931268) (lf 9371972905825460846638) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202833862863) (lf 1022401787740766228) (lf 140202833862863) (lf 140202833862863)) (node (lf 991329) (lf 999880487445446676) (lf 991329) (lf 991329)))) (node (node (node (lf 1237127) (lf 3506491) (lf 7674692301558441803812) (lf 1237127)) (node (lf 15637881001) (lf 94563637493788) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898083468) (lf 1135009369001230394) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7047274537) (lf 1022425978875985968) (lf 7047274537) (lf 7047274537))) (node (node (lf 3288473613) (lf 3359083) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 117655797940252) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1035945568885194836) (lf 1761367) (lf 1761367)) (node (lf 17114718415) (lf 8191020978444014092300) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780629) (lf 1026915281966759980) (lf 10805780629) (lf 10805780629)) (node (lf 1126002723126591642) (lf 9298167914032467279916) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332555817037) (lf 1035953266674679908) (lf 53332555817037) (lf 53332555817037)) (node (lf 16577650871) (lf 8191102044336818536462) (lf 16577650871) (lf 16577650871))) (node (node (lf 1297089471455625232) (lf 123154228576340) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8486430125394151096454) (lf 9371864823832450269238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 53332690051153) (lf 1022405086409916438) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326217) (lf 6936804516513626652694) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646725) (lf 3440973) (lf 8560172046994641551398) (lf 1646725)) (node (lf 1417261) (lf 927841584031383580) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 963882478497087564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811083) (lf 1022425979681292348) (lf 811083) (lf 811083))) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (node (lf 12416491669) (lf 1135032458745249820) (lf 12416491669) (lf 12416491669)) (node (lf 135804250415255) (lf 125352379449428) (lf 135804250415255) (lf 135804250415255)) (node (lf 974947) (lf 6936696424625011425292) (lf 974947) (lf 974947))) (node (node (lf 12550627467) (lf 95666572296238) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 837765196256067630) (lf 69823216705583) (lf 69823216705583)) (node (lf 51132995575837) (lf 1022407284762116108) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056379) (lf 693635710636474388) (lf 2056379) (lf 2056379))) (node (node (lf 10773096719422698307588) (lf 117656670634070) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027399367) (lf 9371927874227233570870) (lf 14027399367) (lf 14027399367)) (node (lf 53332287299617) (lf 1022418280818081818) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211543) (lf 8191075029336124031002) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 8560262112390119358490) (lf 1138821)) (node (lf 127005338427555) (lf 1035953267681312868) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698537163) (lf 927843785873408058) (lf 14698537163) (lf 14698537163)) (node (lf 843875) (lf 1022438072430329888) (lf 843875) (lf 843875))) (node (node (lf 13624369291) (lf 3178841) (lf 936852081955291196) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 981896874993221660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556881) (lf 113257751412814) (lf 123709085556881) (lf 123709085556881)) (node (lf 893005) (lf 1022435875957178438) (lf 893005) (lf 893005))) (node (node (lf 83572884127876) (lf 102263507337244) (lf 83572884127876) (lf 83572884127876)) (node (lf 1107986675685277846) (lf 8264979109117012951084) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123709622509721) (lf 9298194958719975735382) (lf 123709622509721) (lf 123709622509721)) (node (lf 1728691) (lf 8117396131735627300876) (lf 1728691) (lf 1728691))) (node (node (lf 33537050976269) (lf 927843786880041018) (lf 33537050976269) (lf 33537050976269)) (node (lf 8338874188302428700867) (lf 963865985822670894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451415) (lf 1022407284896333838) (lf 69825364451415) (lf 69825364451415)) (node (lf 140204511772894) (lf 8117360107336654782484) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 172037) (lf 3473719) (lf 8191246169420499304480) (lf 172037)) (node (lf 3825606697) (lf 138546787581959) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301381) (lf 9298140900131284402234) (lf 121510062301381) (lf 121510062301381)) (node (lf 108203214782563847118798918) (lf 1022418281623388198) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11745239183) (lf 3375461) (lf 999920069864292414) (lf 11745239183)) (node (lf 1071953480082866318) (lf 117653516222492) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14698569923) (lf 9371954909019137376334) (lf 14698569923) (lf 14698569923)) (node (lf 1040495) (lf 6124958620587021942796) (lf 1040495) (lf 1040495))) (node (node (lf 3825410071) (lf 9060679708) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399003) (lf 94566053740588) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350227) (lf 1144034160576233562) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121147447) (lf 666610814337318926) (lf 8121147447) (lf 8121147447))) (node (node (lf 87971266216078) (lf 112159246712908) (lf 87971266216078) (lf 87971266216078)) (node (lf 1630279) (lf 1135002771931463726) (lf 1630279) (lf 1630279)) (node (lf 140202699612375) (lf 1022413882368851988) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326211) (lf 8117504222524730900500) (lf 3326211) (lf 3326211)))) (node (node (node (lf 204817) (lf 3350935) (lf 6936768496512700645414) (lf 204817)) (node (lf 3959808043) (lf 918829986595848220) (lf 3959808043) (lf 3959808043)) (node (lf 52232238784527) (lf 927853681478058060) (lf 52232238784527) (lf 52232238784527)) (node (lf 128108541542600) (lf 1022439173015715888) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5436219409) (lf 3506539) (lf 5436219409) (lf 5436219409)) (node (lf 1499315) (lf 1026940568519524380) (lf 1499315) (lf 1499315)) (node (lf 52232641372183) (lf 1008926169741606996) (lf 52232641372183) (lf 52232641372183)) (node (lf 909393) (lf 5903651734897633214476) (lf 909393) (lf 909393))) (node (node (lf 14563942553) (lf 1135001673023848492) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860061) (lf 9298185928430976794668) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605909) (lf 1144039658134372452) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121032793) (lf 8560081961807954444302) (lf 8121032793) (lf 8121032793))) (node (node (lf 1319057) (lf 8053751813) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 9371873831031705026614) (lf 1646665) (lf 1646665)) (node (lf 6510338137) (lf 1022418280549646358) (lf 6510338137) (lf 6510338137)) (node (lf 3162383) (lf 7969885235038023893014) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384601) (lf 3408207) (lf 8560136023695180660784) (lf 1384601)) (node (lf 33538393350157) (lf 1035927976698888220) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125265038) (lf 8412697194487219961932) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958125) (lf 124807723647038) (lf 1958125) (lf 1958125))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675520901284) (lf 138546787581980) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 8191327264458147414166) (lf 138546787582036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811091) (lf 8117288045344570212364) (lf 811091) (lf 811091))) (node (node (lf 18143888236565) (lf 1144009971924451374) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685090993) (lf 8043699246124900122670) (lf 12685090993) (lf 12685090993)) (node (lf 139103322218715) (lf 1022420478901846028) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389369917) (lf 8559982885914686996500) (lf 8389369917) (lf 8389369917))) (node (node (lf 11611185315) (lf 1026940570734198874) (lf 11611185315) (lf 11611185315)) (node (lf 14564270277) (lf 9298167919530025418806) (lf 14564270277) (lf 14564270277)) (node (lf 123710025212113) (lf 1022425977399590938) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 747682204699901978) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 8117360113933724549152) (lf 1138823)) (node (lf 8486285992611741450374) (lf 1135032459349426276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 1008908577555513402) (lf 1679437) (lf 1679437)) (node (lf 1859747) (lf 1022413883442593828) (lf 1859747) (lf 1859747))) (node (node (lf 42333143965709) (lf 3342681) (lf 8560172059089269456956) (lf 42333143965709)) (node (lf 26941189316623) (lf 112158239719452) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008921229322190992) (lf 8265105228598277226574) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7315693613) (lf 1022435876628267088) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517546404981246148614) (lf 8926167068) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 9371783753541599313964) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 8412724223781565628506) (lf 119311374549144) (lf 119311374549144)) (node (lf 8121131109) (lf 8560136003903971360780) (lf 8121131109) (lf 8121131109))) (node (node (lf 85837127663781805736280076) (lf 1035930177802911802) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042086981) (lf 9298140893534214635566) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913288357932669026382) (lf 1022424877082640398) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 1040509) (lf 8117396136133673811988) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1220741) (lf 3227961) (lf 8560226086891635212320) (lf 1220741)) (node (lf 11879653543) (lf 139646433427463) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 9298167921729048674362) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870068535266394278) (lf 1022425978204897318) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13892968591) (lf 3506533) (lf 8560289157077627813956) (lf 13892968591)) (node (lf 3288719405) (lf 126450682986524) (lf 3288719405) (lf 3288719405)) (node (lf 51133264076821) (lf 9298194954321929224270) (lf 51133264076821) (lf 51133264076821)) (node (lf 7449927759) (lf 5682263784414951669772) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893717) (lf 139647037456412) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665754) (lf 963864886311043116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066907) (lf 9298185957018279116896) (lf 122610245066907) (lf 122610245066907)) (node (lf 7986798679) (lf 6125012664882062114830) (lf 7986798679) (lf 7986798679))) (node (node (lf 122056529330318) (lf 113258623828046) (lf 122056529330318) (lf 122056529330318)) (node (lf 98531217821732469624815622) (lf 8264979114614571089974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114587355) (lf 1022424877485293588) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 8560280123490093989908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014184452) (lf 3293509) (lf 6936804525309719674918) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 981880382318559260) (lf 12550774955) (lf 12550774955)) (node (lf 100949364581849158054887438) (lf 1008918473160163404) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 128108541313192) (lf 1022424879901212728) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10805715085) (lf 3482023) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 1144034160575987740) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038389123694614) (lf 1135026961187029076) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 860241) (lf 693631312589963276) (lf 860241) (lf 860241))) (node (node (lf 50031738707979) (lf 927837189810274350) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 1144008871808794668) (lf 16980091067) (lf 16980091067)) (node (lf 68725718605853) (lf 9372081023002843512934) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643491687329514818043960) (lf 6124994653782087483412) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2885984291) (lf 139646903238740) (lf 2885984291) (lf 2885984291)) (node (lf 7047028807) (lf 8043744286519220420662) (lf 7047028807) (lf 7047028807)) (node (lf 6510338081) (lf 1022435872735952918) (lf 6510338081) (lf 6510338081)) (node (lf 3326223) (lf 8560262110191096102934) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138699) (lf 3178833) (lf 8560172052492199690288) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 927843783054671900) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436465229) (lf 8486511192379956658252) (lf 5436465229) (lf 5436465229)) (node (lf 1958115) (lf 124809065988158) (lf 1958115) (lf 1958115))) (node (node (lf 10403111059) (lf 3473789) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675520786580) (lf 6862972516317008347180) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 9076798001593970114710) (lf 981902374564741206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 7231862344203410636812) (lf 2023669) (lf 2023669))) (node (node (lf 15944730714125) (lf 100064484294710) (lf 15944730714125) (lf 15944730714125)) (node (lf 103366442483872) (lf 7896134300734210031662) (lf 103366442483872) (lf 103366442483872)) (node (lf 138553499295962) (lf 936825694951440396) (lf 138553499295962) (lf 138553499295962)) (node (lf 1139548161054703836) (lf 720657308400746516) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8412490009117514285188) (lf 1144034161180262490) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 9371972910223507357750) (lf 15638143177) (lf 15638143177)) (node (lf 123710025113761) (lf 1022439171539320858) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277083) (lf 8117360110635189665818) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 90119) (lf 3211553) (lf 7674692296060883664922) (lf 90119)) (node (lf 88858040197222780681601030) (lf 123154362990688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107537483) (lf 9372080996614564446262) (lf 6107537483) (lf 6107537483)) (node (lf 1013431976714764496) (lf 1022418281220735008) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9597722763) (lf 3424597) (lf 8117504242315940200504) (lf 9597722763)) (node (lf 130304007577765) (lf 1026922976333217820) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553310987325458780586000) (lf 9298185946023162839116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859755) (lf 1022425980218163268) (lf 1859755) (lf 1859755))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680279) (lf 6863008545114027376684) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769429) (lf 1008923972329013334) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023635) (lf 792710504392294412) (lf 2023635) (lf 2023635))) (node (node (lf 51131384569883) (lf 1035927978913873974) (lf 51131384569883) (lf 51131384569883)) (node (lf 103366442483872) (lf 9298086850338686091310) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332690034775) (lf 1022438071088152588) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089087) (lf 8560009907512451268628) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3408175) (lf 8560136014899087638560) (lf 1335435)) (node (lf 2751782949) (lf 1135033558256893957) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947140) (lf 8265105217603160948794) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 107598678076771388835266596) (lf 1022425978070679588) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 918813498284261508) (lf 3490139) (lf 936856480001851454) (lf 918813498284261508)) (node (lf 91277957943849737030778894) (lf 981897974504865820) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107603027) (lf 9371909873022863589454) (lf 6107603027) (lf 6107603027)) (node (lf 15906676941) (lf 1022439175700070488) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282159251) (lf 123154362794012) (lf 12282159251) (lf 12282159251)) (node (lf 1515703) (lf 8412643133699505373228) (lf 1515703) (lf 1515703)) (node (lf 51133398212635) (lf 8486529214475047567450) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980549861) (lf 8560172032700990390284) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805764239) (lf 1144016568994218042) (lf 10805764239) (lf 10805764239)) (node (lf 125907840311491) (lf 8486529190285791756334) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025162959) (lf 1022439170734014478) (lf 123710025162959) (lf 123710025162959)) (node (lf 1024121) (lf 936830091722735636) (lf 1024121) (lf 1024121)))) (node (node (node (lf 319495) (lf 3391803) (lf 8117360116132747804708) (lf 319495)) (node (lf 15637749925) (lf 1144052852877934716) (lf 15637749925) (lf 15637749925)) (node (lf 8707800064226900869260) (lf 1035930176930496570) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66527500755045) (lf 1044959919260631078) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473615) (lf 3457383) (lf 8191327260602071187536) (lf 3288473615)) (node (lf 11879686313) (lf 1008923970718318620) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632852) (lf 981902372551442516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718439) (lf 666609714825691148) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780631) (lf 94566926155820) (lf 10805780631) (lf 10805780631)) (node (lf 1126003273486450842) (lf 9371927868729675431980) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956382669815962) (lf 1135030259722158176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114783927) (lf 8117288046444081840142) (lf 17114783927) (lf 17114783927))) (node (node (lf 10625756950164750401552) (lf 1144027564110495822) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 127008023044291) (lf 8486421108292781178934) (lf 127008023044291) (lf 127008023044291)) (node (lf 9371954918371161194702) (lf 1022439171136667668) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3227913) (lf 8117315072439892623382) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187973) (lf 3293511) (lf 936839987327385638) (lf 1187973)) (node (lf 12550758563) (lf 1135002771930857500) (lf 12550758563) (lf 12550758563)) (node (lf 131406606508239) (lf 1144026463994544204) (lf 131406606508239) (lf 131406606508239)) (node (lf 909411) (lf 1022439173552586808) (lf 909411) (lf 909411))) (node (node (lf 14027202705) (lf 3506547) (lf 14027202705) (lf 14027202705)) (node (lf 12685041829) (lf 1144037459110920220) (lf 12685041829) (lf 12685041829)) (node (lf 122610110881943) (lf 1135030259721961556) (lf 122610110881943) (lf 122610110881943)) (node (lf 958563) (lf 8559982881516640485388) (lf 958563) (lf 958563))) (node (node (lf 10404369013426299748362) (lf 1026916381478387758) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 16980091053) (lf 9297978763947629002798) (lf 16980091053) (lf 16980091053)) (node (lf 53332555702301) (lf 1022399588180606988) (lf 53332555702301) (lf 53332555702301)) (node (lf 2072827) (lf 6493947549655459119124) (lf 2072827) (lf 2072827))) (node (node (lf 8338730055520019054755) (lf 1026938371845161046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 8265123229802647207990) (lf 7047094345) (lf 7047094345)) (node (lf 53332555735073) (lf 1022407285701640218) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293461) (lf 7674566195271317061658) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548875) (lf 3195173) (lf 8191246166121964421146) (lf 548875)) (node (lf 100617059377319) (lf 1144037459715145824) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980291) (lf 9371864826031473524794) (lf 13758980291) (lf 13758980291)) (node (lf 1013430876934635680) (lf 1022425977802244128) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 10403045515) (lf 3424599) (lf 8560280143281303289912) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 927853678659469340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573321) (lf 1144026463994839116) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941613) (lf 1022439174357893188) (lf 1941613) (lf 1941613))) (node (node (lf 83418980732527781374738436) (lf 95666437472284) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 819749698234925100) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048137830297584074776) (lf 1026938370838528086) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056371) (lf 8191147079233580695564) (lf 2056371) (lf 2056371))) (node (node (lf 33537319477261) (lf 1144014369836744758) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161584323) (lf 95665565368366) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701911) (lf 1022398488803180558) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204310388959) (lf 8117315071340380995604) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1597603) (lf 3522863) (lf 1044923081460006944) (lf 1597603)) (node (lf 3288670245) (lf 1144040758250029158) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114897932) (lf 8265123232001670463546) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9003056068993060733092) (lf 1022439172210409508) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9961448974183116652550) (lf 3318163) (lf 1044949469739221054) (lf 9961448974183116652550)) (node (lf 96218744414351) (lf 113257751363612) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698602707) (lf 9371927887421373104206) (lf 14698602707) (lf 14698602707)) (node (lf 15906480301) (lf 1044959923018727518) (lf 15906480301) (lf 15906480301))) (node (node (lf 1253401) (lf 126452897726492) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 981879282807242796) (lf 1515673) (lf 1515673)) (node (lf 104576584825608357357895706) (lf 1035947769116541018) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523817079) (lf 8560280119092047478796) (lf 8523817079) (lf 8523817079))) (node (node (lf 14966546583) (lf 1026932874152804428) (lf 14966546583) (lf 14966546583)) (node (lf 1026930679425286276) (lf 1035923579860729902) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101321423) (lf 1022405086275698708) (lf 15101321423) (lf 15101321423)) (node (lf 3162371) (lf 1044916484390240276) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1368199) (lf 3522875) (lf 8191201135623248773156) (lf 1368199)) (node (lf 1400875) (lf 1008900880973791260) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1144016568390189114) (lf 1695823) (lf 1695823)) (node (lf 8121032805) (lf 1022431476434206768) (lf 8121032805) (lf 8121032805))) (node (node (lf 5435957261) (lf 3391851) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 1135024762163740700) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 117655797940308) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114718383) (lf 8559955859918876213260) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416393365) (lf 1035922479140667397) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 9371954890327439704108) (lf 1548349) (lf 1548349)) (node (lf 68725987057755) (lf 9298194966416557129828) (lf 68725987057755) (lf 68725987057755)) (node (lf 1144050110474928310) (lf 6936768483318561112078) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10625756950164750401552) (lf 123154362794068) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466154191170060422) (lf 8265069186607118663734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510338141) (lf 1022407285433204758) (lf 6510338141) (lf 6510338141)) (node (lf 3195149) (lf 8117396137233185439766) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253521) (lf 3457357) (lf 7969885243834116915238) (lf 1253521)) (node (lf 24741897609229) (lf 963870381587218460) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 9298122895628379537484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 811051) (lf 1022431477239513148) (lf 811051) (lf 811051))) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 16443187349) (lf 1144039658134208540) (lf 16443187349) (lf 16443187349)) (node (lf 122609976533143) (lf 1135032458745249876) (lf 122609976533143) (lf 122609976533143)) (node (lf 974931) (lf 720652910354235404) (lf 974931) (lf 974931))) (node (node (lf 14698111115) (lf 1135002771930857477) (lf 14698111115) (lf 14698111115)) (node (lf 69823216672815) (lf 9297996778346138517550) (lf 69823216672815) (lf 69823216672815)) (node (lf 68725718556701) (lf 1022408384273760268) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 7674539170375017906196) (lf 2072701) (lf 2072701))) (node (node (lf 88255274378863047984037892) (lf 117656804851798) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270279) (lf 8412724203990356328502) (lf 14564270279) (lf 14564270279)) (node (lf 6510288929) (lf 1022420479841370138) (lf 6510288929) (lf 6510288929)) (node (lf 3227927) (lf 8560009910810986151962) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 8560280126788628873242) (lf 1204357)) (node (lf 127005875298467) (lf 125352379449349) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893197963) (lf 9298086856935755857978) (lf 13893197963) (lf 13893197963)) (node (lf 1876195) (lf 1022439171941974048) (lf 1876195) (lf 1876195))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 990895278289043516) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 1008918473160097820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322191048) (lf 1135020364117213262) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 892973) (lf 1022438074980466758) (lf 892973) (lf 892973))) (node (node (lf 1237015) (lf 112159112134684) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 8412553061706957799468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687688) (lf 1135024762164019286) (lf 123159866687688) (lf 123159866687688)) (node (lf 9224480056518695862450) (lf 846753699920838668) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237020685) (lf 102263507550266) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 9298122879135705120814) (lf 1613893) (lf 1613893)) (node (lf 69825364451407) (lf 1022408384407977998) (lf 69825364451407) (lf 69825364451407)) (node (lf 140204511707358) (lf 8560081965106489327636) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 303109) (lf 3506487) (lf 7969930276531855818784) (lf 303109)) (node (lf 7046832169) (lf 138547525812344) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 9371927876426256826426) (lf 114912724033677) (lf 114912724033677)) (node (lf 108203214782563847118798886) (lf 1022420480646676518) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13892722831) (lf 3391845) (lf 1044957166320730174) (lf 13892722831)) (node (lf 1071953480082833550) (lf 119852807913500) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698569875) (lf 1026933972792016974) (lf 14698569875) (lf 14698569875)) (node (lf 909391) (lf 639588117061419020) (lf 909391) (lf 909391))) (node (node (lf 5972893719) (lf 138547391594524) (lf 5972893719) (lf 5972893719)) (node (lf 34638576115755) (lf 1144008871808499756) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610379350171) (lf 9372081016405773746266) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800679) (lf 8117234003248553295886) (lf 8523800679) (lf 8523800679))) (node (node (lf 999887088542466190) (lf 1135019265209892940) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 56630687948871) (lf 1144009971320422446) (lf 56630687948871) (lf 56630687948871)) (node (lf 14967070935) (lf 1022420479438716948) (lf 14967070935) (lf 14967070935)) (node (lf 3416479) (lf 8560226080294565445652) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335889) (lf 3547567) (lf 7674638259462424887334) (lf 335889)) (node (lf 3959775243) (lf 927837185984806940) (lf 3959775243) (lf 3959775243)) (node (lf 43435743043599) (lf 9371873843126332932172) (lf 43435743043599) (lf 43435743043599)) (node (lf 128108541542568) (lf 1044959919931719728) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9731956877) (lf 3539307) (lf 9731956877) (lf 9731956877)) (node (lf 1532083) (lf 1035947767908483100) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215151174) (lf 1026940568519524436) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 909361) (lf 6493947545257412608012) (lf 909361) (lf 909361))) (node (node (lf 14564139161) (lf 1144008872412823596) (lf 14564139161) (lf 14564139161)) (node (lf 68723570745373) (lf 9371972904725949218860) (lf 68723570745373) (lf 68723570745373)) (node (lf 51133398294557) (lf 9372081021903331885156) (lf 51133398294557) (lf 51133398294557)) (node (lf 8121032761) (lf 999877188910563342) (lf 8121032761) (lf 8121032761))) (node (node (lf 15100813457) (lf 8926462036) (lf 15100813457) (lf 15100813457)) (node (lf 4899528773) (lf 981884780365381686) (lf 4899528773) (lf 4899528773)) (node (lf 53332690018337) (lf 1022424877619511318) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211535) (lf 8191246163922941165590) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646745) (lf 3440975) (lf 999895880608235568) (lf 1646745)) (node (lf 33538124849165) (lf 100063611633692) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 981896877006602316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941731) (lf 124807857881150) (lf 1941731) (lf 1941731))) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675520901268) (lf 139646433427484) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9076798002144061571222) (lf 139646433427540) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811059) (lf 8191075021639542636556) (lf 811059) (lf 811059))) (node (node (lf 18143888236557) (lf 837769595174993974) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685090977) (lf 918829989548884014) (lf 12685090977) (lf 12685090977)) (node (lf 139103053766861) (lf 124803965501452) (lf 139103053766861) (lf 139103053766861)) (node (lf 114852565098911132447113276) (lf 6493974571253223391252) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15369281699) (lf 1035947767908483077) (lf 15369281699) (lf 15369281699)) (node (lf 15638012101) (lf 9371954895824997842998) (lf 15638012101) (lf 15638012101)) (node (lf 123710025212065) (lf 1022431474957811738) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162395) (lf 8117315074638915878938) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204359) (lf 3440941) (lf 8560081971703559094304) (lf 1204359)) (node (lf 8486322021408760414342) (lf 1144039658604183652) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140421) (lf 1035930175722389562) (lf 51132727140421) (lf 51132727140421)) (node (lf 1876069) (lf 1022418281489170468) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3359067) (lf 8191246184813662093372) (lf 42334217805837)) (node (lf 34637904994319) (lf 1135019264605519900) (lf 34637904994319) (lf 34637904994319)) (node (lf 1008921229322158224) (lf 8412679181188222074958) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8389501005) (lf 1022438075651555408) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256777044238889312262) (lf 9060384796) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1405154423445192728) (lf 918828887621337132) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1008925627905540248) (lf 8486511200076538052698) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121131093) (lf 936825693676224524) (lf 8121131093) (lf 8121131093))) (node (node (lf 85837127663780156267462668) (lf 102263507845178) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926090784102505085681668) (lf 9371927869829187059758) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025195735) (lf 1022425976594284558) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523849825) (lf 846758097967349780) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1351813) (lf 3277113) (lf 8117540257918819696672) (lf 1351813)) (node (lf 12416524455) (lf 139647037456504) (lf 12416524455) (lf 12416524455)) (node (lf 121509793800333) (lf 9371954898024021098554) (lf 121509793800333) (lf 121509793800333)) (node (lf 8781695141208057757862) (lf 1022431475763118118) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7600842263877932630150) (lf 3539301) (lf 8191291226307494019142) (lf 7600842263877932630150)) (node (lf 3288702993) (lf 8053751836) (lf 3288702993) (lf 3288702993)) (node (lf 48933972254741) (lf 9371981930616901648462) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449927727) (lf 5903624713299868942348) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825475609) (lf 783720902088310828) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550600218) (lf 9298122878036193493036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 9371972933313251541088) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986798647) (lf 6493947546356924235790) (lf 7986798647) (lf 7986798647))) (node (node (lf 122056126677134) (lf 963883579015348302) (lf 122056126677134) (lf 122056126677134)) (node (lf 118211393167559) (lf 837769594302578742) (lf 118211393167559) (lf 118211393167559)) (node (lf 140202699579599) (lf 1022425976996937748) (lf 140202699579599) (lf 140202699579599)) (node (lf 3547567) (lf 6125012669280108625942) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187975) (lf 3342661) (lf 8117396146029278461990) (lf 1187975)) (node (lf 11611234443) (lf 1008901980485435420) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465358) (lf 1026932871938080844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 128108407095464) (lf 1022425979412856888) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 11879456909) (lf 3359091) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 1026943867054456860) (lf 12282388643) (lf 12282388643)) (node (lf 122610110882003) (lf 1144034160575987796) (lf 122610110882003) (lf 122610110882003)) (node (lf 860209) (lf 7674539165976971395084) (lf 860209) (lf 860209))) (node (node (lf 10404224881745549475850) (lf 95666437783598) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 16980091067) (lf 9372080991117006307372) (lf 16980091067) (lf 16980091067)) (node (lf 53332555767885) (lf 1144052852273938552) (lf 53332555767885) (lf 53332555767885)) (node (lf 1024123) (lf 6789077440436839301140) (lf 1024123) (lf 1024123))) (node (node (lf 11208532131) (lf 981902375437156438) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 8265105215404137693238) (lf 5436416069) (lf 5436416069)) (node (lf 53332555800657) (lf 1022438071759241238) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178773) (lf 6493974574551758274586) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006739467) (lf 3244369) (lf 8560280138883256778800) (lf 1006739467)) (node (lf 97318390292645) (lf 102260219002908) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465225) (lf 1008918474770874444) (lf 5436465225) (lf 5436465225)) (node (lf 2056431) (lf 120952923586622) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 8412499018511429255212) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 9298140915524447191126) (lf 1777753) (lf 1777753)) (node (lf 2007267) (lf 8191093036038052151308) (lf 2007267) (lf 2007267))) (node (node (lf 33537051025429) (lf 963870384741597238) (lf 33537051025429) (lf 33537051025429)) (node (lf 12617973936) (lf 8043708253324154880046) (lf 12617973936) (lf 12617973936)) (node (lf 1135030266232520908) (lf 1022431474018287628) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1139548161054703804) (lf 7674566191972782178324) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1368103) (lf 1026943869403299936) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 1035927977907241014) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 123709890961617) (lf 1044959918455324698) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375389) (lf 8560081968405024210970) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155655) (lf 3244321) (lf 8191201130125690634266) (lf 155655)) (node (lf 88859811084653856798556166) (lf 1135030260326170720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5167996939) (lf 7896125300132025040954) (lf 5167996939) (lf 5167996939)) (node (lf 1013431976714764448) (lf 1022420480244023328) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 10403029131) (lf 3473749) (lf 8560226100085774745656) (lf 10403029131)) (node (lf 103915728511117) (lf 1035930175722176540) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858317001) (lf 1035940072535146572) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056363) (lf 1022431477776384068) (lf 2056363) (lf 2056363))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 7896026213243641315372) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 9298167937122211463254) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023603) (lf 7231916387398939181068) (lf 2023603) (lf 2023603))) (node (node (lf 18143888187405) (lf 100063611633669) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 9371873826633658515502) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034767) (lf 999876089734742028) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523604031) (lf 6789149498030877360148) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1597579) (lf 3440943) (lf 936836688792502304) (lf 1597579)) (node (lf 3288670247) (lf 1135033558861054054) (lf 3288670247) (lf 3288670247)) (node (lf 100344237589254090412032012) (lf 963872582892437562) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307766132933) (lf 1022431475628900388) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 918828891447050372) (lf 3539291) (lf 990899676335603774) (lf 918828891447050372)) (node (lf 97318524510351) (lf 1008919572671741980) (lf 97318524510351) (lf 97318524510351)) (node (lf 5704933443) (lf 8265123242996786741326) (lf 5704933443) (lf 5704933443)) (node (lf 15906676909) (lf 1044959922616074328) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429642899) (lf 125353251864604) (lf 14429642899) (lf 14429642899)) (node (lf 12416639145) (lf 927836089292013612) (lf 12416639145) (lf 12416639145)) (node (lf 52232909840411) (lf 1026940569861783642) (lf 52232909840411) (lf 52232909840411)) (node (lf 2072821) (lf 8191246158425383026700) (lf 2072821) (lf 2072821))) (node (node (lf 14966595735) (lf 927853682484691020) (lf 14966595735) (lf 14966595735)) (node (lf 125907840344261) (lf 1026916380605972526) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202833862871) (lf 1044959917650018318) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389599329) (lf 972858889278570516) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 581639) (lf 3440955) (lf 8191147092427720228900) (lf 581639)) (node (lf 12416589993) (lf 819749693805658140) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898132620) (lf 9298194943326812946490) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 57731273498665) (lf 1022418282294476848) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5435957263) (lf 3506535) (lf 8560289168072744091736) (lf 5435957263)) (node (lf 11879686289) (lf 1026938369496236060) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726246480931749908) (lf 1008923970718318676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040911055) (lf 7674512144379207122956) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393367) (lf 963864887183458348) (lf 12416393367) (lf 12416393367)) (node (lf 1126003273486385306) (lf 8412724198492798189612) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1810525) (lf 1144037459111116896) (lf 1810525) (lf 1810525)) (node (lf 16577781975) (lf 6936723447322287325198) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297089471455658008) (lf 117656670355540) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 127008023109831) (lf 918834387595395126) (lf 127008023109831) (lf 127008023109831)) (node (lf 1843297) (lf 1044959918052671508) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 7674638250666331865110) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253509) (lf 3342663) (lf 990883183661137958) (lf 1253509)) (node (lf 12550758539) (lf 1144009971319816220) (lf 12550758539) (lf 12550758539)) (node (lf 122609573945487) (lf 8265105227498765598796) (lf 122609573945487) (lf 122609573945487)) (node (lf 909387) (lf 1044959920468590648) (lf 909387) (lf 909387))) (node (node (lf 1204243) (lf 3539315) (lf 1204243) (lf 1204243)) (node (lf 12685090981) (lf 1035953265466703900) (lf 12685090981) (lf 12685090981)) (node (lf 135804250415303) (lf 1144037459110920276) (lf 135804250415303) (lf 135804250415303)) (node (lf 958547) (lf 6493974566855176880140) (lf 958547) (lf 958547))) (node (node (lf 12550627475) (lf 95665565057029) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148527) (lf 9371765740242601426990) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725987057693) (lf 1022401787203895308) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089211) (lf 6789095454835348815892) (lf 2089211) (lf 2089211))) (node (node (lf 1351717) (lf 1035945571099918422) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 981884782378696758) (lf 7047159881) (lf 7047159881)) (node (lf 6510321697) (lf 1022408385213284378) (lf 6510321697) (lf 6510321697)) (node (lf 3326229) (lf 7969714100451206758426) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3260709) (lf 8117504225823265783834) (lf 286739)) (node (lf 127005875314855) (lf 1035953265466703877) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698520779) (lf 7896134307331279798330) (lf 14698520779) (lf 14698520779)) (node (lf 1859683) (lf 1022431475360464928) (lf 1859683) (lf 1859683))) (node (node (lf 11476787339) (lf 3473751) (lf 8560289150480558047288) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 112155823800348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085573265) (lf 9372081008709192351820) (lf 123709085573265) (lf 123709085573265)) (node (lf 893029) (lf 1044959921273897028) (lf 893029) (lf 893029))) (node (node (lf 10182981044251920580612) (lf 95666571690012) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 828762948696850582) (lf 9297978762848117375020) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 103972048137830297449857048) (lf 9298185951520720978006) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1859795) (lf 8560081960708442816524) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521677) (lf 1144014369970962486) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624729795) (lf 1144009971320127534) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701903) (lf 1022399588314824718) (lf 69825498701903) (lf 69825498701903)) (node (lf 1148555360443678942) (lf 792714902438805524) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 7674728328156437577760) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 138546787581957) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082829) (lf 8486484160886587736122) (lf 114912724082829) (lf 114912724082829)) (node (lf 9003074083391570215076) (lf 1044959919126413348) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9961593089371192508422) (lf 3342687) (lf 999917870841004094) (lf 9961593089371192508422)) (node (lf 792729753094504590) (lf 1135020364117164060) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14430134467) (lf 1008919574282502222) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 5460875833932270125068) (lf 1957999) (lf 1957999))) (node (node (lf 1677910037) (lf 8053293061) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 1008900880974118956) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 9298194960918998990938) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147495) (lf 5903624714399380570126) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966546575) (lf 112158239719429) (lf 14966546575) (lf 14966546575)) (node (lf 1026932878448541828) (lf 9298194936729743179822) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17114603743) (lf 1022407285298987028) (lf 17114603743) (lf 17114603743)) (node (lf 3195139) (lf 8560172037099036901396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1630343) (lf 3162431) (lf 936838887815757860) (lf 1630343)) (node (lf 3154485291) (lf 94566053412892) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784583) (lf 9372080998813587701818) (lf 52232238784583) (lf 52232238784583)) (node (lf 7047258153) (lf 1022435874480783408) (lf 7047258153) (lf 7047258153))) (node (node (lf 3288604689) (lf 3441003) (lf 3288604689) (lf 3288604689)) (node (lf 3959840803) (lf 1144031961552699420) (lf 3959840803) (lf 3959840803)) (node (lf 52232775720983) (lf 1135024762163740756) (lf 52232775720983) (lf 52232775720983)) (node (lf 16040714415) (lf 6936651388628737638412) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563877013) (lf 94566926450732) (lf 14563877013) (lf 14563877013)) (node (lf 33539064438813) (lf 8486529189186280128556) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555816989) (lf 9371981942711529554020) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121131113) (lf 7674638246268285353998) (lf 8121131113) (lf 8121131113))) (node (node (lf 1319065) (lf 126450682986501) (lf 1319065) (lf 1319065)) (node (lf 8486466157489772093574) (lf 927841586850152502) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 53332690051105) (lf 1022408384944848918) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244301) (lf 846759197478977558) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384593) (lf 3490125) (lf 7674692308155511570480) (lf 1384593)) (node (lf 33538393350181) (lf 981884780365135900) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781587041621250719886) (lf 9371909871923351961676) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 614443) (lf 1022438074309378108) (lf 614443) (lf 614443))) (node (node (lf 5570207763) (lf 3473785) (lf 5570207763) (lf 5570207763)) (node (lf 12684927125) (lf 126451891093532) (lf 12684927125) (lf 12684927125)) (node (lf 135804116066455) (lf 1144039658134208596) (lf 135804116066455) (lf 135804116066455)) (node (lf 974899) (lf 7674566187574735667212) (lf 974899) (lf 974899))) (node (node (lf 14698373275) (lf 1135002772535476270) (lf 14698373275) (lf 14698373275)) (node (lf 1432179320012849198) (lf 9371783754641110941742) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 68725718491165) (lf 1022413881831981068) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389566573) (lf 8117261028144852451348) (lf 8389566573) (lf 8389566573))) (node (node (lf 10773348921001831055364) (lf 1135024762163740677) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638012103) (lf 8486511180285328752694) (lf 15638012103) (lf 15638012103)) (node (lf 6510223393) (lf 124804905025562) (lf 6510223393) (lf 6510223393)) (node (lf 3277079) (lf 6494001596149522546714) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 7674584212968361459744) (lf 1335429)) (node (lf 127005875364007) (lf 125353252028516) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504387) (lf 9371873833230728282170) (lf 14698504387) (lf 14698504387)) (node (lf 1892579) (lf 1044959918857977888) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 3227993) (lf 999902477678002236) (lf 1155085)) (node (lf 1433647) (lf 1026932871938015260) (lf 1433647) (lf 1433647)) (node (lf 8265082710607389065360) (lf 1144027563506171982) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8389501029) (lf 1022439174492110918) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256632912558071889926) (lf 112159246352412) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1107986675685179542) (lf 8486340038001930223660) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1008925627905540248) (lf 1144031961552978006) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007157) (lf 7674692288364302270476) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569877) (lf 963872583764852794) (lf 51131384569877) (lf 51131384569877)) (node (lf 46734412161093) (lf 9371909855430677545006) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825364418639) (lf 1022413881966198798) (lf 69825364418639) (lf 69825364418639)) (node (lf 1148555360443678942) (lf 6936804515414115024916) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 565253) (lf 3522871) (lf 8117504229121800667168) (lf 565253)) (node (lf 7046897705) (lf 139646433427461) (lf 7046897705) (lf 7046897705)) (node (lf 130306960662733) (lf 8486511182484352008250) (lf 130306960662733) (lf 130306960662733)) (node (lf 108203214782563297027211302) (lf 124805710331942) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11745222795) (lf 3424613) (lf 8560262135479863541828) (lf 11745222795)) (node (lf 1071952929991475342) (lf 123151745450012) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51133264076869) (lf 9371972923417646891086) (lf 51133264076869) (lf 51133264076869)) (node (lf 909359) (lf 7674485122781442850828) (lf 909359) (lf 909359))) (node (node (lf 2214797333) (lf 138547525812252) (lf 2214797333) (lf 2214797333)) (node (lf 34638576115739) (lf 8265105209906579554348) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733439131) (lf 8486529217773582450784) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800663) (lf 7305586271203111387150) (lf 8523800663) (lf 8523800663))) (node (node (lf 122056529363094) (lf 1144026464464650316) (lf 122056529363094) (lf 122056529363094)) (node (lf 98530627489893313900199942) (lf 9372080992216517935150) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202699612367) (lf 81370504740884) (lf 140202699612367) (lf 140202699612367)) (node (lf 3449251) (lf 8191327227616722354196) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598033) (lf 3195205) (lf 8191147093527231856678) (lf 598033)) (node (lf 11745468587) (lf 95663149137948) (lf 11745468587) (lf 11745468587)) (node (lf 52232104501263) (lf 963882476215369804) (lf 52232104501263) (lf 52232104501263)) (node (lf 1049465172316979368) (lf 1022420481854636088) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879456911) (lf 3285391) (lf 11879456911) (lf 11879456911)) (node (lf 1466531) (lf 119854821228572) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151126) (lf 1035947767908483156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7449747505) (lf 6789095450437302304780) (lf 7449747505) (lf 7449747505))) (node (node (lf 1269787) (lf 837765197128482862) (lf 1269787) (lf 1269787)) (node (lf 1548475) (lf 9298194935630231552044) (lf 1548475) (lf 1548475)) (node (lf 68725718605901) (lf 1135033558257041510) (lf 68725718605901) (lf 68725718605901)) (node (lf 8120901689) (lf 8560172033800502018062) (lf 8120901689) (lf 8120901689))) (node (node (lf 1843361) (lf 138547391594580) (lf 1843361) (lf 1843361)) (node (lf 5436416071) (lf 1008906378532257846) (lf 5436416071) (lf 5436416071)) (node (lf 6510338129) (lf 1022425977131155478) (lf 6510338129) (lf 6510338129)) (node (lf 3244303) (lf 8191291199919214952470) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646761) (lf 3457359) (lf 1044931877553029168) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 1144014369366392860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 9298140910026889052236) (lf 1712209) (lf 1712209)) (node (lf 1941707) (lf 124808529051710) (lf 1941707) (lf 1941707))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476094877844) (lf 1144052852273938460) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9076770979996205891734) (lf 1144052852273938516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 679987) (lf 8560009903114404757516) (lf 679987) (lf 679987))) (node (node (lf 33537319477275) (lf 927841587722567734) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685025441) (lf 9298077843139431333934) (lf 12685025441) (lf 12685025441)) (node (lf 139103322218701) (lf 1022424876948422668) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104664395965) (lf 6789122476433113088020) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11611218085) (lf 119854821228549) (lf 11611218085) (lf 11611218085)) (node (lf 14564335817) (lf 8486529194683838267446) (lf 14564335817) (lf 14564335817)) (node (lf 123710025179345) (lf 1022435873004388378) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195163) (lf 792718200973688858) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 8117396142730743578656) (lf 1335431)) (node (lf 8486322024707362447494) (lf 1144039658738401380) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535388872717) (lf 102262635135034) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731139018789) (lf 1022420480512458788) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 8560226102284798001212) (lf 80999653353768227677749252)) (node (lf 34637770711055) (lf 1144026463994478620) (lf 34637770711055) (lf 34637770711055)) (node (lf 1008921229187940496) (lf 8486466157483194499150) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389500973) (lf 1022439175163199568) (lf 8389500973) (lf 8389500973))) (node (node (lf 12282175639) (lf 117653515763717) (lf 12282175639) (lf 12282175639)) (node (lf 1405189058262908952) (lf 8043699245025388494892) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 123159866572952) (lf 1008926171352268890) (lf 123159866572952) (lf 123159866572952)) (node (lf 8389566565) (lf 990868890009976844) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805797015) (lf 102263642062906) (lf 10805797015) (lf 10805797015)) (node (lf 97926681079912863791333380) (lf 1008901982096457774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025195727) (lf 1022431474152505358) (lf 123710025195727) (lf 123710025195727)) (node (lf 1040505) (lf 7674692292762348781588) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1613957) (lf 3309881) (lf 8560262115688654241824) (lf 1613957)) (node (lf 15637749927) (lf 1144052852273938437) (lf 15637749927) (lf 15637749927)) (node (lf 130306960629901) (lf 8486529196882861523002) (lf 130306960629901) (lf 130306960629901)) (node (lf 9076870067985174806694) (lf 1022435873809694758) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 3359079) (lf 8191327255104513048646) (lf 1187857)) (node (lf 11879702701) (lf 138546787287068) (lf 11879702701) (lf 11879702701)) (node (lf 51132995510293) (lf 1135020364117508174) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523735119) (lf 6493920523659648335884) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972959257) (lf 837764097616855084) (lf 5972959257) (lf 5972959257)) (node (lf 94905178115550791936065562) (lf 9371909854331165917228) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029675162) (lf 1035951067651424352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986667575) (lf 693632412101591054) (lf 7986667575) (lf 7986667575))) (node (node (lf 1318945) (lf 1035941173053407310) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 9297996782744185028662) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967038159) (lf 1022431474555158548) (lf 14967038159) (lf 14967038159)) (node (lf 3383707) (lf 6789095455934860443670) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253511) (lf 3162439) (lf 846767993571999782) (lf 1253511)) (node (lf 11745452195) (lf 1026916379263352860) (lf 11745452195) (lf 11745452195)) (node (lf 100949364644899552838074382) (lf 1035940071327039564) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 893027) (lf 1022431476971077688) (lf 893027) (lf 893027))) (node (node (lf 14026940557) (lf 3391859) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 1035951066443415580) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 1026943867054456916) (lf 119311441748167) (lf 119311441748167)) (node (lf 7047094321) (lf 7969687071156861091852) (lf 7047094321) (lf 7047094321))) (node (node (lf 10404368996933625331722) (lf 963865986829303854) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1548461) (lf 8264961095818015064110) (lf 1548461) (lf 1548461)) (node (lf 68725987057749) (lf 124807724097604) (lf 68725987057749) (lf 68725987057749)) (node (lf 1040507) (lf 675621312126959636) (lf 1040507) (lf 1040507))) (node (node (lf 11476967587) (lf 981902375571374166) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 963870383869182006) (lf 5973286981) (lf 5973286981)) (node (lf 6510321753) (lf 1022439171270885398) (lf 6510321753) (lf 6510321753)) (node (lf 3195157) (lf 6789122479731647971354) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1812045835) (lf 3342673) (lf 846777889176649784) (lf 1812045835)) (node (lf 103915728511147) (lf 963872580610506780) (lf 103915728511147) (lf 103915728511147)) (node (lf 6510223439) (lf 9298167931624653324364) (lf 6510223439) (lf 6510223439)) (node (lf 1958091) (lf 124809334456382) (lf 1958091) (lf 1958091))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930791) (lf 783720901215895596) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348821) (lf 9371927891819419615318) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007251) (lf 6936723446222775697420) (lf 2007251) (lf 2007251))) (node (node (lf 51129237069845) (lf 963870384875814966) (lf 51129237069845) (lf 51129237069845)) (node (lf 12617973920) (lf 8265069182209072152622) (lf 12617973920) (lf 12617973920)) (node (lf 138553297944780) (lf 972854491970469900) (lf 138553297944780) (lf 138553297944780)) (node (lf 1139548161054572732) (lf 7969714097152671875092) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 30239724216359) (lf 1035951066443415557) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 9298194941127789690934) (lf 1663051) (lf 1663051)) (node (lf 123709890961569) (lf 1022407286104293408) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440925) (lf 6936804518712649908250) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p29531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154456c48438c261af439e8842922324442b6897aa3b7075c1c14843840618d23dfc7bf1085476641382a0903f236c40f50d38812434a816c17b1bc53f867ee8f7502f63b9a13fc27f0d153eb625585930a5521de46d88769e473eb4791818720593bae76c8eeb02f63f8276cc173030e3b628ebc4df0e2936e66dc8d75030e38228eac76304a60d9c19c51d3916e23b440e51d190522122884d1090df1473e1128e4486970a9c1a548b991b622e28e6c5ad0c151ae635c86328f8b23a43e2805a943f016c50f81eaa397138427481baa393224c3f4c8f10fd1471e46288a2a34305448d048df91ee237c37c51c5838a46ae8d587ec912b22543efc8f30fbd225e44b88e92387201c0e551c1900e07328dec54d237946fe669856918e146f62ab855318b546ee0748118a37346e42c285870b1232928dcd1b91966164468451b98b26165464d51b7994e165c67c51b58b1a163c64c5135a26a46ce8d98c7f0aa233928d9c5490a96318a89acd2118ee157466d47cda26a1f328d8c3cd08e920c6476883091c323b447086f8a35f23a444b51ad90061f4e47887d2a35723a44035193a356464c67e51ab8b26165c65551a9918a21228d3c3671809223e39d84d5111e18ca8d2c8f30f99468e0a991a181c201e28cfc36906d62d928cec0e300f1466e2c985951939466644084c4943f20343e14a1d943a287c03c519781b201e28cac15500f1464e2ca8ca2a3231da436584130f2e1c1429e51838ed2150429f867f2305443e3b3910e909b213442a88a6a31f1d9c3a086c50f2145d68ba8790911b23b444648cd8d6a11ec33888cd08b121e64588878a21b1d8c0ac85592219463642a884ca3170afc1585189857e0aca419c833118b236c46251878b5e1e528a1c76306d2450a8c2d0fd11e9460e382879690e3240443851498c2645228c0c6830e1e150a8bfc3b50c6543de2b286a1013a43da8bec09d073610aa8bdc40b088145e61fa80788feb23c43fa517790121f1e3e3805aa19f1dac344826504ce433a41dc8e91075233646688f710e520fe456883e8f7f1efc40d51758e0e0d0a452c35b114923464688670914b1dac3c0877f0cf222928a9c76b0e260b8417191530a8945ce130868aa2e302ec238489d920222728b7c76b05b60d0a28cc76b05b60d1228ac51500ea14628b6c76b0f2d45ae3b5834aa2d31dac3c951678ed605bc42251658e9604a418c44f983ae06ea279c4f90e0a13ca89bc173226d458e20a8411005d18de3098636a2c3185c36383c70e8e18fa3c7c7430f1d457e11f82390c55457630b861b0435232e3df88cb0ce1456e2d4860aa2b31dd433888f51202232a8abc86f11622082452c70106851eee3dd88a4913f23dc44f51558832454e20b802e8937126c44f51518c8618d2436c6190c3600ba422c4ad0b6a1512412c8db10d91ee634a847b0802027421447b5894a154429444558e9604a418942a58c26211442487b50f72209446088d1054a115431b482d8e2613ea22ac4550ce11ef63de882c904f209c461c8ed1185453e12982a0a29b093c15d82a0a1af435c338514b86c6442a8a4c3b50c6d223e46288db111d44e63c591390541451e29691458ce2228c46d88d08cfb1a0433e8342a2870b3419c514184a60b341a0513f8a5210a489ec89d120221a289dc89d120223d2414c8db105144e641488db120d20f602682190d92444a190c32100b620f43e3c8d70f8d0bee1c483ca85e30bc438082fa814700e414380a2a26f04dc075810b038e1f7c89ac8f31009058e256853e82c3058c004816081ef03e407b8714a2670b541a1513185a60c4a865c749219544be383871309e1137626e84e30e2944b601d814d00f144ae0ee81fb0e520bd2894c1dd03f5449e1228658a24b08ec11c828ea2470fa41f58440a243013411e8078a23f08cc18e511d809e0fbc03c511b8dba1b8481d51198516445288bd115014a1ab414751158072028a378c6f50de21bbc3388635119a23dc460480d91e62032002c04d0009444e11c804d03ba0872002c21d002e01e2000c00d000a000402d83b70f82217e478885e8923124403c51118eba210c42587bf0f7623d4452852b0a5a1b9c3308774a21f1b343c850f18ec610140ac90f10f7e210c44e910d867e1bdc29750f18ffa21a4878819aa2171d9435187250ef9197e32f877511ea1efc42188dd067219b437c465f8cbe198c37c8339221323844768846a20f05bc87a50e38ed2167c87147b78ad60e6c391809d0c22189445b87b7103a21ac13d866f085544160368516a20721bc33887bb11a544063678474a1ff05a40b6802ea1fb240442150fb839e047c0dd449b8f6a240a24ac49500e2126a87cc129037943de23c8401085143368668544a1eb1dac12d8359068d09ee350827aa1e71dac1ad877d0cf20d0a878c5ef085143be3548578a1db0b5417c50eb913a12941cd87bf11021302314c6150c5143a63a58714a1cf0e9401750e58ed212b42d890e3882614f2870c769095a16c42098544a1bf23dc422427b813a09ea86ec3f50cb5436e3e988f110f54366338890321af23dc46647958ece1e5286ac2cd067d434e3b084a50aa614a247fc90111fd43462ae84c0a19f150c866c4b3096a00ba865c6170d92085c31f438f871e0f42864c7450f2d1956129825115fd194e32980770ca9) (ReplayFast.packedGroup 6 0xd843be528584ae0aca941c2570d154a061d28444a4ff129429546258736189293ec2d523da44ca93dc7470e2949e62449277881648ee363923aa4eb1ca43145273810a00ba938c35724df1e54340913289af140426b526d8a021302935c69f06aa09da934c1f90c55499e3a3863a906720cc184526585aa0d1286ac6c321a9498e1338346a4c3098491c525f916223d28bbd1770385497603b80730a3d488e336922286770b3419d525b81b6111210fc23d043d2396339867911c919f637d87010cfa1e4292cc6cd04c2239292bc071075544ee89d852ca4ab0f0c017525380da127a928c2d505e9493e0fc86a70c5d4936128833ca497128c260425b84b60d0a924c2d50e29491e12d9238a48b022488a51a1881e4682921c3b309e14906244923f8ae2182291ec801033548ee1e3846aa4730d5c8995237871a0ea291ac74124671b143cb523191721882917c4c1084a48b64128886a4431c6c2558501244148262bb9208a4570fec31c5229847e0862913c6a30e4a1dea1d3c6a5074e18a2912c261056d488e3dd88d4a4430e6c8a0521f891e182a90ec24b0cad486e47e8774a4330acc15a825f0439485e26a888d114148561308342a4271914895c6992255423e3ab8753211d431e8639088a28315448a087b4a42312242bb8608a41f240c44f87b4a41b44ec3ba520b8d3e1dd2868c39b09fe128c39190d08f67046c3f487b2a4131aa43bd52078912102c23542c385860b0403c52058d9a1e3a901c6cd0f2948063668796a3ff18848fec4c1111222ea8fdc6a90aea1dea8fcc743221d47de354877ca3771b2c3c750c78eaa431a8d8c6a90f0146862b8853ca2ff1b2c2d58796a2b31d74129835322b145d6252914d881214a2163c2c7058a01e28a0c4c1110a228289fc59d227312b429e512b8736188288bc25306814436124865aa1e31b2c3cb487590ea223426a50d5849e22ba236c67f08d943361c483cc9f5b435c46047b5880a1ed2152c6c305493b862ac90f0919b10044664ed98ebe44e2480c761227d197e3ae865e91ef006c8d8488f8c26223a479c405221923c63b490cc91db00f489548e98072445a473c73b22fd23963b391748f6f1a843db48e383163b821a5c76b069523760c48ed891b7010c8dd46b98c261ae246bc247234123463af8fac919f1adc8a648bf86ce45023dac7610f690cf63b1833c8c431844310410b8066042a319c6130c6507b601a81ec83df00d40f741eb806a07aa1cfc037073d0e7601b839c874300dc1d0409f8062027a050c0310141046e021811a8233010c08c411d8086047208bc043022d043e019810e815b010405640af808202ba058c0410161081e0228206841301141044205808a0812088c03302210e8e01b83a284170114105410d8066043245bc76321a90ee602383b88777011c1dd43b7808e0eda31ac6130c69220e47b8882916b23dc45a48b19202233a431c901117d1ec646b87b090b3235c42c481791ae205a407c8d7101d1f6646b87d890ab235c431481591d220523f6c8e90fd91f8647487e0906f215441b482390aa208a448c8b111212226458888890df22c4437480191622002457c8db11a122164768884915b23b445b485390a622ba42ec85310b9226e429889a90ff214c43f486790a6219a428c8ad10a120664568818902322b440847af91e61eba42bc8f310ad1fde47987f68f5b23c43d648a991e222a2427c8f1109d1be647386f891ab239437c48d391c61be2467c8dd0df119c646a86708f97234c33847c9919e19c202dc7cb00b51f0e3e4805a8f831f0c02d47b38f82016a008c7b300211ec63d880108f5f1ebc00851f587361a64391842b012e0a4c0f38624a2a31ac4309915086731d8c19c43418ec60d0219dc76306750cfe3b1833e8eeb1d743ba478b8ebe1e2a296c7610a5914c63b085308a531d84294452b8ec214aa297c7610a5d188e30886228c4b184431251918b6e46423c7c7670f1d20f611c883c81470374051515f8c2a457a17dc04f05f521163b4884482c71da40b151338ed644ca894c2392251446604391188433013410c421b809a086a10ec04d043908860268220879b013c1e643d1809e0f421e5c04f07950f2602783c8879f013c1e7438f809e0e3a3c9c7670f251e463b387908f2f1d9c3cb50c98ece432210fc04d043d07ee01e81fa8a831da42a0453f8ed214fa2a2c7690a8914f63b4853c8a871da42a1477f8eca1dfa053c039014d029601c80a483cb186c0f243938c320e4a089c03b022502f602480bc8c7f185c31f412b809604aa054c039015118ae30a862a8c5b1854316463d8c2e18f231dc6170c7518e630b8638875700fc1d543a9807e0ea21d7c03f075d0eb601f83ac876300fc1d843438ed60d0a1a2c76b06890d1e3b5834686931dac1a4462f8c2a18ba3c1c7650f051e063b287808efb1d943be477b8eca1dea8f4c75d23d1479e3ae91e6a3031da48c0515d809a45728f9c51b0c151eb63d68010a3e30f3430c83910e2947be38a8105012947b6342826704ca1c548f5c4af096200ba04ac6850d06025443651e98ec21d8c61951e78ec21d7c69a51e5809e13ca8f1c7350e6e344a8d8c027082a46c28f0cf1f1f52061c81451dda3ba2a74631855518ed3b860b981871dc1477e7768f7b032a40a28eed1dd0ad6156466d51dd957e)) (q (ReplayFast.packedGroup 6 0x38629e5c037006a388a9e4c3e507c23a1a50fc1d9143d4f1e9e3818902ee36aa9e3cdb502e637b2974c0c901a235f254cc7df25d12a5e54c8645152d4f1621e83aea77b4ef46b981871b694ef60c493bca7874df46fe53c19d4217ac75353bf810a02f29dec18d1ac54eee9dd8e55044e39129ddc235045638c2270c3ed09c14ee69db8e111c2a174470753b7a76e3a6c2ea8e9ea76f17ac2ec8ea4a76b37042f58dbea767371c6df86df1b654ec670581731be14ebe6de84d11b514eb64578849067d4eae14d8da6a753185430b8d0b0c9a34429bec6150c2e4df2678c6010ef533ae30a861718bf33ac3218cf098bb318462f864518b94e9e08c91c90a154df69be93a58c92193457347cd8f9a07129d1ce630eb23a8a9d0c6490c9a34da9cfc02301494e7623183caa737187c7055399826204629cbc8590fdd4e5602380431bad4e4e2f68e169997185430b8ccb0c8a33229c8c7030e1e185c30c84f709ea11841e5538fa71e1d4c3aa8e60a71f399c3ab8ea6a71b02d42385381a70217ac2f28ea2a7033a742f08e9a921f243c9c0538b867e4e26337852ea3ff1a641cd91fea70f382c9c2c5ef1d0d4e0e30a861907594e0670785e91c21138630b861909c20f32487c5ed0bde3a6a486c90d121e01e2219c43307e20eaa9bfc3031b954dbe01d936ea6fb185430b937b95d2190c57753798c2a185c55d864315714dde9bb8d85030e370a9bbc18b031e358a9bace1d0c3e396a9b8ceab02f24dc28e1c7c523854dce75086e11ca946de0b6816910d91e163c291b9236d377e74b8ea509a2377a9b8cdfd1d56062c0c78dc71b164dbe07a808710d94db637e877aa6d70fe4072849ca6d31b2c2e190c8a4d31ca493453678b2616246124c239846163461653658ce619e41595363829213a40955361829213a49afc3ed0a354d761c483aca6b7104c2385359847a0872829c0dd22293bfe14f90529d9f3bfc1838ece85c30b841328342a45318fc9148638a63f18bc1228628a0e31c6c98f504d9e3241341389070a6af03740728444a4b7038c92d5355809601240de535182de454e8a99350a6a7103c2b88540a6a305bc9a8916aa2a71c4c8a953518d12099413388f0a19f0e6c99d48e78e8e49f2472c35d11c914ee30988e68a671c4c299853b219e45aa294c52914ca1e94531534f8db611629a6c7430f25454e2a2841922a54d2e1e3874709e14d2610a8314a3831f148e04347810e0d1a9a3c16f06894d161ca8620a65f103c4224a618e5207e452fc35f05e5058e2ce816294b705bc9684a598b3a468252bc5530a9229742948a6494ab16fc09484f28a531c9c2944a538e8e18e235cc1d10a26182a294ca63268a4824529932f0d260d84885877d0efe297c33986770a8e15cc3268a5714b60e6c25284050c4222cc45d889d10c621bc4448529084a13042c1847708f6140452a8a5908d646ec91d83b314ce1ae453053458e5e2984398872d14b2299c9a1c5a724694d0645788d2a67f16ac91a521f83aa487a99ec8b911454cee3108425267321bc45d53318b421e5a997d331265d4cde1b0877ea6634cc453293358d464a1a999c87708b14cc63908a56a65f297c3918a56a65b0ed4447532b85a61c52994c6a9250d4c9e0ee8218a2f712248bd53258e0e0bca991c2d521da0bcc0a68112a64307e4353828ea63f1934310531d8c86188298dc14f0a2d49a63539268a4fb1dac93e531981ee4c5207fc29f040903f609580ff01fa1c5298bc6c90561043e074810e889719cc33f8444887f112c33b8442886310fc218868a8fcf042c18e883f0fc90f561ea8387021a1f9c1ce53158296044a989c631040d4c46353862aa61f1fa408b530d8cf21a24223530b81d605cc086530987f6196a983c7290c5d4c1643387f288e7041c17b446d88da11ca981c0730a392cae339867f088d217642e85050a062caa42ecb3309fe2cea3f3c85d0fcd4c060a9851ca5ff190c68852fd80ee01bc24e52fb87b61f1297cc7450f2520b63a58129105a459297bc32b06f510be3558780862f10bc21d868a861f0c5c383830ea5eb092c1fd865ca5e704ec07484d102354bc615b82c8a5df231446952ed8fc21f5a080c1010e294bae074810ca5d3042c004809ea5cf03d408948ab8fb222aa972c46109da0f22971c08701494b8608687dd0fd2236a96fcccd0f3e334296ec30303b2082296dc07d015e02848d287d4a5b301b424c52d782164ac408c52d585ae00ba969c7110e060c52968c4130b721512967c24303f545e601f9178972316245c852cd818a030c80c52cb810202ba7a0c0d1018e3d02964c3e31d414b1e7498e3f0c623a9a962c4cf1d3d4b0e25584a319b94b0642987f2a57f47ac27a52bd820a00ba151c253054543361f490cca577096434552b983b207aa95bc28303f54ad606d80a8a5671b1c10a863ea5631f7c3f552af83ce09ea956c0d501514aae877877ca5530984887870722d5482e1aa872124154a9e16d929b25394a961a283470e0e4a8e34087908c4b1a6431252a1880a10aa94fc21706314a763a28790a5371a048b552998d561df294bc06d02254a56355929386c61df276cc6c11db14a463638747078e18e2947c66f06814a36377878aa5170c941acc35706fd096e1ac825a91cb1c9c3be467d86b619f4472877ca5131d1488752878e4e) (ReplayFast.packedGroup 6 0xfe4886540782a6504a272c5f709c94f6e30194068557104c15552b9844a4ae2838c68f20e14efe0ba93da8a771aec29d52e587d64b92959c7492565482e2b6920aa56f090495b52cd818e4b327a0c0d31e81236e09788da917f1d8c45f45bd810a16f2993c239264d4d760a592e6811f035c04743e987d24d7206ac0d5277d520e1f99382a49f1ca4927483d83ba20f217dc3e905f544a601e9128a9031b3c05d82b6a8ff09441b48338a5ab0b6496a48958276225266fc5950a592cbe66f8695165d337e66f869119c951f61a98ab699bf1a3c8a58cdea8f7213419f547989361e2a530c2d3064a2982a3bc7490c7d48ce2e09232a8eb0fec28f5195848e4652a39c2490cb951c6275812a85db0534176546f81be02a2a36c3f70a350bb617680f6a8d7010c09a87c4a4eb49d40fd546988a602c2a33c67708e151962e884530909518e0898023281e07dc88a546181ba158aa2fd0db09095176340868908e9516e06f843925c551660a7943d0225515e2a68ad1156a157c56c545581b202f2a29c09301221a2aa28c0e504920b22a24c0e3093d506606f94188d3b1a742028557084946760a2919ca4931dac92454478cde19a443b88c508b21b6c319524b8ad2492a98cc401084943161698a5ea17f186430b870f0e0613c415ac3eb07950abe15a8681055d4286393877e9823170c608500b8c92338221dc7690876021c8c0808a93b327642204fb785b6096a7acc3511505110e22184470d4a4d726dbc6190c2a01d41d64c95864a44c263fc14b02264b9c07c8542952b036c2b1c087222912e60eb84b90a9b511c2a4854f0a9a2afa25cc1d70ac612e4503cad119a614ce2b68d208973075c2a384b90a66103ca278705152a15b45478a06952b103ca27870503ae1e6c5478ce6940f075c3cd8ae48a6714cc55b8569152914ce2b7856d18b512e63b481d7039e151c5038ae319ca28242b58c7f081e44e4a278d070dfe128438987050e1e4c6464a85830346069c2dd85b90a6635246588c3b0d7e12e427e851728920fb41fd86730d4a18e469d944b1a8112e639b84b917e60c9418944b98ebe0b341b4878b120a3d646db8fa7097223827acc17f0976402a64ac54703ae2b8c672856b18fe103ca278705192a1e7c6a24c958f2635224ebcf59218a114485f456383ae073c0e985470ac615942b3856119b6318c3b4840f2272333ca2786ff0e0a1c3c98c94530a8205b44eb851728920fdc1f989d98d5a445421f49d78e0a15842b389d7192a43c4a2849d78ac215942b38c630a8e162c4eb8cf30a063edc0cb90a106ea431a4ebc7050e261bfc4ec89d7039e074ca2a807922f21e8c1fc8cf7088219cc3cb54558496091417b54538b7651463d18cf6a8970ed4321888e8ac7151c2b1855f0aba2b6454e840f28961c14a27c543034614f2a26c3b50c8a223aa25c55f151e1e8c57b54498a2e0fdc1f98440a27316d489c4a8f8b761e4a2b1c547156a2afc2b18a8f081e512c2dd9448a89714f4382879328931e745605447a88e2b8c2a98ab6a88f156c2aa8ce4a5d704bc97554458f8e2264286544387520e241c5846aa60701dc98141038a462b0a080c1030201510603e80c1014150fe0ec8204a87b007400a814f07ee01e2a1dc3ed00f150e60409134a2ef04c48bb47cd8f9a02829e7c0df279d0a560b981c4851b0a3433c8294a86f046ca1ad30507754e5e25e838725e64e5c1d054338a6a15eaa18c803039550be0e68a99100946ae8d581caa85b0fd41d6542b87de0f32a14c0db284f10f4052542581b60292a11c0db22290e261c483e90751508694486cd231e4d64158541f80fe02828e2c131238a0462a0ec0c1015d506e04280d50149506621a80a4a82f0e1c26983b6a82b1b2c3ca541387ee180c28e541181ea4fea97dc04725f5503e00a801d00f15036009801b00f103de07b8112a8170f5c22784849533469454c540980da01c428f5177808645daa03c3f701c6125aa02c8df118218da985c1372615022e044808b0d1513961fb814909ca145a8dfc453015d46ee14f80aca26b114405743b9870e18c41dc45bd81aa4452217c5bd23750d961b2842e98b3501489a91bf0abe158c62c5405a37a44d28eed1dd280a501c2b685691525501ea028ab50ade3162a02c55b0aa6155c54742ab8b7214f2153c2a705561a2aa01c4d102315006075810aa7ff00b41e1821a99d708a467547c38f8620fc18e4209903208229fec0eb02fe04ec25d8895821a225428553fb829e044a882c07122094fe611281d903dd4b8609780e902fe4b828e1c0cf2385023e04782a701794fde04080ac91bb237475d81771d854a4e35586fd25254f869f0818d02ee359a149c28f0526037405253f589a237829f9c623116b22d44605125a24a4fc6189821c8bab3a9c2ea8eaca7df023443653ed9bee17ac6fa53eb9ce205dc6fe52d38096013496953e98bd639829f3c0c31b3d33a63248ce8a7cb04bc0748116a79b1c0c38881a5063133ae17f831c990f185c3268ceb0736190c64353c9a7923a3c1ee8ea0a39f4f348e78e2ea7c704fc09b8dc0a7c337b40ba8d72a7bf00f401c8292a7bb1a1438886fd05224dbc17a53db81924f6603f809ea7af053c28f53d581a603146cf52ff8c2a185c97f8d0ca7a7050c0798112a7a306a415b53cf887202929e6c2310456))) (q (q (ReplayFast.packedGroup 6 0x55c611d82c8aadf1bf430a912905e555b6a918d1caa1b1d2c25681290b6a13d216ec2dd2a1955ae052828caad31c9c94a45b38cfe16caab3c5bb24054b069608598a9cb1d0c38a4541882616e42a043a9a3c20ea2172c2e50e2953560b794d522cd16ce25685b30a8947d601e803b05f11eb60ab90e085a3209445c86110d3253948fa42cf85a20b3c3d6880b03d55596308910884c305bc13055638b2a45d2a98c76321be54c2ab0c2390435126e24d914caabf1e7c691555d837606dc04680bc8a6715342999456aab70fcc28f55598dfe13ea8b9c7670d9a45caaabc7432aab16cc3c950f18b6e43c2aa9c745151d55462e08792aa9f1c9c8fd554d8dfa1df23c7c5b30f1d53462dd816f29a154c6a9888deaa971d0c2e0916caa93170c878554783263b4aaa2c395249d550ea619228aa83228c4629522a6331524aa052838d564a4c94143b187e60ec2881d1032631478601f803d0c5d0ea68f083a8a3fb1c741cd91fd20e155062c39174aa7f15a42b68a9e90a7214c008553d8c261aec20488aeaa771d2418851ed8e9647b2284c08b014d141e2838509238154e634187148cbf0b34390865ea9c3538419f55378ae253da29fc2d70a7d54d60ac852ea98b16b4a625533a5aa1c52a98c66d0dea0ce232fc4a30cbd434e2c890d2873f187c1cf552f8aa649faa5ac55329693bce0bd8ef2aa5b0e6c98c54c589125312a95c59122e954a636188ae8cbf1cfc32f552782b23e3aa85d0fd113a12940ac950aaa4b0134027863e902f081440b87ee9f1f12947c748cf8406233aa91c6b10c921cbc31a5521a35a07123e6c07f019205d43e6551f806600dc263549d8e76184c2048591076a52743e5551182b234cc0ab9510aa3b11ec98c551b882645c2368c39b0e46184420285510d2622e441288af22561b442125519918a14ea99cd3392541545e260888911a923b647682f0aa2b213419e55138d76232a950c551254154462d19352aa1f16a409481b6aa1b0b7c017550b8a5e19bc19e526d894649b2a75c71d29d55426337833eaa0f1b3c209868aa0e30e6c8385505810e05c2a81d0fd1101540610b8310a9ff0564a67538b913a43f49c554fd8046044aa7dc0d1238953e603a80730cb953de2d19353092643faa7ad47b299d53ce13c819b10022082a78c84729df14bc33588e0852707e4a718027052552ce12b94b7296620f414754ed915a1f22a75c6130e5e52820f2c2d703c953a625286b704a61d8c34994cf04b21bac37a94d6a9cf1b143a0863aa9cb093445754d78ec6228445388e1231a19b41a054cf8aa2533a7c7c4090a5d09662a884051f1d079612c81e4a60f102ca6b50c9807a00e4146462b8d9a43221d4d307075218aa26bc73109ad538e927926907530fd41d454e18dea22ba7fbc09d0d4209e27c7d145299d3c167c78ff702f63c12a6fc6bd1ab553760a692e6a9b72bcc3248af0a9b3102429854d7891211c2a6ac689069118a63948628a9a719346ab54d1a2d61a0434487970e0a1512a67c4a529915336801901f02ea3c4aa65c189031a3b32a64c4050a5d3fee2a88ffaa98f22c445954c5881645c2873c0dd01510e2e1c583ae9ff71c8c347864d094a0e6c2028621267a14ba7eecffb298a062c7ee46298d4a18a4873862aa3c307d40174fdda98a05fc7ee51dfa3c2477c0c5818f1d8953167b281791ee93fee80d8f9302e63feaa61c04f078a00baa60c23d043548ae28d935f245552fe33f8544a97b451429748d981be158a319c63310c6236298bc217262d4a7e3a4929ea97719246a754b98ad6155463c54b78522506c15754b5894a14baa59c29128364a12a58c04b009206eaa57c2f527a644c2a56c3890c520fbc98f54ab9a6633042c88d16a63f4c7c32d8628a953146c0a48155061d529e8af821aa94b45bc34090c8a9471a5413c54a18ec2129446f549fa2be18ac86e862ea2a705bc2d19152a7bb1cfc30983b527ba2354183949d9122136aa4dc5ad017606e2873c1f521cd45c6367917084c309848b54671880a19c4457918d114623caa4cc72705aa43caa4bc81f115e1b5413c5495810e029aa49c2d5292603d487692cf05e9524e16a932303f601cc121811305e94c9637d9324a9230984899548f816a11b2902c5a72409455655e8c61013a2cca29fc71305b245542a244b58a7e150425a8419005d124e25984170a7907960f981e48923124c24854878e361c7c67951d984064764a4353ad8ec64eb2a46c645108529662568a58a9171e043bf86730df61e42a44c75f0d82094c1b588af1092228c1a086f70a5d0d1e0128259052502260538089068d4fce347864327e6521a419c73d040620cca43c643108551960eb8380a80b0c6c1be4ce98c9a33a29eec61328094e5e33a93dc8fcf04e43f351ed8ed647b28f8c04f23e1233634988cc92031014480536787c65192925c7212495471607891c4a6130f649cb429582620a52611d367184545061259308a18f12948a0508fa11e431a89bc033226d23b611c88eca8ff0b34a3f4111827204428cec04b2339431619290c4a80304e4a00443b887210eaa1cc0c7287144d60639134a37f031c8df43b987c20ee2a01c13528054b6e06092daa62708ac9894a578aaa295a35cc5a90d71487e2d6921ea483167c920548587e6146a919c741246551c60a49470a827) (ReplayFast.packedGroup 6 0x12b43b4874717ba49ec2784d1b865a053c17a4d09828604aa2d9c5b30f1d341e38e861127b931ee39483a8985b094c1a7809d05760ce43df94a28eff0d84393928721de1dfa5f7c55529ae53c49c44bdd8c2e4372529c6c914a52cae683877a916b523445a921291070ce48c28774860b07f418441c99106072418287a517e619f43cf8bf4860b07241ab83048a6719cc29948eb8d9a4622299cb2b08920fc424e430583920b84475867d0e66220c38e918f24de496495282210b06055c5ee857b0a661e945d08d211a821d84252927f0c26080c45088e120ce0c140d68fc497bb072447585bb24dd2f0e03682c895bb0b5417c80f5264523ae0e494992659237e1e083928f5b1d1c914472f87f2487226bc04b009206ca198c51f09ed072644181c90f3e1eb45fa833106c24a1c877948a8663072499a87ad110607243cf8bf52aae2f7428084a30a2a463c5f786490e5e184c26b87630e3a2fb432990b1066222c446f88b3118241c429d8bc3179a15d48c8433186620d84851488b857e30b23d6c1c9266a135c16687330f3e1c743d68add0a2a222c69e8d01231e14043298d370c9253ac85888c111d63424a91488b95ba1eb425284d7059a1ccc3cf876303921c7430894a11162230447588b31116463c99486530a2a1ccc38e864d20e2319c63d85012a463424858488b894a0b3438e87630e66184447088a1108e222a56ec79f15ba39e469e4add8f5a129426b82cd0e661e7c3b181c90e3a18444708847114239e4445c4a50eca2b942aa81592a4e22fc2978cb3174619bc1ff86cf116e4a0c1a78b4c8f5b135c16687330f3e1d8c38e87ad0a2a2b746918d1b111633e48c786110c9a237c2808653118223ac858956d1a130bfc3ad4add83920d840e491b10aea151c3d6851509ae0b34399879f0ec6342469e8d0115ba463c28086531a6e184c3249199214606240c9817d207e3cacac290129a1307248d885750a8e1eb43cf8d0929672a3c37d94b30ef934266848c810946542e28091fca36307241b091b0a96719cc2dd8794a3631eb426b82cd0e661e7c3b181c90e3a522c69e8d090c22128c8d847ad8f3e1eb46918e798e8655423d6c4d7059a1e7c0e488832aae34f457286110d1e0d84a5985470aea320483888b3117643f44378e79298e2d34128834f0f720cfc3d68cb2a98f1aac6084e79a1fa2e8c73c87ad117d52ce85081c8a7bb531c838527b85ae14fc1e290fea1bb12b493d4d078dfe14f2658d24f29c649a40fc90dd004e01bc124956a984b0d3ca3f4c11857e52ca5f2c203108e20c4184488b894a128c67c482f86c60e0226bc1c909ae463c61b888b184a2f94417879497cb140425186b10c92160c44783b51821222e3a18791105f19cc94344d78f3e30f20e4c88317ca20bca85888b19620b343d284d71a41071e0e38053039132c64418be511160d9c3d2956717412c2635d93dc9117220c58483690f4a3522417c8831116542c996882f17cb1e945f9482faaae463c5f287630e3a1ccc16687a51a0e350425188df105e2304ac58ba1240619242db853b19612c265848bf2a65b1e94996558b8e66080c4218755061156263249587917e46a442153218ada0d4c32f51e9855e08fc90c4e7d828e04aa73cc76319662e8c681c253119530b612b932096131e645fa488ba3d22c24a8585330af639f4441871d0f4a2fcc6908ae30e6612940ac88e129ae211c61644d7894a1ccc38e918f1a8253ac44588c111d61924a9188431742443c90187430b06341c28084d706061d6a5f2c5150c2639e42808d029613220c5f2857b0a662c24166950b8f4a30ea584cbf314e22eec1a9950b212a23d41af920b16114e260ac8c2da7120d025f2cc2d059a2f920cdc56b013a3fdc0ce819b019e04240e55139881e15d489c52138e3a484aac0c2032a45557e36585c30f293ede34d87ca9a8723843dd866b0a5d3476a2981709107557c3cf8fb706c20b4c393832505ea4f4c64a8745020e0bcc68e84a50e3a34245728d430a021554441555f9f6e1d2c39382d3064a0d84a5754e1869e094434a94e09a3b1e7c68e864d0d1e3edc38e82d30e4e0c941b082f505e64f4c0f386231166218c6a1c325192a0c3c3a2874903ba08e46a1821a9a3b3474aaf9580aaab1d2caaa5585810e5092ac0d5532b01560e15c831b070556063cf8d3c9107131444188c0aabf4cd47db4d1daabe1d143c8918f0f261abc36585832aa234728ccc71d094614044589198aaff0944457557da2e21a2415951b1916222cc83891b1190155ee894830eaaf30b4c19283109a8707f410b95231a85347668e8ca719f20ed432484a30a02223aaa0c847251d3ede3d28fb7265b1e7c6a44fb78f4a1d143c88793231e1abc36585831a8219246588fb72aae341c251850126593ede3d2918f1a82184c3a287910d9632c43579289174234843b084092a8230ec7db92a71696055c12786950a6645147c755418f4a34843a287910d9632c48c78d4105a60c941888ae30a6607f4aa0952691971b0c20088caaa531024a945577817606eaa53c71305ba105c2a242dba48e0b6c4768357064a498491c86fb0e920b841a294930cf20bd4a5393d3061d55d61d28392aa27184ca8954a5864a0dfa476cfb705b60d5c1928c9506224f4c47645198e8a0d5c64a8519035a5292ab9c68f115d)) (q (ReplayFast.packedGroup 6 0x9ec12e8a5709420bf42dd9203246a2a3c3ca87ab0e0a19fc0e4853d057a151c1a68823072e2ea48d48d4c904732248d48b76900339e412e439784f61ccc16687632462128c68988b517290af62d092031cf2461c0eb867f0d962a3c1c0837f0e0a15140b48e7d0527557406b81ba84f7295c12e8b2b1a35097668d819ba98e1e7c57b84a1191e15ac0cd8d190ec60b3439984a31a0e3554280825d0e3a0a4c13d8b5c8527075c52b85a3298e1e7c0cd8d190a02128c12e8af70942323c2b5871d0e660b343b18251013a0af48ea833f176e055c14942bd813a1a4c4248847104a207c4708ff70cd61b842144293991e1a4ca4d81b91986506c200847b0d6a4d046c18d7f0bfa35ea13dc35f249e43bc1ca8bb70982540c8ea419b94ae167412e879f0942531c647869315ee15ac51f8a430b8e0b343b1829316ba094404e88231aaa185439488cb02ae0cfc424884b104a207c400827b1fee066c0ce822d057a1b8440381090f8a0e5c21648cb895a1a4c5228a410ed24b44422853f19860ffc86e87b92446356a149d4c714ae12843cf876306be43bc5db825305250976a63879f15ee0d3c5ae834d0942323c2b58a451482295c38e8733059a1d8c2d190ef176e094c1498d19094614046838d55249e09741ca81570982540c45f4293991e0bf44658d550d4e0a4a465c6930c2241c445a88b31ab6232c3d68cc2a98f295ca5cc573266d46a68ea91a92b012f961668be523a92cae2d0857329721dec59586fb0cfe4cc2a5cc5a10ce619dc99887050a79488ea89886894af1e9452b4e818e82443a608c35f21dd295e6088a57244652e42518e80a973304491187ab0392549c52b52239a362fbc52b4e819cf233f2695c5af29d52c7eab48b1e9823295c6958361182134ae60887ab29d616bc0e44c118f563a040e44befa50e19cc8c34a5797de531c250879f14ae31e45a28adb1a6a094441188bda66a34aa411c56b013a1a4c1cd9071117622f44378823085a1b847fb4a5797de531c38e879f0e660b343b184a514ae15449188c1115ee0d84aa84c11894a1d8c0ac94ff244653d252bc4a509421c743cf8733059a1d8c5918a9f04a252e40ac8a5697df1e7c1358c1109421e7ca9b835f17dd531e250879f0e660b34a6394f1168a0d3c56d54f1aaca0d343b184a50aa248c4aa8834f16ba442ca78556596460d3c54f54c7869a12843cf826b2a6e2fbc608d4c91a692fbe250879f0e660b343b182fd094a1544918955117de0d9cab28c11298e3552ab2cbb722162eaaaa8caf722162bb2a9bd569191d54ae095802301f602f40dc55278e3a461c2d792030d8a559a918c71d2461125e1fb8496a4631844809839b0d3248c2a75c7930f2a1bec339877c9d03129438e85af230e39e491a92030d96565ca7585512a56184c5d78cbb06ce164474054eb89421c7439982cd0ec62ddcaa88c88a9b7168c20786a90aea2caa250c7a50941350e45088a711c24634336833e8943128468dc7ab0391295e45b88471a86212a250c71d29c612842d79235240639e48c387930d961c148d08a572ace128c67e4a578e3a0b3425295971a36184ca75952b1182155452b94db1085346e39982cd15e255b45d744a1a9c61c743cf8733059a1d8c57b8a41148a075ca938d3514b2168ca9b9353234215c468d91910c0e484c16b81570dfe12841a6835f029e0bdc5ae81f504a23554ab288b6aa4f1e7ca71871d0e660b343b184a50aaa2fbc0ac8367176e531466186b52a4e102445188a1114e23848c686110cda53846aa956b116d0a9610182a4aa57128c38e8733059a1d8c37c88e111a620dc45088c52a5632ec5c283672b15565e39982cd0ec6344caa88b94ab2b33f42aa8accab272bdc2aa8d34a5b301d496c55918d9a461aac7c2410709538e39392088f031aa43c053378e4e4cda8f0c4a5094633fa149c35f0525461635191e09963461445b47ad8b3a12b420990e5269617f491d434786be32c2149c29329c607e44458cb1068e1a041e287acab1b02ec880478186c21e02881c40122054abe128834f255d54c6308869911c221aca98556d86ce2fbaab5cb5d069a222aab3c733059a1d8c6978b9b2aa319248515531a0260e6c27e84252a2f11dc30551d5859a4752a78cb551a0e2c8a96bc0e925ad53be1298338a9af55a452854c9aad22d1293cc74724f14a3e86f889f251d522e2818cce9a6f16d469b53a7826a4e9a240c48108b109760fc86a726a60a4c1a3868904ba23c2947d28f0a614f76209859f0a894e263b186c104a622ba78fc76304a21a544574bef82b22fba0cccf1f033206447764f1fa052063478f4bef8ec61c742528beea41f483c3c5449ba3f6165424d53238e361a64311528581760afc36792849217075ca4d4667a31a242c42587bb0956164c3c586670a614bbe324853aa54b535c297528382b21564a64523191a61d4c918527faa62240a93dc15929dd49e61e384faa4b31554a9351fb8d7e16543c54d3d8c0e18248c883f700da126469e91faa47b1afc2cb878aa3131b048c45213a322055430351b1a47a212a8ccc7470d9218ea68dc5712342464430386ff0e26346a8c8c60728da1822142c27d050a1a2a8c4c6bf170943be15f9464a147184c9778842a02718441cd9516860b0c6c1824d418b4a49e269ec6ff234130463538c109a6f) (ReplayFast.packedGroup 6 0xe6c39c86b30d1e28cc517875f0c2232fc20981990f5a43848b386211aae055c62588b311720da416688ff10c643f4469878b0c6a0d0425384a90b32080412a88528b3f0b3c87887270f4635140448d310b4643c4393859f197e0b3c88384a318021e8c6a280891a621bfc8d08c8b080242d68788727011234c416787a31a8a1bfc8d08c8b0e7228c451a91070ebe3c0c38b81d715e615aca9882cd26a2312a2cfc727059e441c25190f118021ce43d18d45011234c43af8f030c221c5c37f84130b3e438c2a291a10a8e055c64581d702de312c1b482cd11c25504a984e7d8ebe0b34884914294a70d5c9a34347946215148b3816902da312c1298bb323320d1c529490589fe3452201c32506f90226167879b01120b3c39387a31a89066632086432522355a044c2cf0f361c5c3938f03059e437420189050e0233cc6008c4b0d661ce49308bb306da0224645840b09120d5c5188a350b5a2bcc91c90a705c21554340826702ae059c017846b18be0f0468a408986ae33cc290841b0aa2075c579857f248e42540448198920b1d7c30890b50f3633cc60084a50d661ce41b482cd11c222c448288b30f16164c68a8d41252239f464550b58f361d7c3088cf31802355c2528739059a190c45890a311662ecc40091648807437416787290e4e43c416d8c4b0806194c6ab87351e06190c3938cf30e021bec2d690712af234540fe859322a242d4460836b113e2ecc3da9165a98a322a201d0f10e4e437416d8c4b19e628c451a9165059e1bec8809175176634541b587370b26483c645840b091216b464a84032af145d636387290dfe1bec2d2934b078e1444959912aa2cb1acc16750dd859e1c9c86e91078f3633ca86ed0dd21e31e6c16750dd859e1d7c78186110e4e32fc34786b50b2a102486e8c4b15e648e42aa824d228a45d286ec7271e06184434784090d6a43744518f1f27122d646088bb2a1bb1c9c92c8af291d745fc8788d1e8d3b443c531464f8c8614ea22ec0e5093111562b4856d1535100e0928406859f3c0c30887270df60b3c6ae8cf32a92311c3478cbf1a8a1ad423f8403151e34c2201c76108124c642c388a310ee22bc22e824d015648e4625825304a22ecc4758b58859f1bec1678403188e115437d8c470c9e1bec62395491e061ea473c918f195e341469f90d30c865464451464f8f52347a22ac7a919c5101e363821508e211ac05c9254880728f451c8cf5059e34cc78186970eba184438087a91a8e075c20188fb11ea22e4412889d08aa32342038c4d24c20d5c1a18345176a0dfc1c09247049a1a0434481572a520cac19682c92a5e330424880d70b0611c222ac39b10021b6c34e4407859e34cc20188f5113a33d42038cc124b22bd2203c2cf1a661ea46a3840311ea43f40eb87010df616b424494c50c162ed457a9511117e300c1928a572af211541bf838326be0d7c11d948f0591100e67a85531e061a5c38b8775080631341a98af488072bd4923920b16b50b3e78186970e2e1bfc86e8cf50f52351c2d191a115ea54fc64682cf24161dd45ad8353220e3132167c39b147628dc34b88fb11ea22e441290fd0c4a2004a8e864f0db63304212842d25a219bc2038403013a055c0b78c4d06a60b3c19f50dd8df62a3a781c72921ba3c0c8b2879b1aa54596781872921ba1bec3d48c471a7144ae31f86392452083c32e5101864a440288ec40f0a89440638086fb2a0143e694f9361219543763d28f02a1734f4c17850a786ae0d12569c55315a53c0e394872719da35447818d1aa0e30c9422a4fad82661f0a781c7270e523544624879f1aa9317e2c9947911a1312637d8c478b5e1e4a622c5af25f12fee5fd827b188530de35a86b7170d30be6748c5e885719243218d5084db09b42154c1d88d630261f683cc920315644804a8788265632354cc47250e30743548a86962f1824303847709fa48ba260d22d09811aa662386a3187e1aa46048c37185e1aac58b868d013a2ea43268c44986f3c0c61b8c4729b6168c2b98b2b1812124c9138a87189230fc60e83af0ad60e6c85c8787214d2406350809d12013c0e3d58c44988f3c0c6234f778ab62c02781c7a51889295e08f83290625295605d9171220212341e648d78b464682416d24308b10ef612f8a56812304a43a585bf0d9e02ec87c81bb1e0620b4108820d1eee4afc52a84f501220ef438982b311ae0c4a7bbc15300f20fb41fb846c905b16fc416916529020f0413182dc9e0702ec36780e301c255f273ec6411001360e012802902e135fe05d85bf082643fc1e09100943f089450f4d7b80fa02b2683c28728c10a560618295235a4fda644c4e708d92f7677481951eed2ea6400839b26712dde7d6884296af19141018f02960312ac2c8914c94cb1c44ab7439f87c20e7a52bc7692a0d290e06393669197031ca34488b86be222a45ac7372479208e3b48bdc8c4b1c8c31248018e4644aa250c5b92a3511ce39194868753447403c804908d90e5e18d8472868f084ca6142bd80de197213dc7a504f6097452b85bb240648d417e87ab03920af41a688010942208c0eb94b1151e1c143ca867f0a8a05b40b4853d0a8e19cc1cb86fb295a1b2c35782cd068e0ea41c98395116a0d9c61691a916ad22d6349876316022ebc5c282510c2611ec881480194ca46a457843979002)))) (q (q (q (ReplayFast.packedGroup 6 0xdac85a445b909609dc1ad8c3904a20ce42018bf128fe42d2201c3371a8a4a24461433795c20cdc6a3882110960d6c61c956908062d246128bf088070d6c61c808306c20b4c192956926520bcc5a492af18f90cde570827710960d6c61c9569169209441a7833706710cfe1b194b2866f09dc425835b18721d8c6a4918f1a7e17042dd86131a0a347c39d81590956235419f871704a24a545a4427786b630e416582cd17e218946a382771a8a0cd6ab4833484ef0d6c61c845b06b630e429282771a8a1e6c85a43358e8a020c1b083252af20bcc885912884ef1494ab48b4906b630e419a83371f72020c1668bf1059620844258361064a0bcc0f382770572100a2bad5691a8914961ad8c39059a2fc43128d470e8a1bbc37a86e9118e212c47e876325122e7c12986b7067a15d46a286910eea1f2c2928d1f11d6463cabc9557195e34fc0fe91491a0915d61ad8c39059a2fc49448b9f0d6e094c3a286f50ec655a45a486950f961f2463e87810aea2b840ac8d1e8f93101420087c88c4b0d6c61c8083059a2fc416588bb0f363514943932906c20c943518c7d05e634e40f3862519c542d631b8d4688070d6c61c88b708062fc27dbc6110ec609447db50718c221a6420087ca8f9323ac657476f86ce475410191d105410d6e3b7835b24c9129e0419327043208f41794245848a07ea1adc76f06b6351425392a91185129e83888fb10521dbc253924716922e7c3e48d47254e463c5f888cf1a7d41c61ad8d4515c2491c85a8b488f930d6c3e4408b8116028a3b7c76f20e2351c290867d1a8a2b842ad83570cfa35149238b4915c20d54253857b212941c629087c920e243769948578a0e322943e44a058d76452228cd18f1a7d129e9308b9f0d6e491c5a492390d020b548388d450d3e294c28c8ae11a3e2fc41aa855b06da351caa58d05094e32bc2e192709407079c93544a785aa1d7420485911602129c3dd86e52435146657082d514a6347c2ad90a702ae48e412683570106491c5a48a051406146419291ed1a8e0bcc68281e711a2228c1be881f057249aa85ad20b19c5337e2048cdea0e319f46a39071173e0db416d8bf0a0e30d6ca4850618d9a462a461c79b1a8d1f263cd8d448ee3021c017476f82de347a31bc763231e352469f85830c2616ec73c85c31a3e3414657840909561aec8308bf106ce0b345cf8b090e2e18dc6a2876f0e3e1dc469c914d1116228cabf8b488c6f1aec1da873b095610243098763252a2d2412890710f92527446183070c6d41c694a8695169141866a485c3195e16ec68f84091cf234142c1918f1a7e1d8c9448b9f04a621cc7dcc6910d1e1a546a28d3922962d22439c6bb076a184c3e490d7118621cc781d34f0a75352690192f9173e0d9c5f84d1b836e02340dd4d03810600f401d82f68917122c9c648e781060b548fa88e685db020c17982ed05f1312616990708e4f1aeca26419b8b0a162c655408381061c9c37d819b188e346a099c61102652d8e2e09168943f09ec5ed465197c209ec6144621808a287a1ccc3990ca21882519d4bf0f2d1c9e5198726962f159ca2b47278e4e31240cd48ff8b5e4802393c72719ca1eac04146398d86156c2049158833718e4393819b146633da476c35114a11eb613d835116211ca61f783ca84bb1d8c681419b81061e943d688ed0c72020c78187290e4e1c5c37f86fb191e1a3c3d58d4903ae235c69a84a5033623fc2808731162e313c12e8c05192a52941928115023e55e41c1835f04762d741288fb927a60b245b18af69f7318e439386ff11ae34d48f38f030d1e4404a628d5b19861ac4a4e4b6380e2037432e851b207e3ee40c38f2a962f49841ab924724720dfc1c086790d120c6c195875b059223bc9ab88b92689066e0eb86390e4e290447680831e061ca438b87010df641c4602819b189e49841ab8bb7248e48e485382e107022d74340826702ce218ca3095431ab6194c5ab93f3040609d483047ad8c72020c78187270e2e1c0420d869907361eb447f8a330f5641c46a48c050b52075c0cd8c4f14a634d4ac9857f080a129458b4a338f4a020a47fc7a51a311eb64768f03100222ec444839b0c72020c39387170a02128c92587ad23fd23b6041864d1e0522be414914e90e30d7ca52486384320cac1bf48538b162ac2418cc4f04ba30123d6c56b15ed19be04e8ba88c7714140e446398f3e020a2cfc35f051d12a612888b6894f48e4853824d02ae451a22dc35315c10b4620286bf2ac60b4445144558a8a17d42a1434796c60da45b5426d8cde09b2185c0dd25c50b3e22a8abd0ade3182100c2532a5104ce1cd86990aba04ca0edc4a50736154426341998ebe1afc20088af1092241c9468338826711e4881408987364ce43124083859e43c439386fb011234c404188ed18961bfc78191070f463514192868f03ae235c1bf838315e6322c1a6835f057215ac1cd8b5904a202747fb881d104222b443788010db610b2041d0f10e4e0b3c3d18d450d663c0c34780891a6228cc51791070ebe184438b86ff0df6300439c859f1a2a167452c8c8b07362bcc2b5819908f61004a8e9103216a21ac43486f7094e12a4456883110e2200431286410c86076c6ab83470cfe18e431d83b303fa116c22c80830f0e1ebc18583090fd604cc08c41999a8a34c468a8a591916) (ReplayFast.packedGroup 6 0x431417582e71b8e39c45f2831f0312064c0cb8dfd1c2e362c755808728511eb686290611d4e19d43d682eb250e371c25e90a7a14e33da3d6d0c520c205048d886850cea473c8e18e7122ea05343d6828f06f24b9c7418e1727d637f41998a8a8f5b43140a091b1239e1eb48e1d0c520c23a9c1ef8037028246c4722804506e60dd472a8e1723da04fc8e147ad8dfa431483081410cea1df473883510f5a2d72905c5ed1d1147b69c98ea6a3cf185430c86fd24120eba8e9d1e71d210f9e8e98e0c87cb47b41f383e51d3547b69648ea68867185430c8432a3cf3a843188e3ca3a738043188e16a3a30f841f38e88a363185c30d9358a35b185c30c83cd0b620f2a8ccc3cb1d09465e742861f1c4946466bb8d81097a358a8c5c6850e22185430d86fd29260d22516c98f145a080c4b951758e221bf417c516f897a371a8b4d0e31c2d459e0b3816b10d9425684a8e4ea2cb1a143888342a2b3185430b872ea2a33a7c2f48ea48f5b2d6c58d87ad1669452e5e58c65191a09ec606435186a2313c1aa8a8a86a30d441a78af6a2930fec888502da05a451e0c381751b5544461248276a213185430d8fb8a20f35dc2108e86852307ec1738290a05b40b46d6510387f609da880c03d0d0a19d414881f701be01e2878c435075543a630b861909d20f3270cce190c3e38e2871d39b1bfd050683090c521c60d8487181410cf61a1430a835f16ba43a472a82bb176e0ac415991290b7a38bc1388d8aa1d30c9438187110dfa0a0418993d305ed438e19287030e22185c30d86fd21d20bcc87881f721c60afc10d8310a1c70504342916f189e39c419292d3272e438a878c3250e221c0c5328310a1d319d4aa650e39d060ccc6fe4a3b8f4a3132420c0b908e10c861a6818927d650446e34141864a4b4c0a0876d05fa1a0c38786150c2e194c8308b091cce3a9c42087a50642385c2ff85f91d5614f42ad8d32864328ec51b8a390c2a354c83086830cea186c09e9371290633d42fe8e8f27920e6c7509373191a03442228321256e08bc71748418eda2f92287c3790c064dca0a0c32502810c7e0be81731ce20dd470b414182821c4430a861b0dfa42d49e9938305ee0bd403b835f03f505063d2832520c21db417e8703218a3a3c7338b0907be050418f85c71082226c28784bd1b8e4f4c64a50c58c2a185c32950c38d621ad465e50b58e061c4418950a78f4a33d284acdb3097a3922394c6170c321ca2830c61720c219343218d58a0c3185430b94bb1aa540f66688c970b223372140c6150c360a047dcc24103f53526715861f1d15351e34186150cea18641f88d45888e0eba69fc0fb27dd347e9d58e449a0b1b1c1e3947699c750241fb849c95c32b840f94caf87f209da61ccc390bde17b48614c7d8f561ea42158d56987340f42f4903697e3020c8fa927c97cb2bd43d28af696931e7c6794b1796922c2658b8b0903e52d265a48b9f8f4607ca5a4c7a126592c5e3d58ae096131ea46ae4ae18392339a529c3f7232d28ce58b854d28ae158466d4a05839207ca475c67328cd23563cf8a3091870fd4a2148bb85ba43a2447c6fb0dfe2082437c743188d210e36287412a4920d68b886392b1916ae2d59202896b124c87f84b48ea312ac46088c7113e224458085df09a91d3e3a7875116111d3e35d83b5111e1d3c584482b85aa294a410c04b009e13ea3e5c16f29a21c1c3898a328f93013ca1d478181ba0394986476f85aa429a38bc34f013a46c41a7924c8def1af43b746678e6e199a377c3eb093119a612382c88cc31a7c1aa87748c834644382871314ad18de0c38f148aeb1e740f9435b8b2612ac333928f0682240c334878a86130d9c166914f23aa0c2415c834d28090ce625594d883e718dc6a283391a3e553c63e86371a8a2b840f9886f06b630e42ba8b4904a20d3c04e8361266e442c2a38d3919c60e6c19b86e10db63fdc8e988008aeb18dc2ba463987d60f3231bcae10672347c1ad8c3906a6230c31b85bb2aa6480c91a8bf1173e34fc8ea830584a6212441488c5060918d60d283828c4b1cec502452581061da434184192a6514663b495390a89116e10a9476885b1cf45f2433986723514290877e884f105405c847488071844ab9433986722d2457088c30d3e0d6c61c835104a207cc3dd81590ab6100c5f89369195e102435a852f0de61bdc9d644038ab60d6c61c815911860d4412888b71092444441488c50b0618dc91a92031a7e0c145cf433991862b842ad835b18720d4c1af876d0a420ce469c8a61111615ec5f88b9f06ce425219cc55b06b630e430886970e3e557c19c8caf1a0a18e48fc8b9e867307cc3dd8b012abe32ba19bc42d0cc2109a13bc6170c2a19620f9c35b18720cdc6a2833901060d445a4879b1a8e09dc2018bf105a60c948628745062207cc0fb918f0435100e1ad8c3904ee2e7c12983371a8a1e6c6a38637118e20ac28c83058d6e210c10186dd054109de1ad8c39066e35143cd8d470c6e0ce41a88b49069a09dc41a82bf04ae443c944837d20c21cac1828bf086730cdc6a2879b1a8e116c5a48525173e095c83081fd080609dc463884b06b630e431b910f231e0ce437d872b1a7e444c334863522a219049888d38880714942018b9e8a4b09dc425835b18721494a77445b84ee212c1ad8c3904a20ce422d8b9f0a4b)) (q (ReplayFast.packedGroup 6 0x1ca469cc2311d1d0f6e30a8617046a194c74740ff8fd603fc113d265236103fe3f580331c72011407f8dd5025e089c1ed87c11a7244047434d3981fe37540748d390fd60fdc1f58e8928063a12880c0d301a2490c7244d399c7203fc6ea87eb0e061c4438486170dfa4404744939123e23a1469c92f2a20338e407f8dd50fd6055488084cb24fa3a342fb8516a20303a4097811b1a730c1c73943db9baa185c30c83d30416456474783db1d0a0f3426588da87b30f4c38187110e12185c37e8e8907b24e44880420b8c2a185c10540ff81fe39ca105d21d279103fe07f820b1762366c27681410f0e06c474644ed8e0619ec3c8420b841639242768caf8dc23a1a276ce390416392433d80ff0e06185430b879102821e1c74684ed0e5f1cbc74744ed90261f5430c92e503623a146cd9313018a002c69c420b8e0619ec10587910281082e71c8813100a1a1438886170c321e1c746837906e6382c7348343026e062411384ed22b24b941058e8e89db3a1c068923084173a14318820b06d21aa207fce390e0619ec92c8e7301fe4182234ce8d1ce61c0c33d8e5681ff03fc09b81a71c1503fe73982fd102600cc30a861b044e32bc74791d124aa03fc0ec8e23007a090c0fd82e7248e39a42348d9b018a030492544698096185c30c8d3f1be20ccc35486311d0a11a427683d0995f4a34739814700960bf40228813195e388c0ec80ff81fe06c46cd4caf8496185430d803d00f232bc1e98e870f820334069924b9aee4adc72442278c2a186c02a8225044e08ac7118e491d1e0a0495b9159249635da946c6150c2e01c4947822b25194a3e05f8071008a185430b87c123a24a3690e8e8ea4b30bf43f59258a4fb132c30b8619099e134c7448c091d0949ae12386170c360874932c30d05fa49669f28dd4a4ab011411587c0a49b01140218e39061a3752925ce6903262014918924386f2382a918c1bf270e0732102cd9b040a35ec976810aa42b48c490a831b03fa1c0c38890c506223a3c30a861717fa2fe63218bf8a3a30f4c8e883db247b43a4742523185fe39ca917c7110dfa0a0417a522d86ee39a290ad21522220fec3ab8e88a447021482952158eaa3a3a905c085014546fe6f89411241546ee14091091cd209ac0c6809ea2cb01f430b8619237e5074743844d08ae0ad47425101a3e23a12102c67b0d0a081440ac2b723da0aca102cd9b1ce62ec403e80c11a721f5c40a800f0c2e186c1108e392202375407483071b76081411482251cb60bac711510181ce025c02591011be20254075803b1b75440673987030cf606b4830ce8d1caf1e5c718c78702812ec630b861b052e0a7c5d84d398c2e186c05691bb052e2ec61108e3896cf030c0678d9694cb1e7c3d18d388c6b1e6c1a8c79f1aa10c866e880f31b650c7e024804d056d050630b861b02822994110831f242a4594342861524724184190830105fe373c5b3863506a20d7c1228bb086a3299430b861b0282088434291652472485419082ff0602373c830804b16ce18d41a88e348c6b38c48b2831f053a18d46ca4b6783ce143c90a91650c2a185c8848b6706ce313c3548c430e3e4fca190ca650c2e1a148b29239242a186c0a08221063e38cc1908e5717632ec49114e578c2e0504532861b04420c7c719868522ca48e490a832120c2143c30a824506be440472b5061a2ca185c30d814114ca088418f8711242a1bf417b90611c660c1c9e98dd2a0c31bf418f871105ee185c30d814114ca088490a916506020bfc9e98dce94cb2994287831f0706075c5844a658a1e0c7c0a0867b0d0a1c4437e91ed057e0adc532910900920ddc17b85bd20c2431470b918b17ca37f40ba8d8aa4530c1c6e94a658cf61a1438886fd14ca0bcc88482b0a447399c17f8e44a42b143c0a09214a4371ea45fa5215980a0504909c7a51805459630a861720c245928f6c6170c3608ec10e4831906238128c5c03b0c36186404680f5005d45963298e8294cf061c6b548ed8c2e186c11f821c86a31bf433a916511da0d441a9834f0efa2d721a8c35123162dba1a8c6fd0e2219d490a8b1b0efa0d42476c71111da2a2c90a8a66a387373c6f086311bad45d633d8685056123b68b288ed0dfa19d43be8af6a2cb050430b86fd063e1c4417991130cf61a149498b67272e0d2415891009bd7379c6e483031bd544065db8b6f06a6299a5b3d293057e2edc528c7a5176920c69bf8e008c434dbc02e85628a1f19d4943432186ce1aa41018b6e863f188486290611ce20c7c28783791c2e0c843888685068605048d88e450dfa19d43be883106a22942418c1410c2e0afc8b287a50f5b20c467b450f8c4243148308e710dfa19d43be831f1caa0cac58487ad0cea1a1414781550e061c3c9b9850f07ee17f42fb91011042484a3d6c6150c3607ec717826f0f591886830831f290605048d8862106ea0dcc862870f0c2a1bf47228e551c2e3a0c747829916ce2eac5c7830726e60e6c6f08b7909ca3ab42ed8ba30bfa48248d08eab176e154c5ce4bb18c2a185c5d88643175545966ac8c0304062ed23d6cb5b0f4a2d72310c67b0d0a0dcc158431f863e0d5c8b2431fa18a418475381412362391433a87ad1d1e4e0c1e983f11d424a1c18f8e2f006a45d4738937306f2385c09f80d106a218828bad0c520c20dcc9b9431fa0c2) (ReplayFast.packedGroup 6 0x382c27a818f1589026674680071b7602640f4941101d9089e949857c83d31c4437e87030e1e089a076c5d31d11026674680ed048a3a2418e80071b761c0c38787110dfa0264290851928b635dc19181e91b350c8e024918a863b132c26681eb81fe3a120f4ce8d0c2e18640f490bf19360f4422b8e8483d33a3422691651156166207fc6170c3218e204cc2451d1203b474680071b761c0c38786150c364f4c2bd81eb1baa0f6427a92931aee010c93e813501fe27845628d01166e226404c87c7044607a40fd8e22848b001c6dd87030e1e1c4437e9411044f1464112d0dd0af507ae21c857881db03b47438e8d000e36ec381870f0e221bf42ec85d11c163a24a0881ea81db001c6dd80ed1c1608949ae8df0844b001c6dd87030e1e1c4437e815703d714640f5420581e249f408c41eb8d0619d498a857b0af2008c949844524b64452076c0071b7603b409cc131026f4f4c6ea40ed9d1a3a1c06880071b76072c40188070fd246bc0768e8927f6046e0038dbb01ce03cc6ea927d273103b67438e8d000e36ec1f180ff24fa03b40798dd481ff142c31d850c81db3a340038dbb007619ec34186170c32132c93e84cd1baa3a1402583d1108221b2057d4dd1cb5001e0768007015e4ec409b8d771c16062c745945b1d0e03fc11340af83ae39cc07f8e49015e396c09c87030e2207ac17e83110626447c08d81a5107237c46cd87d3018a0a749fb41eb826e35dc01c80ff015e041c33d870f0d0a1c4430b861b0c3207ac026811b04420acc04281a5257907ae07f8e49015e396c7398139020e1c4437e8e3922ea0a6417f8ceb16be20e417a8361109e2d943ce8370826f03b4003817b1be2061c09b8e0a82371c0c33d86850e22185c30d81a1033e0acc189822081ff03b400380ff1aee061c0c9922d1c1503fe0578e5b0e0619ec30b861b01fe485471c823b043a39cc85a81a720c103fe07680071c164ec40c48d071cd103b60578e5b020e08cc1178e49245e388a003c0ed1d0e02bc72d8139000e3754074810b0fc603fc40780d307b6392471c90b523d903fe07480431d0e02bc72d81390066185c30c87dd0fc61fa43e383d327920f5c74283cd0996046c17e830311da38e2003c0af020e1c4437e800705ed027e30d861900721dc2003c0ed1d0e07ac01980ff015e396c09c82051b3601043e091a5000e1f8c02581070c2a186c30c803d245e392408580e7001203ac0178df1010e35dc04f826b048a1b7c7474205800e1f8c0578e5b280206ac6f841eb818e03446cd81a51c15001e0768e87101e001c06980c707b639246cd8e39038708ec154915c800f00cc0768e8701fe02bc72d8139000e1f1a088d41b1aed001e0228e39000e02bc72d81070e22185c37e82f70fce0bf488940ff87a60f8c1eb923d1d1103b60768df101d602bc72d813902161f9441f81070e221bf417b80ef0c2e1f9c17e91131c7233ac73940ed81da382c0888d7701fe02bc72d81390e061c440e18d9b033e0c4c7398bb10409070e07681a11c1504460768e0b01c602bc08387110dfa0bdc88c82f481ff03040d08d9a81db02bc72d813901da03240618d771b3600e402481af1a7e3a346ea927d25ad03b60578e5b027203b40e140ef8c2a185c11182371d1e0fe432b40ed815e396c09c81070066357c30786150c2e201440387df107603b4711922f1c9208cc0858323000e1d543e28e8f07a6449a076c8071076201440687df027200cc117811102160c8c18e8007001e03bc07687330e3a1f140f581ef11621a6c4598398815f02bc8ac80ff1d1e1b74724420b8d324cea09dc0df01b235dc6cd820b00fa027a09bc7030cf639cc0d1906081ff03fc921813b015e061c0c58d7728b63a2a07fc13b01fe1f7c1128d770072021c1bc8e0b026e042c07380e910da012c6ea422581fe469411285071b3601f404f826b221211a47114507844a03fc8e88e2306f2382c09b8a9908d309d48f842258192490a0a8c507288904ee0a88e0b01fe46946f8813b1aee05ec11283791c910896065820b27b105466f8813b1aee03fc8d28137277e054410584691cd104ee6f880eb01fe1f7c09d8e0b276204dc085413b86f2392409d822502a303ac07f87df02fa042a09dc151015e037c01c80ff101a04ec0978e891baa0fdc890919d1c72090c71183751cd209bc95c446986e63922057c0af195e3922112c3751cd1082e30a861b04d609c49678e22815f02bc92140b18bea11a2057d1011b3648746bb807d01fe20340588e3907b601141058e87234a00cc09b91bb030e388ca2082250f8a201c3eb80af08f2071290ec3730c36185495b8e23016238e407f880d0fbe39a495c826b20a6021c6f880eb02fa042c09b9242a20303fc3ef804906f2382c09b91010072021443680e7241639a40c4810aa20302c471c80ff101a0f6c8e88e231aee44048f8c3731cd14746024824701fe469430a861b007a07ec95b82e704d635dc734819315324f640978df11a7e3752880c27525710f6e74386150c36034c06380cd1c92366c6bb92b72446388c13592b88163082c743823d22ba02c406980c71c920aa46cd420b87a6082a058c0b123620c346ea812f249a00cc3e387ef24d6089e3708e48816308f48ae82970c2a186c11387ef0fb20f6c72482a91b3635ec0588d77089a114495b8e851c46))) (q (q (ReplayFast.packedGroup 6 0x38546d6815108e2383c17d84531c1a520c70893b909e213343058c9a83ff185430c8087087a495ca1341eb809603ec04f41518c2a18641f884330756384c21a81508237000c08d81e987e24e0a0b2cdad1c2605460ca8d688237068c08d41398c2a18642fa9383285a018c6a3809f01f604de6f086db1bb1047630a86192859046e001810382064e0a088c6150c2e32e43218cb482070fd470b86db1c1d03be00180ed81ea02ba071ceab1bba1d4c058c4d125fd02be9c18075022502666288559194d001e22984571d21000e05880031be2001ca088dba800703b46cd80b100063a2c04c85c7015e17e42fb84e11c163a1c742817901c650e2057c00301da366c0588e8b0132171c30b86191d1a02bc705817901de0fdc081844d08ae4662081c0c32596038e3e980e281df000c0578609013102be05880990c0602ba076c0b100063a2c04c85c7000e36ec024918b1be203b40778dd502063a342fc8e0b026204446bb91070f990446076867500061a0c220941a8207040c00186750d0603b42208049000e36ec8c58df11d16060c088410380063a2c02480071b76462c6f885230cea1a0c07684410e1e150ca0d9107152503be0768e870092001c6dd918b1be202c40018e8b0132171c01d80f3036221b4746807b010a35dc8838183019a02843e8887f28163a141f690e881db02c404c87030cf617dc3cb8e8d02821e1c73940e39006071a058c0031d16001c6dd80ed01de008c07a8df1016205e40c181851c1635dc73480e302c902c674480030e1e001c6dd93d31baa03b408d868301de03d42a18df11d16026438180b11c1617ec74684f50205046e26584d103d502c604c85c70c2e47140678e49282602c2077c0030e1e001c6dd93d301da0f646ea8e891d1602642e38683262a044c7058075272203fc74284d101de37c42a180f102f22b0c9d385510aa62a44a71959481df3a2400180071b764f4c6ea80ed022601d49c880ff1d0a13440a68e5b01de4c5470583d9026a010c74580990b8e0c8c0f48d9b1566247c061815081db000c057860d013102c69be8e8e815f000c33a868308823a2c0038dbb0dfa31fc3bd91dc8007026400180b11c15000e0038dbb01da37c4a088e8900060f8c74393d307b1000e0038dbb01da37c4a0883231b3604e40df809900063a1c2f9945b1d1a35dc8b287d7235e4f4c3104003800e36ec0768df1282204e423b80071b760c8c6cd80c31d120c746ea8639000e36ec1918d9b015e224c08d87e900060462057c0071b7618ec057411b8082185c30d889311321f4c3f487c7023a046411182fd0012087405681ff1c7103b609c8099000e36ec08d85f30be23a1c74483e301a2081431d8e5b026e001c6dd82eb2796388c07682e91cd103b604c85c702ee47148bb80ed1a7118ee7448e8707c602642e380071b761d5c28693d31baa18e607686db1d1d081604c85c7112d046e0038dbb27a63a3408d8139037e375410287f3113618867468dd524fa3a2404c85c70c2a185c30583d90a1a1d5c3a9872f1cb5046e09c80990b8e001c6dd85fd27f63a1c08d80d1235504e600381391b751726381870f0096013c27b4399809249ca159c3f70a2d07a60038dbb0322063c7348d7706be18820b2c35f222903b630b861909961344a158e8481330594705809903e6001c6dd93850bda172204cc1651c1603b404c82b31d0a16d428a8e890c760e6404c80ed0a6a37c40038dbb27a637542688ab3198e05d42f581e91aee3a1c2e6c4390b010e6674480071b7600ec341870f0c36186474585430bc2273487f42b382ca382c0768099235a13841f783eb1d123a3c74385eb06e105962e680ed0732148404c86170c3216e40d481a3034e16d41e88d9b1be239cc6ea8e85010203c41598e69066605943fc87fb0fda1f64a0194391d12501c74342b3813239cc0d48d9b028219ec34283771c920acc3d0829d03922e2a1ccc5cd0731183e3d181408b9b03b42dd809881db13b407645c99d120fdc9eb43718c2a185c9d040ed8732050407687a103922ada076c399028203b40038dbb06e21e842e48df128223a240038dbb0cea1bf43be875705d2396a2e4c1c90e221bf40ac90f318351666079886c86e30dc4076854702761532283d1bd236511a630a8617152d0f6ea7e911487332e7c0a043718af63a2a18ec00727a636ea0f4d293037e07a46bb9387044b10e4a3741e9800e36ec0ba91be81db03b41128e8a81db03b40f48a06848b15942b38c7683d303b4519413b8cea4db2076c6750a8e4db204cc6830e1e3a3404c8e8b0a7a03b46f88523027635dc0c185cd15a104ee74680991d1603b46f885230d061c3c29e80071b7600ec38186750c2e186c30c813b009202142de941b005e4a4c22080f31baa49f40f484fb07d64e720f4ccf91586159c67e413b800e36ec9e981bd01db1a0c38780990a7a3a340038dbb0e0619ec07a832301da35dc9b780870096013c41081711baa11d48b6927d2372277a076c0071b760c8c04b80ed0d0619d404c84491b363a2c746867b1d0e11c488385cb08a63142076c0071b760c8c6cd80c101323a2c74680ed01c603947058e490b9e063c8b287d50fa64694401813b038a04f472d40ed81da0fdc34186750132025c224849e81db02647458e8d000e36ec381870f1d120c742e4935d27a6) (ReplayFast.packedGroup 6 0x4e0c1f88617089a0bec30c8615285a4df475084511d310f5e3cf893287570da40a04205889a163c3c241399af2115c6c4407d800e01f400181e90006185430c942d015619ec34184cf08de3a6430a8617027101f600380ab000619ec34186150c2e0ecc03e811d03d211bc75081399556190c55441118c2a186425d83af1d3a106c21e94411af9025618691b080fb001c23b8683076619ec055846f00fa000c30a8619285a185c55586151552190c70b407d80fa1a0c1d9867b015611dc2378007000602540888139040a0eac341870f289e16bc2e543ab954604e4341870f289e069c2e285f901dd0816381870f034e520c27b4139a9063aa41d987030e1e3a8c27884cd1545044606d87030cf610f454680a925262abc08885f50f2e05043cc8aac8223120c55340958006001c03e8683076619ec055847708de0254a4181a30e061c3c278819f063a2a8a04ac00307661a0c33d80ab08ee11bc48c803f012a04e438180ab0e1e1bf448c8711007e1c248f786150c320ebca418aa10836069c2788aa302221404556413987661c0c38786150c32520c07984f715460c7407785f5075e2a84553841b09fe044696d8d8081df3a8c2688ddc8103128c263407d87660f5c0038003010201f42a38683076619ec055847708de000c30a86750c2e18645548aab01de111c1d58a8d07ea10843218d8a81df000c34183b30cf602ac23b846f01de185c555861515521864a168dfd0c8a2ab2077c683076619ec055846f00061c0c3878a9503d64a4c55780ef023a13dc5508aa30abe0c74553813909a24df475340efa906000a03ec6830cf602ac23b846f1bc601f448c936f290636b470884bb154101f62a380c708ee1a0c30a86750c32111c6b483ab00fa108405083f30fa2384443f85dd090902663b98e068103178c34183b30cf602ac23b846f0102151c387868302ae150c04c8aaf23ce2a9a04cc557154902061eb80c70cad001e00180ef000e020408d81028103378c055867b0d06185430c8d69205a060c0c094831c26381c7088433099e0ba4707846f1c1a50b470284511c2e1d64088400781de02ac001867b0d06185430c8099086a520c21984cf08de0f643ce85d127060ebca1693d30102171c2fa831d000e0812040c3d309da050404086211af2060473540818836050431080811afa060473640818102031c22891350fb621fc3d184848c430ba49c78b9e8ba3000c0558435099e0f643ce8683086619ec237803f0e061c3c38887090dfa1cbc31085f50ba247bc03193828c43000c21994830f9a05ec6c08d7d0c4236223e6c0030866520c6df8dc51b82188622886208ba31dc421a843329060ddc0d387710c2a185c1ba865327664e3c0bd81f31b0235f42e88d888f3b133ca4187030e1e13c40d384f68ee31dc40be817b1ae51dc66b181811b691cbe6bc817b1b79133e30a83e887b3000c21a84331bea02ac33d868308de37cc22883d9099e4e0a310c4cd0ba20812267cdf30d06000c219867b08de37d4a418df7007e1c0c38787110e121bf403191ef099e069c2788dfb099a0812267c5d1034e37ea1eccdf3290637dc381870f0c2a185c30c942d27a637f427b8dc909a2038e64e8643193d02c6387870309ee3a540718ea2813302ac001867b0d06185c08d809905f643342df84708133000c077811b01320f64748409981de026400186150c324f14a41870f0d06150c08d867b015611bc267870302a2106c05880c707ae069c27b85cb0b8e121443e887b0fda1f4ca1c91351bee372400494028b971c0c33d87910b890266001811b099e185430c809929064f1439785cb0836054400145cb8e1e1c0c27887110dfa1464341867b015611bc2e58e911d26188486d8a428b97172c74d8e9d099a148c64c45cb818e50e43ed887f1486502c2e58ea28e5f1c3c38184f10d0619ec055846f1bee37cc6fa8df9099a172c3028c9a8caf517ca1c463b800618e630a8619278902666fd8e9702363a7c1eb80c70e221bf4381870f0a321a0c33d80ab08de133c30a861929064f147528ea90bba18843ed887f090a106c04c4621818e4b2a04ccea91d3e3a942ee86050131133e08d8617089a0bec0038617089a0bec26780b18236520c05890c51d4102c674d87531d221c0c38781a71bb213dc05844cf8c2e113417d845107b337cc0a8843d1d2a06140bf8e6b1b7a052c9c183f51d32044c01180a30dbe392a0a8c6150c320eba08dc6150c320fc487840ef8156000c33d86830c2e03bc08d815107b2021ca0c847105f6001c38183d903d61c3c30b80030cf61a0c0558087283211c417d84fb03fe2a54949803f099e185c00182fb29060c72307cea91d2a134c6ee44cf8cf61a0c05584710e1e14f438189bd1932328c2ad8dc31d523a746ee88db0fde459c3ec87971cfe303c465845386d605021ecc00307b210d66a3938287c70504381870f0c2e0bec27d91b9236a1e121ecc0ab000619ec3418617086611c417d83d9000f001c74f84511d2d0f6600194830c2e0bec387870309e2067c18e82050e0619ec3cb860e840b000c2a38c9b23ce081218ec31d1bbd08163428711194608141a9834d0686303a18ec31d099a133c6eb431d9d26134c6ed42058c2a185c64e8c9f19461a5c38f877511f622e498e4151823603bc05580030e0619ec341870f0c2e)) (q (ReplayFast.packedGroup 6 0x186c1488e1a80b30114000805900aa088c0048003015e10cc00386150c364f046e3805b03f60b9c1358e71031201fca178d8a80b701540038003239e1c2471791b1052e08b417e830d1caa37840e193e51b4e1fbc14a87d91bfa35ec0ff8d8a808b00040048003015e10cc00386150c324f14175814d07d2473c97391b1061a011402d93c11b1603b4310405b85d6473c8d8830d00aa088c118811b1ad605446e68de50bd605d48e240459d4e08c47144001800602bc21980011d361b6c7534001800602bc2198007037e243c00186150c32040c00180af0866001c11980af000610cc1f28009045612ec0008045000e04fc18d805b0c76047405087c1234a131c0888dbd29ba37ca088c433022205340f441119b7e36ac228844f1b1a06bc6e2405b815e000c21983e5001208ac25d8045000e04fc30a861900661f14403805b278a028600184330451016e0038187039900060228007027e0c6c0018433007e185430c9383075e018c03a843d25d204743e0805b234a21fc2428e911afa131c0888df5030e0284a2080011b3e134469f8dd8898f05d4a0f411d806600d4018811d1ac501160228095272908ce05f864325d20214a13422b800618541f48007000602bc2198ea101a24f0409f83e51d32011c03f8d8b006203b48e0407f800618e40574009800602bc30a861900fe002411593c51b1508ae00180af00fe002421986150c320ebc21e82298db635f203fc7030d0a1c4430a86750c2e186c111807f046a08dc118822b1c8e387471981fb050248bc9e9912480ff088c30b861b1cce08cc114822f1caa3914717821d245e4f4c85a40098012001c3978003015e10cc1f2807f01da001c0648031000618541f484c71d3103b60038003030e05d46e380ed1bf9131e02391c080ff02bc03f800700064df40ba8433270601d40f4c6db022336fc9738df480ff001c0c3937c8013001c3978003015e10cc1f28615278207a49da807f1cc200241f48e92801308dc0038187019200c4001804725f61f3c01887c10fbe185430c83af08360284004810a80ff001c00180af08664f040f493b5030e4edc06480310e061cbc1f2803f0e1e185c2f58e5f0eb208dc03f84bb1d22011c97d87c10f9e1f7c26384ff02224e0c6cf806300ee34fc2ee84f723a63442263d2eb035a376225dc4cf000501fe0038187000602bc21980c927da01fc2678e9080ff01fc01886150c324bec3e78103014107a600380c900621cbc00180af0866185430c9383075e0fa403a841b25ce4fb403f817501421f3c0f492fb1d2617ac74841e9823608dc9f440af800607a405741518c2e186c17591cf1c4a0874268830d1b9904766b582eb1ae102be00186150c3219d405786831a89046e11b82311cbe0bac71340af800e000c38886150c361bf408d80af01a2033c3218e9d1c9a021495b80a31cda064408e82f9023616f494981c31d3a1a0c38786150c2e0c8c2a183e923a61f4a057c0070006046c9c086150c2e1e741f280af02a2106c9c183e900c6131c3238ea71d563a8474c8dc709762aec3ea85d1076a07ac2428dfd10fa1f8498547d5897622549fe80e7013e37f23e9caf11576154c56a47d195722b4c5754647a6fa131e00180af270601c4031861507d21e7408d8007007e4dc426386470f9b37e40b98dc28c8f05e40c58daa898f1f1c9f1870f07ca4e0438186150c2e07ac2b184f7272a4a4c3e681c5098e15b46878d1313de191c32294448f9b1f1c9d7818b01dd1f1e751818b1b8107166658ccc815f1f1c97380af000e0ba40e286578fa605e40bb8e6e838b1e749e180af05d6000c08d879d000e4e049be81c48b33012c2cc41c58006046c1f28007007e186c30c8ea70f9a04fc02580f3038a00bc0428da6815f000c08d879d07ca001c9c0803f0c2a185c30d86190e5e02bc3e8937d009603cc6fe802f010a369c32b81c5052e4adc72a95611a3d02be003800302361e740578179098d02be003879d0006046c6fe8df51bf206446f686df1bd2028c01180ae8fa737e40c88dec8fa34f0c9be87cd800e000c30b8de10c42471426590cc8f8f36dc001479d823a000a3c2c0cf019235ba022c047008a38ea077c0ef1d291dce3d28ce48e5f04fc09e8e60838b010400380030c2e195c0e28297100620243e992cb089a0bec38487c7006a389ca1c8e248e13088c8ae91ce8caf54849fb464381a24f9a310cdfd1d4237842e894fa8bbb1c0c38886170c364fc22e8cea727ea3a622e5ce3324523962210cacb19f62f7c61381591bd50fd697f864927510f8eaca856d0aa62b0a081c41b075d01f638787110dfa041468382f8800f001c001807d03d2040a125c24b225901f600183f508424314a41807d0cf61c0c341870f0e22185437e83e9034a06840d4879109f60c7428c846b25be0f8c8a88a048843000c1fa842129061c0c33d86830e1e185430c91e70bea1e5c0a0811d075e0fa48d084f10b951086a41870f0d06513c33a86fd0ef60474381867b0d061c3c03e81a9034a1e5c21084fb0282172e23583d88abf1b6c9b944c79d3a1b6c75544478c3618640248085005e1c3c38881a50342041221ac79b17e50dc61b881f288431c0c3878617219a069427a43f583d2000a1ecc6150c2e18d43cd91931d4a3ab43a986431aad01f66d386db1b3d001e003807d0006) (ReplayFast.packedGroup 6 0x2bc0818d950476025403c8d9902860e5c6c641038002187c08140af8072000c30d80090c2a4adc0618d93001a02842268d9d0002016c6d3861f091a02bc04a8d9502070ee4430880d27f102be06180031b420004004805b1b4e186c30a92b71b26187c6cc83710eb2070457440a1889a030c6ce80010012016c6d3861f0e061c3c30a8d8f01420fdc2468da109ee134468081c1158d02860618d8f00020e1c004805b1b4e187c02b80bf0c2a185c0508da1272213441db8d0b13ca218431888571b2a0e848f6823b097a42d403c814d1b1902860618d8f0002187c0048055017e185430b807f1b2a0ee43188865142620648ca92dd1b3101fe02691ed232a42d2022c05300ae0112006c0010012016c06180031b4e186c30a92b71b26187c05f804f01fe0fac07684611b4a01fc2ed800c80ff030c004800300b60fac8748da11b4e000402c84bd27a6363202cc6150c2e30ba006c039037e1c0c33d870f0c2a363c27a9195216a36648f68d9506062fb40da930725c5000e001800b88c603b2001c6750012002c68386fd28b61e0c000804926de1c3c34181af0a7a07ac0ab8039010a21b407381c300b6186c30a92b70186014c381861709f60034226800300b201fc6d48dc51b5e36c46de861f0c62134c685405980b2377203fc05300ae000430a84bf031604343ee87e310be216403f8cd519da155c1d1407f80020e548cb83b91c31000e6f080031b8e4dc474c84d325ad00360048085017e02f415f94608017012401c808510da00240e1805b0c36185495b8051017e1c0c388800d00fe02f414b834b015e03b405081b1001648047168e311c41028607380010d061c3c30b8dc91b9a373c6eb91c3279e07641c393130d52150c050881281db185c30c82b480170004057861f010a02fc03f80bd0012012401c886d03861c0c38787110c2a185c37e85990362049c28c920101fe0504076800b1b8a36c40818dbc8017021438180bf017a48040a080010c3e012401c886d01ce070c0054103a33618c469240ed81464f1a005c05300aa185408587dd0fc61fd440793f903de379c721800b2336057a057c009010a02fc03f80bd001a016c3818de11d0606c49008e311d5901fe0248039010a21b4073800900b6186c30a92b70e0619ec226846708c601fc05787971c623a0a057c61b0012185495b844d08ce118c05781c300021c0c33d86850e22185c6f38de51be60ee40ec863110ca1e5c8b58def0d5220640a0836b262502be05d861b0012185495b805b010a012401c886d01ce1134233846300fe1c4437e87030e1e14640df867b0d0a1e5c0db916b0282049405787871ce902be0248039010a21b407380090386186c30a92b700a202bc3c38e36815f00041c386170c620ee43548861014238841b5836916c1028600080370c2a185c0ec861f0f5e056c692407f8e221bf4381870f0a3200240e18051000200dc34286150c2e390c7168dfb1d2e3ab40ec83870c3e18c41dc8d2510c21ebc8b5815b187d016e1fc9110801b00240428049007221b430d8615256e039c9e7805b0386014c02b80bf0002003405e844d08ce118c03f8e431c760e1c2698045808a046203fc70f0e22045408280e70012014c05f807f2732045c18e8303287a091c73284d31cb901fe00480570fde1fa442a880300fe05e40508e970b9e071a050c11500020e1c1db83b909a60c7475683f7222101fe0008dfb282e37ca006c61b0012185495b8085009200e443680e70e1e1c4408a8105279e016c0e18055052e01fc3f8800d1032379c6f280a1287d01fe07380090386012402980bf2732045c26580ff00fe0c1c1818e751cb2500c123814d14a639ea03fc0e71c6e38ec18094031c6638fc123943c801b05e40048297010a028c024803910da039c0e1861b0c2a4adc02b805500021fc43f587e910321fdc42b880300fe028471b8e350666071c0b0815d0a961524006839c8143186c30a92b70072015405f83070606388472c81d9048e45640a6820700f23a0c1f586311ce901fe4288819014201fc710943f1c6d028671a943f1c3d01fe199836e80b700240e1805300aa02fc7158e4103b2016405e82971cfe0c1c40b811680b3045402980570002113423384630c1e3a5408c8387008b1fbc42a83b68013033c0688b670f0a39340428009279e3942004c0cf16ce1e140688e4d0012012401c808510da039c029800100b212fc6d9936f1bd20114226846708c6394c72585cf0a46134c9608118808b033c0688e4d0002016425b8e4f07ee1e145b3804900b602fc0048039010a21b407380451ca617dc24e4059819e1e145b3804900b6034402c8e4c80b7062c0bc8db326de37a202cc5470012012401c808510da039c341870f008a394c0d785bd252601642a18ab480b32afc33d854d230e1e6c0a040458b9e071c40187e92732132c26980ff1c9500260248039010a21b41908dd103d637a40b98009008a4c2c3ef8805038d01166e881eb0e221bf4381870f036214640248039010a21b4190810700020e5425f90951ca210e42fe8227255900266e881b10bb6394a001cdfd1b4e06bc75640018006520c00186150c3250b400180af0c2a18649e28000800f185430d93bb256e473a000c007008a000402c82310012088c11a805b26fa4ef41408a671b5d016e34286150cea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28606680030e0619ec70785f91d3e1e5c0a087871ced003600083950d0619d4050844500190286381870f0c0617dc6c8800b09f5003628880010e0619ec30a86750dfa383c72685f90bfe44443cb877b1d4200340a04085801203340018001072a1c0c341870f0c2a19d437e808509ee13d42d385a5028203b439484451c1e3a842fa877b0019021600480cb0182000c00080850142038c07580b71b9617ec300831d015e3772075c0010c2e38446d08e4f0bf6180402d81c3063a3a8c963842318d1038e00083950e0619ec3418675089212242bb86010be615c4701879700b60f640a040b78b8e032c060800300a6015c00086150c2e02dc6c88e031c1a016c0e1838709a20f9c1dd8c691a16217c1cd88930a1502de00087030cf617ec300831d0f2e05040578ea90f0e39fa050c0850012032c06080cd0006383c6ec8e911b3e393474d81c309a20282057c423096e315a050ce3d0d061c3c342871103424f3473b916b1bea11541838bb914da05645ed40858012033400180ff03ae383a03dc60300f500366438634801300246bc80031ad2003427081a91ac2031c6be807b81fe00461f59390801b3624381867b1cae35d2004cd650e061c3c1d980091ac603a4006858309f60044269858300020e1c1d980031ad21c0c33d870f0e221bf402281391ac20684028c7970a3208140a0401189a6160c6b180e900020e1c1d980031ad20e54022844f027235f46b086030c0206848c88d8525c2359a006c0031ad2362400681a91ac100366c480091aca00340018d69018a35bc6b1805303460ddc6b3877125ad00360638d7d1b12000c6b485fb099613446c08153056500266b280031ad2052c00484cb09a613446c48d810bf200346b080c7056635f2004c001070e35940048d7d018e35841918d6701e200446c4844f008900460638d61001b000c0d48d688013000c6b48001070e35940298057001235840628d6f00b6362c0068d890346359c07881190fde21541dd86311ada47b41bc90b4801b016c6c58d6107661c0c33d86830e1e185430b858308ae13ec23a80e28013000c6b48001070e0ecc6b287030cf61c3c38886fd0646359c0788045089a06a46c484fb0a32002430082050f2e0502004c001072a1a0c33a84491b0a4f6c2918d81096e3312001c05700020324061800900064ba46b0805b0386362c6b6800b1af20e1c318800d1aca01ec6b380f1002201441dd9305273101460058d790996134c2688d891b0217dc1fb931a8023000c064800d1aca015c97480c31ac200240e18d6d00b6362c0058d790c6200440008387009202fc38886fd1ac601442688d8107ee465491782f680f700040058d79070e0c8c0d78d631b12134c028d43511b50036064800300124ba402d8d8b018635840e18d6d001635e43188011009234fc00640118002185430b803d00222842006c003019200240618d61038635b4974805b1b16002c6bc86310d0a1c4430b8d67001a35cc1a486a9066635d2008c61f1ad50036006803b0b32000c0648009018635840e18d6d25d2016c6c5800b1af218c400082811ad6187c381867b0d0a1c4430a86171aea45ac35481b1016e1e5c2298ba4801b03240018d670012030c6b081c31ada4ba402d8d8b001635e4318804900021c0c33d86850e22185430b800d050235ac30f8011142221b46ba916b0d5206c4092879707562fda008c003019200240618d61038635b46b581d900024ba402d8d8b1ac603ac0b9800b1af218c41c3805100ae00dc03d80110f62219c3fd81b107720eec0af85911b1100366b38d6302e6070c6b6805b1b161a143888d73069200346ba861706661aa431880b901da35e2006c1c31ada016c6c580490c2e35d419989130d5221b4318812701fe35e2001c00901a2014c00086150c2e186c01c92b70006190c9058e27009202140e1886d1c7a039c006861f1d4202bc0868df5021616640508dbf1cee1f9441f913719d606c472f9141276d043630d8615256e389c95c826b28c1042e06880031bb2002432181c31c7a482c73687030d0a1c446fa834902ee39dc18c8307066629a2057c0d10006002432181c31c7a012401c808510da039c90580531016203c3f180a11bb2025473b40a180720282006c0d10c36002430a92b70006389c32181c31c7a012401c808510da039c90580531cee0034405880f0fc602546ec80a183d616649e3810b1b7d02560298307261d00360ec805503da09ac82940038c36002430a92b70186000402d80031b4e364c30f800d1b3a02840578da1022201348f682fd022e02546cc810d0eb232d41da81291a19045e6d08d9d037e00046c793091b1a4dbc0d941118186000c0578da1001a3674000800900b6369c30d8615256e364c30f86171b2a18c46a5805b0ea6369a086cda11b4e185430b8d9902071d646a540af8186000c0068d9d0002002402d8da70c36185495b8d930c3e00e405f861707ee02bc6c7807f1b2a18c45099195216a36641818bf6815f0fdc05080010186000c0068d9d070e002402d8da70c36185495b8d930c3e00e405f804b029201e411d8d95015e216c1cf841b093102be40893f88143030c001800d0012186c30a92b71b2600e433d868308ea028427280390006186c0048615256e030c6c9800d0142012c2268d9d00b6369c05f87110dfa) (ReplayFast.packedGroup 6 0x186c37e835f00a64adc179405380164a4c02984b906be01140068009017e003c33a8685051e1c4437e82f52836052c0fb94630bba45d424380d480ab28cc2a68a0680a74a4c00685cd00110116006800b0012014c94980450c021732022c00b0012014c94980390d0a19d41ba8379051e0bac223804480a70034004946f087204ec004800d28de10e42de800b06f2011625c800f9ca203146d1400d80160024006800f00a600e4223400f801a1c4437e861b0012185400792b705ed003e006800b001200e42238044801b002c00480bf0e221bf4007800d0046445452f80090016003c00680f5017e008c88a90f5252619d43418001072a029422087030e1e1c4430a86170c364adc0fb80450bba0c5402a84550bfe17d427a8653271e10842af92c51d350156381870f0e221bf42bd81a90a31003638886150c361bf40068045256e0ddc179400f80160024007800d00a70de4022d3d51b2e031c726400f85d6002c00480bf0d0a008c1ba837911d1002e00480030c2a186c0058de301e2003c001800b008a002405f870f0e22015400e8023020a445402d805707f2092c0018009008a002c6f180f100aa1c3c3888105017e008c88a805b1bfe007402b807d1c0209ac0298831261e202c95c4057800600041ca916900ad01f61fc823f225a177202dc023279e384c145809880af000c004870f0d06008c9e785431c26185402b856d0ab6335202bce130eda18543e8405580aa0022005c009000600041ca86150c2e186c02b8e0f0016027c006804d009e36440628e03256e016c8b483e71425002e00180571c1e002430a861b01ea002c6c880c51c064adc03e400b8002000c00480571c1e516c70980f51b5a12fc38780e7017e4b8c20d804500a61c0c341800b035e383470a853d09f60f54269855b198901f6000945b1c2636b425f83950c2a341c02d8e0722d2065c55c40578012000c30a861b00f9011600480030c2a186c02280571c1e01f606380d31b22380c0068323256e01f202bc009017e01142b19293000600041ca87110c2a1bf4a2d8e1300ae03d46d684bf19da2afc0cb8e07051645a48ac82f680af000c30b809f001a018c026804f145236441f380c52222380a022c009008a015600681b280a311840764045808a000c6f18009017e00041ca86830e1e1a1438886750046041488a93cf2526384c2a1805500ae0fdc02891692222167a02bc0011c22004425b80ff199e134470640558006008c9e78e13017e44549498001051607dc703943d030a384425b8abe80a318545758d290a9e148c69d85f71c2901160018de301e2002430a861b001f383c06380d31b22380c2de92b704d6000c6ff81c31c024ae440580951c11003601c861b0c320e62004c0090196003403f8085002203fc0078e4b1ba2032c72784d100020e1c0608d970006380c381867b0e1e1c4437e8055064637a407881a9008a01447294055819603046cb80031c0600041ca8db3212a2acc0bd81a11bd1003e00180af001e0bf48f683791b9638041838e08801f02bc00480c10006003c0e183791b21003e057808500b601fc00880ff0006014c02b8055000202dc1bc8e111c020f9c706838709a20eeca1b8865001e082205bc0af00060de46e540af810a016c03f801101fe003400480c10006185c85a91ed015e03ac05b8ddb1bc2374c8e180e281d7381430b8e111c2e0f9c071c75917f902de85a91ed00b6004407f8617271e2ff45ef92c709a20c740d48d9c815f42d48f6805b002203fc07580af22124e3c0f980b706060c0471b40b7a526185430b8c7d1bc102be30a8617015e376c6f091c301c6040a057c0b7015d03ae85a91ed0b9502de00083950c2a0c0c71d8e451c3213443ac8d0c80231c0c387801109ed02be73083031c7d028638886fd05ed021603f800d0012032c06080cd0006383c6ec8d9f1c9a070c71e83791cbe42d41818e5f1d3619d437e837709da1df40a087570aea300203fc00901960334001807f1c1e39341bc80a107da0024066807f019639340608d9f038638f46ec86151cbe42d418191111d4202143aa8bf881430024066807f0006383c0658e4d06f2452400480cb019a39340608d9f0386474c042c009019a032c72680c11b3e070c71e8dd900020e543418675088a185c72f90b506062f1404d8a7280ff003405f83f7093a01fc00480cb0182365c005808502a60fdc00687030e1e119c27d851680ff02140a9800d0012030405f80010c2a19d430b86fd00b601fc0058d8f1b4e0de485a8d9923da365418180a10f9209046c9861f17da0ddc3be8c7c8143000430a803d0142260203fc37900fe016c85a91ed015e02dc6d38d9d0c623652057c7111a0501fe02d83f70e2201fc1bc80af1a0602da071c001072a187c70c93750606373205bc04907ee1c0c38791a3260213ec23392fc815f42d400086150c2e363c6d38d951b320c0c4c28bf71306187c8d182411b2501fe00086150c2e070c03f8da7007a2844050c61f1b2502161fb80090196030400180bf00020e5430a86171b22380c024800b00b6070c70083e7010a465401e91691421021670b8dcb0c2e381485a83030eaa2ff2006c00901960304066800300020e5434186750c2e021400680a10c0603fc2fe85f71b9636447018e0d1c26385402d81c309a6108c1f3844918d1)) (q (ReplayFast.packedGroup 6 0x52d2002c139023a0284009800513460b344c6400580260b2c681808323ea0dcc0348005002e028410c803f0c3a047401c803d00d6463c32c8019059a255c4ce811b0d5219141018b57208609c482c4019814201944c4401380ca0064009831b014200fc09c8005147225a44c483671066463c5114019823a02da009c0a1002600fc38f8697023a04e4002803b007a0bc41a680191346255c4ba899d02161dd447d88c5291a463c354410b823a244c009856d1329006601e803b05e20d7c1a680a1002600fc38f86970032042c441891102221e944ea4111802615b413d893082170014009810b0142004c1b387a5131102de4ce80658f4a004a01fc0650026020c01e803f00d201ac3d28a170c5a463c32d4065802604e405b4013823a01940098111136a00144b789a104a602844c5814323aa212440f815112a6056c7fb893482b7004c032815112a6001415d896e8287004c4d08065007200f41a6828d12a60d3c49a4065807e050c002806500d20b220a9c24f069e3fdc3df91d48287493c0a14111810604440a1c013000a25bc0a182b90576254c0a8c35f2191050e0098a1b00d201ac32e8013000a25bc35b81391482005c034811d0142268410c898b04a60d9ca7391d9144d04fe7a99077053e4162085c7a512d1004e009808306c247d438380d58efa19cc3c840af830e05cc76a406784a61bda00cc00504a6094449e4013827228e400987ab1415004e0578013027201a4033806500d6287449394e3135a197450b800512ca00e406a82c91296006415d809d1422192478740d5827201a4033806500d602bc50e86ab252a0d8c37d92a327bd004e057800500ce0194034806b002625a4486865d01aa538c4ac40d5800a04e44b88b2b12c22574326868f007600fc7fd8ba9073605ec7d74013aad2004c498813914722cac4fc89d50aaa01a403580af0cba0014032803d007e0b244a782bb01aa26c42bb813f20f2187c82240d5807200fc06a40138272004c0a194e30216276a0a1c0131235042e08583631a55042e00989a90026251434c867d002618441278151132a1adc1a7814c8027004c09c8939015e00ec01c803f00d201ac32e864d2652050c7d78f2503260d8484d4013815e0014032803b007201a4035956929c619741648013073619344a0891505760d847ca8f0f032641ca009c0652ad2001403482c900d602bc32e94e31656019c01f80130a36056c085815313b9004e00280650026005c01f8069085e169c05e923504361934835907b05363d5a0adc4a502b6245449085512a15056e03580670a36056c28089ab128e1a3c326866e82b701a403580af0cba00fc32690b682a7140485b41518272276c59589c8829b1d843384019815e001400b801900d64cfc3628741246a169c1e4912a828704e44db839b13b504fe01d80391e1e3e540ca907c827300143cf896902721e6c46a4139aad2020c3cf836101420474994894f23ea26244ce89b105960db46168930826f14e40b8411d807600f4041835721d9046e1af8357127d038e39c80e2822f129424d4111807a00fc352862e81c7094473e40998d4245f2002c0990f36001204cc0050132235204fc7391cf9026604c8111265226c204cc005022e027c08d80e307360264088894f131249841b0899d06d204741a78930823b00fc84840e3822e046c04f80af142e4984071411b8222275204fc361013d045e51881118f3e0012086c0430f65042e32689f2820b09cc82341038be21e5a078d0172076187c81740ed9f023bcc7f440eb8ada197a06ac39b013a3c1a002d261000a028406a40159d863de40ba8f68800b4984033801900d64a2400289d5132a25ec3b182cd2b22147c4e591f9240616ec4e3918f0b06170c4e4850313a20f344dd84ab076a1d3c8544005800a0054ac881f2802b0014ac881c8800b4a24033806b0b8e147c002801501d603c413d897701da3a044c140ed8b16128c28280ec81e3128c28292891322162c8c7899b01db1c9c3d380e281d703ac8fc899681d74a2413d80ea802b170c9014005a51226240338065002a0064034806b2406443c8c78743000a288c1e6812b13d613fc2e189c3076a41b47e98307215103ae8fc897c81c7038c13d8999015e2682071c981015e262a06ac98d13b628e413d89a281971c8c8ff40bf879613ea05bc7a5147102be392918481430b4c1928d0281330d8c04c409f81060b4c8fa409984ae1aac9ef4095809a0124344867f056d021606b957080ff03641f58463093101f604180f680b7281455b40578e7a428a022c4770c09003634c90ce8017160488e857a80134314006800b001201146ec80c71b1e16f49498de100a7185430b8c7d06e1011600680030016372c004804508724ad49498580808b002c6ee80031b96003e33a86fd00a50036001800b1b96002405f86830e1e00348628de1001e01ec2fd86010c06004418e853d1bba0f8c0e2400f8016431409b400d80020e5434186750dfa4a4c67880a90aee1102005c6830e1e19d437e800b001a0114007807b0bf633c430086030a7a0c74862870f0e0613dc9c78ccd07c602c2029c77b0971003e004800d00a651bc21c85bd00ae003c05f91150cf610ec02ac6750dfa1dec02a40578012014c05f91150046011400586150c364adc98a80a080a7011400487110c2a) (ReplayFast.packedGroup 6 0x9ec560455785a629d4169879f14ed153e25592171601153606e86688a97020c30b874926550b9604182e488df1a0c33d846e8a9301cc5e1454388f62402145c159051514fe16191da8a670d9c616448b9ed63f8c0c38eda84db0e6c459881b10d2200419b826d0dbe528a01ac0350915078e0f1821c8a4f2b142c98ad08a4b0d9c1b58bca8917122c58d45238576019a28bcc2b0b0a30d21d4d48f075114360bd81751ef5142e06b80788a0f346c0b84503813a1a54128840529fe056445188a7104a207c8c684291fee1b5c0f4407d859a01f227bc72321d6533a276c6b70d6a1ac45c044e983420e0213ac48f091a01e2137c6770ce601240278474820b4134082826f04ea3c32082c1051df912a615d8152890b1214776902103263dea242c4a903121212272c7230c45135e3df88b689a70e6c45188a1104a2214950819303b5134613a861f05d9133e0388077059112ee25d86e10dba404225dcff90db63ff225ac34f09750c7e33c8673063d122e57d836d160900d624584b4806300dc01a80311df513262648c3d17ea0d9c5d144c989922da41b68bba89930dac1b48b5e898f5034a078170898705c426b44bb84a21a840a644b596220d9c581448b86d60da457c42ed85da122c5aa44af86c25292254c6371f39124616b81fa89171e7c5a842f3895a0bca243d12901410bb62438afd23f22ce4176848b0b762d02245c48715fa122cac88b4689170bb424585c31649122e2438afd16a2140c8878741169e11fc1ea4487890e2c2c17685830b5e17042dd85c3168e2ce45a08b250916463c5a7448b8e7e080c1da87510c49121e3a287910d962c948c78b4f05da2d442d78e79151e2d1c59c8b4108fe140c1ea42ed85da4be458542ed96a20bb458a827b1661001620b800485db52645a987a516a1090e176808300e6090c07b81fe868b07ec195958e85c70b8c0b38344890b3dec0c68ec489033e747cb82ff1f11119e3d58bf488c71d84a5e4461829a1bd4a7a445580ea494a229c1570951084641a868906420844a404427842e109a146c24704860a3209ac42d040e0b5c10c403d826a14348e4803c889f184c1da88cc888f094478f884906790a461ab82908867228c453918d03d110b61698206884f1b1ca3b83c301760adc131825f05ba00bc092929e88430df4120820686830b340ac8340880f54547c740138aa610240098f8f0cc651ea1fcca5721f602e416e43e58e921b1ca928d05078e04a410a8427066213ea0eac1d3039e01e20cec0e526d60e9c24e40a7814e02a40119296811307440ea8078810303741644033811228bc01989e91cf20f92019c19d07f227044e98089145e101c51b8033110e2204462889d0c4a434c4fb85a12406259c10192f9130d00ce390803700660202203c0890f3628ba040c0810ada24ba1fcc089145e0f941f4c6cb230d0f963cd8a3681130224a7189ae81130224a5c89f681134cd450a8031006a02244e9419d944206743cf8a2a833b28840ce89f507ca289459587ab13fd06760ce89cf0aaa24aa0cec92b07ca28940ce83e929321aa21f4c3e5144a0d3cab4894c833b0f9451283e9139e1c8c50786a3033a2394354419d8dd21b9c018803302b206749c587fc87d300c401983e9033a1ffc44289cf094a547a1f4c15702b21dbc35443978d5a1da4207857125760e5a1f2c7a514410f5639d83b50d76164420484ab10ea11621e6c507048a3482002c0050a490f2600287c88777001445d43b9800a12d2048c00501210ede0028d7e875f001420343a9800a0ea21d5c0051a6d0e8e002935085bb001416e43a1800a43fa1cfc005294d0e7600294c2873300143144397800a53da1c3c00522a50dc6002849086df001429f435b800a4b521a5c00526e10d1e00291b6866b001495f4331800a47aa161c00505850b1e00282c6864300148b14315800a23c217cc005224100be002802e80f3001403c42f78d8209c217ac34706da0dac5de42f38ece539215ac4b3095a0f42159c74316c50a5e2d68a54839b020c0e6429583921dca148c2d517e10a3e3cd8b4885171cdc1ad42738d3254b2136c66304d909c639b8c5e84031d8410042598e1600fa12bc4770abd09162a7824484971c7493642358816122a0edc72303b5022634c808884670d9c216403b810600ea00cc3ed003102161548084845b16e4543422b8e8a3252114c2d30669089e25788de84471acc61b420d81064942104c0832491081e04182f2840b020c17c41ff81060bd20f7c2c1041a0aba0f6c695292d07ae391901283d31d8ca7041d984ae52da0e6c2d3295d072e0419492838f19fc29941c58ec209620e1c6b123b1070635a84808363020c56e41618ec21b420afcc8700010576349951c82b700141fd8249234505463cd8a0882871d1ca9241398f52291208ec05f009e012c03186fb0dfe0cc208dc6730cee11ba08cc6fb0dfe13da088c4d113ad042e7ea84511fad02de3da933d1001028604182f680fb129439c86b306d2528437c9341120646343c585270681005e00b8af31a6215646454017802e15bc2ab8ad680df01c4037865a80d702ec367922480d304f42ed81ca80cb4d4ca0d403f829e01f2015c027005605c201ec135023100ee1ae90ec8073132437384c2803313a49b1802b0799005e54d855b18e9004e3908553241a))) (q (q (ReplayFast.packedGroup 6 0x2b04545827b14ed108e0008423083a35f240ccd31102f1e7c69a4815829e556a21fc3f3087d0d1e34183471089204e024804f08d920460a087a30fe5203e1b087f487830f040174801901e200423f8c54876f16fc1db47ff84fe0b2221ac4350ffe1fc23bcc7791a39119e2338c02901f120c40047ff89920d9c1b687fe873b0e74411480d83e6072462d480b95621e7c556439f88320e7a404c05b100f1eac3efc7a315e91f160bd84ba819303243e243b7a39611b214ac29503e502662b5809884430edc870421f843e08823edc5af0fb513de3b0953c826f154427b4093812604da087c12f021d036e06d87de88df11bc3f647b18cf61ec2066c35f01991036206957484b31c1412c47cb8b761f2a113c411044d0b463af82d0900b482424c43ab81060eaa400ccb308f632023ffc7a9189d10d63ff87a308691ffe90d8c048ffb06eca5880fb005d1fc63f88ba10f362e8a3fdc79f149d032e25280ca8fe31e8c3f847f9a46e0e2427d47f78df655623face79162d1d66a048ce30eb11fce0f9879f15c11fc63d48bb68fdf11b48eb87ed8d0619ec23847eb8b7e11b2271c4e309d606ea3f3ceb1032a3cba2c4c7e70b1e16245be47e7973a161c5c347e586020bfc7e2415185363c0209cc151027228323f1c2f50fc631341b38c028fc70bd45da43d787ae24ea2eed4ab0bba16542c98ca08bbb32a42cb8cfa8aaf186430b86830cf63072158c6730cf20ac2293c2dd2a7504f609e8ae50bba2b3a09ec5270bba155a098c13d02623f32110d32704420b5c103434b84821242076c34b1c2d033e07680cf0fc63b4c0ca8f628fc7060c0bf8ebc8fc34be402147dfa73e4c5238fc3fb22191bde38f90410dee3e123eec3f708b91e0e3c1920325f214543ce83e903ae55740a4952a8fb7311c3ca870725351efe2fe84948e4f1c9c7b687bf1fc91c9e39387bf02ea3b1a393c7271ef910fe1fb843e8fb30d6c10247d5843a4a2410d47d38fa619ba3e2c7c51f8d1f4e06181870c091f4636d86e120e51dce3b990268f9f1e9455f46d1a31e4a2436847838b5e14520f0c1e1043102be0578fe08b0319bc25d878302e616023e0c40910e5033e47180ed02f2063c75d40c5819e0312307c6470c1e2fca36fcfdd0dc21b7c3e040c98dc203223e4c17702e63e8a30ec61d1dca063c80a461d82ea05e479640c381861b7430e47c58dba3f62307c7ab0c1d19a6031805f0a39181633486dd0c091ebe3238af30f562b8a36fc6df0f5e3df23d9c28721cd1b7e3d987c08b0319a436f860481db160407647c1a01e3ecc0b990368f67062c0bc8f6c8f0712ec337878302e61b747da4257a6e6095c36e8e4c8f073fe47c88173203119be88d866e8ee73c740c38fa483c7444c0f180a08e3f1c7c7dd81871e591be637c87b3031e062c75f47518ee61d423b8c7710f823dca057c783015e05d475f47c1830e3b923dfc173030e3b72384c7091e691ece78581871f25110633a86830881112633a86830891124624881fe8b730b8417185b88923124417847b18d0a20521e6c5350af9091612283cd0ade156c63847af82fe3f92021c0f31a11010602180408b3f01dc2cf479d80e201b428d478587f6196c2cfc0730a350a260a4862284ff0a2413f458191c63dbc0ba8ec8802b167c00a85812a8e3d8a3c1c0af1ec91dcea658f1b030e3e8a3b8c17302ea3b323b6d02d1ad2451c6b181731acd092612480d089c33b440c38f6088df138423746f9a0361be47ba475993b202923aacf9f02e640123a8d0251f0a064c77b474f8ece04042dd8d1c8e873e1477b817b1fd91cbe9d2937a8e530fb41e7472782f63bba38fc18b031e3b32384c18703163ae237cc1951dcd1bde0ca8ef68dd318443098d4e8daf1acc86146ad8d5a42b2368c6cd24311ab684383011fb119c67e5907f060e416a22bd04b213e187c84c442b80520882118d0391e86115c81840478856534c6a64041808e0102117c231045e08dc828462b86020c1c82e40cf819e19c2069d2350d9a18ac90c40c58ce2034c0624231a09208c484646a38d62512a34ec48308fe269a0fbd32703ee218a34bc64717661eac5d041518f460542285d3a103e507de16b820481a3012428540cd83ee0cac17840c98db63f22063c241048e0bc2061cf0f0db63c22060c0c3018203340638eb081833bbc0608f428187032406880c31d6d07c60f880a0847308e40504671a59a3d047a7466fa0321b6c80e46699f2a1b6c7c846638482091c050465987f61472321c643146a1e7c52246478f4a1ea40f946438f361e9451e439d85ae0b641ad839d072518ee3649524818b03147a14639804604aa31bc1e322260812020c0411e6d18a60d1945c8c4703ec095462185320a74798461d8dc23ca2307c1f30f523002302c6e11f6917ae3a282d3062117762c6858515b5176e2c4858f0b9f1e7c6544421865610822e6c6750d06111207ac0f51a39172e2e387a3161116e6931802e8b3f00540c688dc8b330d8c877458182fa060475e40159dd600522bac27b1541155e2c48ac281ab1c1c380836101a90fbe1f782d515121c1c2ba8a83188e155a2bac3ef05aa1eac54445578f3e2a2a1f7c55705a61c1c2ba42fb8ca60fbc17d931e8aeb311c2ba83670d3a311c13d87ab156d15d653a87ab14e1157e53187ab14b9155e2ab836915ea) (ReplayFast.packedGroup 6 0x56220c6cb9b170a25b40568bae806722540428033031a1e94613418d988a16bc91a959106a6075c3d28b931a2206345ef4033912a021401980bd2b2216bc91a84ed03ae48d4354873b0c261d743c186910c0e151c0e083b50f4a30c42c88191160107063d28c128067225404281c10b5e075c8c38c470d5e1b1436692f90e5600ca0c6c0672b0608ca019c7830c0e1e942a3869106a61d74019820111ea14343ba86e504aa324c15280ad031a2e62152cd2d175a094c449425597ce2f3c0568bfc84030d4c44e90fd040247545cc8f77170508065f38f77179d070644a8085017b16bc0eb9187188e02f433f86cd25f21c143ce82a90a8906361298367054a475205ec5af03ae461c62386070c1619fc36692f90e0a15c42a2816d28aa06ec96c8622810b0214445866d010b021444a818d056a356c6618a3f189e1cec1da80ad1a6a168c6ae864925de231c462889111de33dc19484a30e3a140426c875b03ae045418d81b7037602f41c140ad876a1aec39d861309561644204828b1146228443b88c5111a117c22c81c10a76135426d86d908fa192ca35820109ee1f5c12a80ac856b2254042818d14761a4436b875d11660e3c1e786130e760ed43d288b10bba156c15a438f91660f3c309873b0f4a33d42b684a30a1a0e3c47d82cd1806209446292ef0c9e189467a8d5303fa15b4530957916b61c143dc88d719190f3e3d28d58871f1d74390856d24be143215acf770323224ca2388a2831b1e6c45d80850f361b5c0c6919311960f3c1da879f032234c20c6c895010a1e6c46583cf076a165c2d1875f03ae1e7c15a818d213a0e3c600835f16b209442278c8b11ae15c432043cf8f3e355a0c8c4090516228c43b88c51e0506362d182b5206606440bb818d031243048068f271f6205a4a2d93fb0c150e3e1da85970e6e0da445a89071206511c86f9142856b1ca41e8838f079e0ad41f8860a810b0214336888b9a321e9468b466d8f36152e3cf8d148a6f1e7c66643b98f3e31aa042c08511290a2e2c88338842f168c91f41cd859a1cfc1a988f5039a43f48ea8b9c810b021417e8217065222ec17e81d70f3e0b341b48cbf051622d42cb8d311206168c86f902b184a2d641af9097031a06240c88f211f5642cc0218571283606ea10bc79b14761e6c3ae873f05fa0b341a988b30d221e9467a87210ada128c3ba865f11f623e447a87e3104a238487e86110cda354c45b888b2a222d6c3dc8c8c839b23d444e88f90eba12ac2ad927a815f1ee45ad408583ae185c45c808311a630146618c4f148a1d241699579064a295c10a8217176e094c46a8d350ed2168c2a580f70772073429b8b5d03720aec0328085015d235635a876302b210242c883391146229c201918d1aaa07a45308b5c91a722ec39b81d71196165c3cf8c010e9255e419294a503fa085c1c1835f176620fc15c86551db123363cf8c0091971e7c65f48bb8f3e312a45cc1d70f3628ec3d28c0319ea1d241698c952af20c942b6850d27a6085c0e6838311f602845ad86550572207c50148b38f4a3302458c7a51a65226e10088d281d733740758b9c912b016c14ac7f3052a19f444a4897880a118a44ac7f32abe22c444a81f30392306a44ac7f3112e22ac459889503e6072445c8ce10392056425592030b06226c64848b9839205642558ce11172164444dc409113522e65e6958916fd22ce4558897052a1fcc0f981c9183616ec90181c929660d345c58bd723523382458c1f30392331a455c7f304520a5244dc531238e4bba44ac89503e5226625587310b220ed48a6854f114623143a9853a912f463c3f948958392334a075c36701d5224e204914516010c66a6083189103074c16443a382de4d541d142cb83ce0b2c083820490ff1d8c6a1433982b20ce243ec4ab250507361af81cc90f70b4c18c461d8c3a410243ac87502ee05f47c248759ee606247f647c9a0121f24812443f887e4c6a3e6c7cd1c2514361a986910e421dd2245ce151b8a061c6c441738916143477681731d890aa6144955c82eb12ec33781750185035e308872301c502f604680d703560aa405e4873853a0a7c82b486d8cf603fc23a48679e223e5c0bd8ffe90cb348c0ac8c3c8f8b18143e280c28c43188478245cd80020e542e6450590ca14144824865a91633ca036c07500da12720efc1df1f711346856904f21263c7426890a490c70b4c0ff4085810a55e2430d3d3036d217e1b781fe85530aa4187434b8696217c1aa83531625217e5a5834f1875216e1b682f690b30c94abd842c86972b8c7ac8a4c8427084ca40431785060d2a06fc0df062e51ba42bccdd0d471e7c66c43ef87de07fa18bd245062d145e611851689ff13fc351485581be4b8a15ec07105790b7616e934887e30fc41f583928f5b08f40f043298f5a3572193c329064e01e2428c369161d213e3cf8c8a8bdb17b475141eb894607aa420cc390bc6179c2ef9034907f2ecc1b58c4a9047208c57a439d810612b41ce483b976e469c62741f185ae07c2270c4e11f811c263848f4490731e7c56b4835990202745a6483190623e0c77a817b1fd51886310815182a20a6414e8eb282a3054475a46218c4205ec419c83305320a7479d48339e7e0a6c7f946218c423e2c14d8f32906320c47b881751d9520c60c381731dc51fbe64487ee9047)) (q (ReplayFast.packedGroup 6 0x5ceab48b1c829b0dac129814d0d2605cc35185cf0f3e177467d81990e6e22d425186e50dea49fa0b9c159080a15640199488829b047c0a681590f3e15541b5825305ee101c650414d8f3e31d208fc79f18c103ae0ac8460817302e42ac856b171102e65b9855516e102ae2d1857303ae34f2042c559029a00ce37282008033225401983e9010a006445d8c4e81371cdc2c9920e8033225400c83e90065019668a8651199d00660428033112a006403281d70652026c35994c5109e2d2405d85ad015615fc40c815929fe101494288a3114e51bc8c6821103d22142055d4c50652026c246848f08ee1b3c05d85ad0ed2104c116886d07660e2405c874d11ee0a5c05284b323c653144278b49017616b4abb834127a6051c03991db06fe196c15c82e5010618b41a8804707363c8c05590ba817308b41e1804f12160e8412f821281570da43c48bff0c66068204dc0bb0b5a45c42508411082a075c4858d830ff901960198019112a00fe15281ee8033225401980850032122401f81d103ae0ca40de82530912213c1c7848d0b5a190c3cf8c01059a14cc5ac835f0156355c032809b070a0ae488681c324d23542055c1d708261da424485ad0c2e1b1c032809b070a0b141429325040e04d431f836f05ae0f0c0b6831a81370a34034c32d04e901960eb885500c900fe01988950032122404281d1112a075c44a80330b5a00fc32082aa807f22540198019091a123c2d694b1064e0e0c1bf8215221a12243d98521010a11342fe803f056a0dac68c8d5d191e33dc0b98501211e3cac845903f0b36026c454880300d100fe246848f0b5a52c4193837f042a0d340328157056a094c19e8849105200fc36094de807f094c246848f0b5a52c4193838305720a8415181fd01560c3c87d93d304ea090416980a08033021400c803f10320e3c1948159037a2d24360855504e2152a01fc89503ae225401980850b5a182c2cf80190c1215fc01f811f240e03ac22583f301725212075c895003200cc2d680eb10e216f208fc59f07da30249ff94a881d706ec0dc81252a0902e6a5480eb1b06086a01fc5ad10261b1c2d681d1260e481c11a820e803322540198085023e075c05c874d071e1da42d692410c16155c3ce8785007e00643b986db1e450066a0d92e3003102e62d686c726b6204c209861708d602d41df821728360f0c05c831b00520e3c3b4860b0b3e4d7c9fd8155090a1ffc1c142178ae24d4c1cb85630885047e44a81d7112a00cc042811f239905ce6ae86491ab5047e2d6811f02e6085c2d686090b5a047c3c2859f0f3a155c27e854704fe4b4403281b904b2506c16e8787106109fe3c2859f0f3a13f40ab92e3282209fc16e879f107d0b7668c8d5d191e33dc25191fd0fa6355493482c884ff121415a87d3069a167c3ce855708261da415c82c904fe1abc129833d109220a48a782a303fa02aca5483ed08d9047e20988130d8e1d24915935b08d6047c0aa80b907860b7418d438fa33e20ea0d0cbc90d261b8a00cc46d003206d20b9c5ad0bfe150424981a1181211b2032c1b9036e4f4c0328172868306ec31181b886370e8418a42118376010c8ef420f877e0c9c10741d183a208443cf8bb68423094c10881d1102e05643cf8d191ab6323c35b86930956184c2ac88968423084415ac1bd176d08460e88253042a205c3cf8d19180a20ec1a0884b0f760564333887d191d074668a8d5d1766005c698883f02b20bda042c89500660fa404241cd98ae09ec5e040eb823e07440db40858f36084444a803314760d4c0428be319a215b428688f521fa47545cb92851216114c59f408586a6075c2d68085298a4a14485957702ae188c0a380eb039a1e948ed82b916b6094426b8ff6839b0d4c6328b230ada14341288cb081d70d4c5ec8bcb162215b428691db04a2027447d82b9103e528a042c35324260214075855b056a2e3c39081cd0a190ad6348855b059a0d4c12983671106197c38c8cf4810b075c15a924101090ad63d28bb50ade0d4c1b3865f19e902160428b7885531cb45ef421184221e6c51d42a58e920a92108c033112a0aa43d285ad03ae07bc3cd835319ea2ed42b6850d04a623ec40f8325294a0d7c1c18b5b099e0ae42a48ff70a363234244860a83df16b40eb94b101761b3c10881ef21f609d49ad42a9912a085401942118b5a075ca58890b2aee00ac07d8210841f02d405c874907860efc1fc8527041e01e210ac7490b5a075ca5882d32af2325452b8215041e09d40928321075d0a9631d842684ab1e7c693424b8c22224a119c1d72949080637986eb0dea21fc29741c1873641c4444824a837b1e7c5d94191991a319413d8bca831b330464b827b17a504563cf8c92817b1e64650408598ca14949908bca808b1e7c5c14033912a02142d78033017a06346148c1518661ad43c184ab0b2210240228b6d11fe48d439586a918960ed497788c1118e227c43c88910a62117c26d8157015604540de40458812164435a85af246a31143548bbf076a080c31288c1118e227c43c8b0108b2151c022418d817a56442d79235188a063468a8cfd172a344c0c88be0831b13b40c681c1040208cc39892ef1182232444f90df0f7a20dc1458be904060c22119cd2f17fe0564145884d117d08065178d31015a355a0e0ccbf195632ec5e8819182b2) (ReplayFast.packedGroup 6 0x125442041b188122c042a788a30bd24cca0cccc4b16b22ecc60085231aad06461a78251013a1a84770414d8b8e2c5ca4c87ab1899026e0d3809a81575334055818f02f23b5a055c0ab1fbd02f605e8f9b203e061c78940bd97ba062c0c78ec08157060c774409b834a11c202bc89500ae01140eb928b0b5a075ca58835705c648e41338265005e1a2434286810cf20b5412d876f24c21dac253809b0e9a0824121838d072206c42359275091a196a04dd4b1078618fc31e847508d61c1405a945107264bdc1bd832d22f1015e44a804500ae16bc9384057808a498402b809b008a225405e8cc3029a151c2ac80ab191d053668c84090ec22c044518825176e1b0c52282d503ae48e41ab825b06b20e0412686790d12099c132842105c62d742a682c9080600bc3dc80e51aaa4a0464740bd817a14842a380ab0f3e005a055c2d503ae48e41ab825b084202ac1c040bda31214848c9814d19462e5416a81d704b64a2c59e8be10d2a0db405e414d89561cdc465849b056a0db40eb928b119902f612784090ec202f437686f321b247ea05ec4090ec2453424d88a30dd6435202bc04524c2026c022889500ae0b542ad81d724720d5c3b7825b25160d641c0808f02ae0cb41a08583029a32945cb8b3f081244ec05e414d8ab612ac29587bb11fa06440cc8b03029a2ed20ccc0bd0f4a2d6a0c8cb291982053638c8660817b10242ad87610d3e19840a686e71146453202bc2d50ab61d840eb92390ede096c945824d02ae066402b80bd0812337c45187bb11fa24248fd879903222e4a0ccc55b0ec212ac39b879911a2228c3dd88fd1212066420486bf23f6064457f869f0cc21b94231419186da064458641999706216c5e741918d3e053633086e521a9026e0228895029a498404d8d3517360b540eb923906ae1dbc12d928b06b2099c1c08be9065a414c1b692e70909053602288950f3620ac4fd82d503ae48e41ab92610ede096c94583590cf21a24133826508420b8c1c08b4517d60cb43d6802f20a60d54095814d013a31e41b88445074a072a0a6cecf1e2902ae3c082c88137168c1d140578e720aa2022c0452abe006201fc24f0de2015a00cc0ab008a006444a8191007e026c615403f815600fc0a641918b5a075c908409b981a52e461a8c210aaa12ac626850123fa4cd4621403f912a0064022809b0d9e02ec2d6876503ae242c01f957706821ec414480fb028e181c1bf85730ef1026e44a8019008a02ac2d681d7242252e40de879f1862313460f8c0b0fc61acc04d40ab808a557c022801901562252075c2511fee206c44e90fd11e5038e20284b5069e00ca055c0e30b5a075c90880ab01d655a40cc827b032202e40de8b108173155405c4191837a06420ccc55516b602e464640eb8aaa16b40eb921102b21accab480eb11a209c43cf88a3114e0da41b5918d033210140f48aff007e2c320cccb75007e2f1a075c55501d609ec0de8b0701722f02075c555167602e463540e3815616b40eb921102b21d8c071956918ca4b7c59a887d080a0d3c128809d114610cc33281ec81c70564359879f01c603ac2c98ccc81d716b40eb921101d645546308b330152361c25a40e3a50a0d942a392df171a0dac13840ab8156038ca5c81bd143e33ea071c0ab094652e499a81bd2ad2045412a86110e461e7c5a18be7069e038a08acd3304f62faa075c79d243d02aea5c8856808b006444a8bef008a006444a80eb182e30ac61084a3015630d42c88555229a228c41294e32ad230340cc8b1a81d7225400c8045022a538c075814d8f3e309a075c5930f3e304c60f8c0b01d61554355929506c60b443928c40822b011444a80190f3e02ac61840eb984e302c0a68b18810b1e7c6184045803222545f78019112a01140558115038216641b09329037a02140dc80eb04f6478423d8be317d62c442c88900838306340dec1d7095d06e681e8cdd19a22cd4632814d8956150a08ac0ab008a1acc3b192870b324cdc1b09329266a1a342a39465057204540a681b9069e09440b983b90f3e31d41258c8283730bb439181b9080211ec1cd8273041621a4326889d1686177419c8b3a83731e7c590414d829a0d3c0dc85030b9d06e63cf8c52829b1e7c5934115822a053429b41998ad61ee20b9c56b03323fda0a6c6b30d460564204828b08661e7c59940b9869e140a042c6b51a66345c5ad8159081210cc1454045a9c602ac0428045170e2e5c5bc8bb5173a2e3c23d92c30b221c7428089012442431c58195451755011605c814d02e606e4a7f88a3104a011423d82730f3e2e9c39281bd0f722bfc1a69298837b06e4a7f80450f3e228c412847b04e62e9c3928503252a2bfa0dcc79f173105ce3cf8b8c829b1e7c5ba40858446094c0a68085069a03ac349834f069a1d8c88594c90ab205cca7f84d3034355a41764173992e33441258cee81d708cc0c8408584a61d8c0eb81730d260214075856b195a33fc69981c1117906668ab87b8810b325c66e840102b202120b9c4af03210536111814d069e05cc349834f069a0dac129910b033206840ac94e90dca07120d0c56b0d260dac2e7840108f606843cf88b519f506861b58907120620949c490df08521bd40c0911683330dac0cc8159080a1564a4482f70c2233220ccd569165905ce0b9836b163e05642aa82f70771)))) (q (q (q (ReplayFast.packedGroup 6 0x1e6c30b86150ca6000414780470321001e0038071017e1c4437e870f0be21c0ca0885190b9a19ec08181410c2a19d430b8653041e0d842bf40bf80e2001c05f81b8841f1df40e382098f36011a0e3c5cd00023a846c5841f03171e6c42740bf8cf6452438181030be217fc0a080bf26fa3ab43c38e82817f122c3c38db880e3001c2f885ff00e2504443040718412001c2f887030e1e185c30c81c7029e4f4c1af85bd07b61fb403880bf0f39060e3cd8635051e0e6c42740dd8f320502003c50f03ae001a040c12700ad00263cd879f15e5001e06e8081041e185430d860b000e062c0dc92b70181001e04087110c2a186c0dc92b7040e0204107936f0012182c0c18001006e185c30d90c504264df470b8de122ee0c949ac800684271a14388834901d5083e04082098e22185430d81b903674adc1024081810203762e681b2810319ec34281c705d24f4c0dc920b050e037485a83db23da01cc15b8080838f1c440dc828106e602820dcc6150c2e194c12b41b38c16168c2bf4199833200020c7c0010c2a063a0d7ceab0bc23a9a0d6cab326f217420cec19d1c22177c709419d8bce17b20ccc4b7097e37020cac13b18b106468b78ea6831f24a448e839b122d062e2d48042830700041ee83df1d3505e67548e9d0bb2384a098d41b08dd043e2e3805682031f1c70840f1a7c208246b481811bc503ae2e385a9008903961a780ea81bf018c02e849e8147007405140cf8c62279a060c325085902f60f989fd0c8a2802055c06300c209da018c36100621c0c33d8791162d028e02f8112806300c42e0828c806300c40d48031051a463c1ba837706ae0d841af834d0106069c14a85c30456063c05582ef014602f43669365055e47a4a4f80c10c1e31f42f486ac8183183c63e90b121160c047ed40bda31e033a055c22b052a463c067910f0da20abc38382388147463c97e80bc811f1d14898408b96b6323462681911a6501b6958810e80630d84018804181ea2c5a018c06d05d20e0c020803106c20d7c041828d231e39e42e18295011616f406e81b300864a24ab885ea811702ac21f817918721ea40ce936b008e1872020c361162e39e42dd85c3052a063c0dc403180da0ba4045835706c20d7c0d7828d006216ec2e082951b0604042e183832866463c21f884101ca071c97e87d525e100c60368357051a16ec2e08d83005606b41af808b0202170c0d782ef05d20d8404183cd048a0a548c7849507a203044208041102a053c981851d006219643ea83d30c5a028c119808e8147028c2f185e70aca159c0788c84814708bc051901f1f5a3f02051c1310bde1f0c842408f842617bc814406d81160d5c1b0835f011e16f414685bb0b82170c14a81010366062c0ca837301ba028c011806d0af6060c420406d8106067403680df02550656146808f06be0d842e08357052a0d342de8383231e0cac19280bd8f521b4405e418b8afa02a4a37818a820317042dd8767010652542b188d902021e34218818b85160a5206fc2d3090e17aa047c361052e023a067c7a9017b1eac0cc408f81160d5c1b080cf035e06b48ef818b051a16ec2e08d83052a023c1b994210df20a7434b408f8456477c1b080bd0c1e1e0c180819509c1022e33c86870d02023c045826906be023c92286810d0e19e428480df0116083c21e826501060e0c173862f057a160207ec0830e0e0b4c07e426586c250ca107c35f011e1a04343867901be022c36f86790d021a1c1af808f01be49140458357041e5024132408f811e0d8414bc28d01eb16ec2bd408f8d021a1c33c835706c20d7c14685bb0b82170c14a829706e6023c94e87910e0e0a8402180f503650a8604180cf0cc602846c181fb0f0606e40ce8840852f0a341ab835f041e033c134c2e90705083e2dd86810d0e19e40419453035e06b43a78d8304561d04134820f07050a361b08b168517441442041c781ca11940e3849485134ef46b48e07032636b2142c319062505969bb81648427084c855418b8e12062c3f3427f909e323a0c7c80f0f05060e92e851523f20b220bcc1790eae177c0f9417982f23b7c0c78fe682f305e40c18ef084e3448c1e542438486219a133c7d1213e1b7483742018b7205ac01741d18402074208ac1151869099642087f282030404a82421781b21bba0bfc21702fe06140cb8f6684bf1e7c5cf4235846a19c47e7830320bd086e147879b1196300415a8d3106da1ce408b41879f3e3c5c0c3902283d3086c0f487f684b72d0c15d8b9884b3181446d80c884ab1e943cf8328849b1dc43a1424b8a3e13ca121c2430302064c7b342439d8205f476b42358ce20c0417f8fc2846718ac3f28fcc8317063c0c58eae84430d1c1de8220842b1cb439c8214845b3d747c383071f31080614c82008447204c1e0846c84371bec37f84f4842f42047cd817d2005085639a8bfc84273c740c79026842304a40dd4171a96204a43a5817082ef05dc10841719a3605c20c6c18d182d05c66c18335024e05c2108c7552045083e9ac82ae84134f847034201853a3d1a0bbc20102ee06247b642019fca05f47be41ef90ea1f220f6c2e11b0507a692e83c882ff42047ff817f1f2d074677f8f4c82f7401c7d0817b1e31071614a87db008907062eb85e9211106f61f59448832b177c2f38ef1032a3dfa0dcc5c70afa) (ReplayFast.packedGroup 6 0x600080fc82ab0004179414f80020eea0a0c00128a504ee00091728263000415340f7800203da096c00109b90436000868a8207000438a40138f36004a066c0ab0202122429085c70199004e0558101091217cc2e38103091214842e3805701fe063412a8cf5189a300c1a98159059a004a081c521019b033402b41018a4215fa057c421059101a61958068815702ac00480ab015d03363b7808306ae239c899924702ce07b40b580cc81e70d5c3b7924705c20b8c07940ff82e2543a066c0cd0662072c33c840d05f60e62079c0cd03960e9411340f18f4a2ab2077c79f153503b6396873914e903a66ab83b51a29038e0ac80e281cf0d4c1aa8b1881bb171c2d48056804f009c01684170629036e1ab820c819f1e9464640b181622b5a066c2e1040102f6625834f16b102c62c98aca815f171c8ad8056815716bc305407b95120da453a4007857e0d7c0668637000d01c62c0807103de1ecc12640718db616040bb87b30e4d0166544836b14c5015664680af198100260048be480a71cb439b8aca80a30c944314041873e151201ec56d0a1900de13e81de8023041c00a400f87ee2012003c2b103b1000e34c84d28003001c000800f0005000600390c51d56000409d805280030044001800700020e54381867b0cea1bf422086030bf633c43cb8071028100460088003000e0004381867b0d061c3c30a8617006e17e430190c50a7a1e5c09d80170282062c20e8ea10f32011a01bc0070276001c00880030e0619ec341870f008247748c093310a7a31fcac281410bf60664211879918c50046001800700020e5434186750c2e18648628eab006e0044220917b0bf609c405e40378006001c381867b0bf21e5c09d8050802300041f085c70006001c75180111b0a02c498a80f301ce377401b841f1d3a17ec03d831d0ea600f201bc00700064d746fc8001072a185407681811cde0ba417793a31a92320a008c00301b602c2001c00700020e5430a86170c3600440018061009a013c05580371c260f9c70b8a011426438c0fd92931452159c49640378006028c001805f00c60044003851f019e03fc0cc81010bc22732001c0dd000e00dc008800300aa001c28a8001072a1104224867b0d061c3c29e843b0b621d6201bc011000600dc30a86170a1603bc2b2855d26f100de00180dd0022001c28a940924ba440c70b80371d42125c8728194806f000420e85e51019000e0038e13000603740088001072a1454a04925d0996016401b807907ee110400886170c2a001c92e91031d56142c0bc8e9d000203c40818469073611e420f8aa90262361201bc001000e440c75583e1006e185c30d812d029e05540a48dc31cc637740748237021a0bf4181821d1c8103c600886170c2a001c92e91031d56142ca04815f01e2040ca2c817882bf000430a8a9b07362ba2081c0112812001c70980f12822040a02cc00701ba004492e910300b23aaa081c0070062195a077c15f0ac203b62348a9a81bb001c00886170c2a03740ce850a81bb4314003801101da385c0d7805a819f1724055804f009a012c00386171d56390474a80ef019d0046003813b218a03740088165000e00041ca86830cea185c30c818f22f609c42fb867b0e061e5c0a080010e1e0a3c25f8191029e040ca3641918c2a185c1048dc6831f19ec38185f70f2e050400086150305059633d801101ba1c0c2fb879700a301440a040dd800e18248628011031e001c00083950882059406e8ea1083a062c0a085a70f05059600890c5031e001c000839508821a0c2d09181227e05043ce804128224b8c0e3842302ca11a20c7c0070c1201442d7814082bf185430b8c5c81e3001c3e692e302c9037630a8617008e01640af85690aa631ca05ec0071d52185c30a86531d563a8c381870f09e23a5426683f48163185c30a8653000e00047518eab1b8612f402c40718c2e1854329800100a20a3c25b82091d4d014630b86150ca6001c1048eaa8023001c303860d0b5e01442e3814100e24f4c00885a300ae001c30a86170ca64df40d680b10ba20f8a020c2cf19162bcc2b58cf2800f143c02080070e0619ec3c881388083010400387030cf617d43cb86428083001c02f80630082147c00380bd0082037433a86fd0efa00c407f40bd800e010405e80dd8156013c026804b0e061c3c30a8617104219a418e89ed13c627944f386450baa0f9a05ec04101e2001c00d80bd279e0372078c007126e24cc3d3892481bb0104003805f00ba018403186850e2200c4078834301b903fe2e480ab009e012c30a8617124624cc494892d0c8a174206ec535098d02f6020800700c61ebc01880bd27ae03fc1c040bd8156013c02586150c2e172448789e3017a1742020c00700be017400d806100c6010494985770ae6028c88a818f05121db41ae84c68083001c027804b0e0619ec3878041104206442fe831d0f2e27b406e89f08323001c020870f0e06208402f806323e5010600385af0c85001e02080070e0619ec3cb881082074f4c27d40ff8e22185430d81b3051101062878041000f001c0818675250e17f433d87030be61e5c30b86150ca6050407f8571091242fc1ec40ff8bfa17cc33d86830e1e4f4c2bf80110a8a03fc19192e708ea4b62081c0070bfa19ec38185f30f2e050433a928700e102fe3cf8abc80e3)) (q (ReplayFast.packedGroup 6 0x3563f980fd01aa33944558bd703e622548fc923317163384a3e91a881fb07cc44a80fd2466402a07ec8ab17ae020c3b18b2f02aa47e46698b8b0d6e48cc67080fd081210bc64840ff99ce39e444a40e7a27a09ca06cd10b25320bb202cc4ad000a211202ac013077231ba009c013007f16bc0eb92f90f060162009c01318da1ea4633401398ce31ac0098c6b0cfa301c11481cc80271e846374011a31e00fc009801100aa2b54aaa80e680ab00448fc8013007e03644378ade8023004c01f801115561b2c94e80e68023004c5778ac90e621e0c01f876300aa2b5425587ab15be0044573871b0d1e184407f92f9240629cc06782cd113503fe0098aef0f5616bc56f4011802624b401f92270022039c2fa92f880ab2cac3d58ade802739e4090801300aa03fc3a2929d0d96311c3d58aa680ab040434a86b1024200fc12880130c261d8c08a8a6d25de230486b840900a904563a281150243004c090410180260404090c22914e904060098101252a1bec08ac7ab188e016a02aca6f16560152080c229148d004e01f80130202033c88786fb252a293c13d8a4a8203004c01f8101021f55a4527410184061af439e95231182232486f87bd106e0c22009c03f0026033c1b3810f04060402087c36704a20aec03381c3069a442c5744101aa46209c4674013807e0944009959100aa2af2009d2030b0647e417e87630cfa09ec00993291536113c55683e90b6e1dfa01fc67d151200fc02ac7ab00b500fe33e86a9020229a45448a7d0e3a020c94a8a490d2a19243588b2b24122a0453c8761094a10142a8803f019e16ac9028055002500fe101803e820319f454487ab188a016a07fd55f14d5039e5778a7304f62aea06cc0d9019e1eac1298a4f1cf22b2c2c286950ec2557c8c78aad0f822bba06cc363100e557c94a918f1cf2442c37d87930b061eac5658aad15de2ba455e84ab09fd033e294855e817b039c05e40b1a64e04d2042c2b50f362942040c5f1000d01662d78e792b22182c1f4805880ff1e9466c40698d8e48ec9a583c708b612c41904053819e323a003c0070022006462285730aee01a45378ab50b5e182c0298ad704f62a02034c5af0b8e01fa00cc011000e15cc040806905b6171c624801880d30044003857300d2020641c8ada80d3001c2b9801101b215dcab480eb0c1651bc2e38019266a0d84040946500d2117408083eb27a644bc10280151b060d12040c857022a02143cf8c75008e2e645f3825b02a5004600380110aee01d673c85af0c165644622955f00b34b641a0814128aa18e40db4055951202043544053988a56442d782b30fb650540b3814125b204ac0dd401181b2004400385770ae6043c03a80bf01de03fc090879f0d66101402980b10f6a483c3dd805900aa293c7db933515d103fe2d480fe80eb15dc2a380bf00ea03ba090c79f151101d63499569266a1fec03a82510f3e1d8453a8ae90c221c8c03e4075950a01d4544410f8022001c57a85770a8e2a7c560807501af4cd45764011800e171c00885af00ff01cc73c804480e70d749374011800e55a4003857701b2171c00c801100e601fc2528c49266a1e7c6058b21178e320c1a780d680ff171c00c8c49229501ce08f8c648023001cab4807301b2001c2bb854701d6182c23b946f080a4a1c1b093350d1a01fc4358869110a2274a6794ff02ae004408781db0f3e3102087cc4d00ea310a03fc42508520e6c04e82ec80e7001c2a385730aee036407585c7003255a4305946f06c201cc00a93d3036a01fc2794073a66a0d842e38019189203ac30595691b060d14039946500d2040422e93d307d644bc1024073821e1acc3cf8072821f2e3c59a8bd90952308206cd499000d02deab48b188157093c0b940758e3a10141cd864d016e082c2c1951680e7307c0718b3280ab0afc4174047aad22d0a003c0ab000e048462295910be648d42e38547188e39e48c383e90e0a011433f805501b251540a0955d00461514095807500e6051c32d804680ab171c02285f30a8e0d040dd807500e64b640a3865b0ae2011e1bf8013069a043c02a908f0b22011a087ca751512298c1b3810e82830234a2a41218be649c2087caf314ea2a2432f8abc8103226453d405594d615d453d40478f4a2b62009cacb14da2acc13d8a7e800f002402a8013000e15c440c40078156171c090857f00aa17cc1c380570afe543413f83291196100435f84770a8e4b6402b950d065209fc1d5879f000e06dc0138845010219dc20c8c7b1aa2011c0c184730415001e194879f1802312c1b48d570c26055c973810f000e02f42238b588243171c02b8055015617cc2bf950d095a0eac9688a5b02ae01a4087c2b506521e7c6008d5718960bd418288be80ab004c02a85710f3622c202ac0090f360152080c4f3042e06ea02ac7a50afe040405585f30a8e33d4a868387180631341a9803d11f623d441290fd23aa2ed40348c1100a901a624680692aee048429f4101821e0022009c013001103f6309825316ed03361ab8380802702ac2f984770a8e004c0808489086e10e406685210b8e015c07f83291196165407e8861106103f619488cb0812165429081571b06057c07e83310e16050436482550435057e35f859519be03f4451874710ee20b207ec2150d6614b43dd89090f161e7c62583691801) (ReplayFast.packedGroup 6 0x124408980291f72035a073d06704663f44181908281bf4aac2bd40d785b2081a06ac32b2b1e081a05fc601000d02463a3851a807f52241b586f30dca1bac37a92a4801b003401f80088113008403340799cf201e201fc00d0f5e106c73c803e801b00441b080890122003457a825f017e4282065d499151102fe57a85470ae62b5c55e910b2ac6039c574400d86c20224048879f0802442c5768ac10e36193400685472141028e02d80110fbd025624a87bf00310226556808901e20044557409188f603c423d8aad08f62abc3cf8011156102263cf8ab081030244566808901022b3c03cc78300f102460408011159d02263d48ac480f316bc0eb80790c0d02063cf8aca8033180400c407f913a43f4a8484a50aaa54d203dc1d7000d01ae2fa806a80eb2dac03a87ab16d101d62e38075008a033a03ac07516de01ec4378b6880f71eac5b540758f3e2daa039c161110e076a009c11f18ca01cc73c801280e7047c63284cb0f06318403981d700e901a666c807300d201fc66d407983ae39e43c1800680d31a8c66e959119b22e2403480738f560352034c6b7188a16bc5ea92350e66335c10195811182232486f87bd106e52641848c1880771d14abc402b878e1694039806909e50086010886f00110086a4c85130a220204039808900f2024499b85ff0be215cc3b2950f025208441498381011a360c0158777004200ea03cc089010201cc9a180791046202c076879f00f64cdc2a38573022e2b5a048c01f219643e498b84df078a1c043868263007501ce2d280728103020499480899cf20022040c0811536022403c84fd266e52e499a854715ae2ba439780ca81132bcc3cd8e7915e902063d280810f3e4ca4044408180f21e9427e879f01020224008809129722b6a048c011094a15448fe80d6811321bc57b4081953a004454f4079957a02fc56080110f9d01ce1e3810c801f003c081406b801e0202033c00f01fd018e007829080b3003c02c4019801e0062003c00f000d01060078040804f003c0134061801e217a02fc00f0441017600781d4809f003c044404d801e0e72025c00f0fb10126007815a800b003c002403b801e053a018c00f012100be0078c7a8043003c198401f801e0b0a00ec00f058d006e007802e802b01e4007c02110860074024804f001e006c2368123002a26fc0af920300e655a44bc895b1326250c15d834f00cd005600a81230062008400a803b0b161e0c00f403b8042210c00e801b002a003c02e804d00c2057c901847f2ad20b244af814912920aec82a4021802a048c010805e803b048c00a801d00630a54010c0490036012c27c401f8036003c0278049009611fc088810a803700c400d8123002a0a5400ec7ab0f5228d200dc01d0346048c02e80310076005414a800f009e006c00f802100920184031932906c255a499a9287014a07ec1d6865d02360c7c16487ab0d3a12ec50c899f08ae0ccc268401d803a048c00a803100bf054c14a401d8076007400d85bb098500ee02e8061248e017c164803b0199017e16a8031002a013404a806b04c2171201dc1a30edd00c609180dd293203aa00ac01503ae00542d494b0802b048c02f8063002a00c428f80f2802b1fd400f8061023a442c94c81fb002a028c01d40158036048c02e811d23ee029406f805f003a005402f805d00c2018c0b284c681bf003c091805d009e013400d801f0042012403080630fd6312404180df034617043b7811906c205548fb9295266a19cc18f80a5028e0eb432e81fb02860b240a08a650276059c04e81511e0e04fc30f8ef88233037c2e0813881bf03cc02f80630a3d003e02f805d00c2018c0b88173001e127406f81190b7e44e49aa816b098d0466007817300ba018c24e85bf2961003e0b9817102ee046400785fd01e504660b9817100ba013c02580630bee169408c880482ef05cc2fd860301e505ce0b8812302e64ca406f41738b8e5264022417182e2048c0b980dd8b5e03720b9c17103ae52c20b8c05d00c61274aaf813882d7013c02492390c521dba0b3c9b90f3e26ca00ac1130029059602f804f0096018c2da824a828f25543cf8950801f181c02e81470ef609bc007415f809a012c3a2887a828f017c03185f7028d055608e877c82a71e8c3d58a3c8277258c3d5896a812b025418f813a829325fc4af820313cd051e447851a8283013c0268049134a25cc4c78a2d138a0d9c7a4906308a24192088c1112179048e091893700220f5a091c7a5126504564658cc2821b048c0869279029251d4948410da52251d425886ff252245843a386c72a4a0f94086846b24ee230c33b832103ba18bca7c410d8e161bfc94891610d8e53e422a840b0d4a11d408682ad0229048e94883fb22c208fc3a386c72a4a144c13a83a880d34a448b0823f01e6048c13a8068826b087c11a41218a0e06da081c08306b6040a045c7ab0f46022a071c55901c5042e0858f38822b1b1c8b0810d22be0782080c1fd040645846ab40ff800e181a058c23b016103f60f981c901a901b603688da81e7012c8f240d581fe22543cd8ce501e603f45c58c4917ae0db436087390f16241c46280d518360d746248bd701fa2e2c4e688e7020207ca079c0d51836273444a82d50f3633941ae94d519a6165464880f30af22292080d58119c103f606a92611835))) (q (q (ReplayFast.packedGroup 6 0x36a000c0ed0002075c00581cf03a639e40128b17189216d473c954f266e008c94380a901fa1eac404825f16b619dc0a68c8d00ba211404e84a902ae00b45da40259cf203b40eb800b03a606fc0128809162e4ca499b8c492ad24a1c054854704be022c4328835190230f40168b4d09921c5a016d365017613a404a88011db900960eb9499162d008e0f492988003075c005819f034a008c01282af000204a40168e790ede0d8421a402d833e1dbc0008129034a002c01282af0046075c73c843503ae067c3b781a50016009415780010252008c73c84c9010600b40d391f7250e19cc33b884501ae026c2ed858901f20d9c0a6402d800204a40d2800b004a0abc011819f034e075c0e980e1019e020c3b78075005a01f473c843523ee4a6401a80a9069e0414175817a805b067c0d2800b004a0abc011876f000204a40eb83611cf210d2000c00100ca00b2000c03b039e00040208043040a0dd4050404183ae00ec14680c08077075c44a81a5001600941578023033e069c016804b0076033c03b8065027a01541d180410e0a0204188858d06ea2a2c19981d080cb069c97c4055912a04f496880f48077012c016812503ae22540d2800b004a0abc011819f034e1dbc01d95790e0a1d2403280550a2e01dc199828d03a101de4198fef053e3cf202ac1e7004e151496883ff0832103c00d81e503ea01dc02a80ad06d6163c60740ad967e1ba46158ca50d42097443490f680ef16342c586e9196e32f460b8cc118aa2ca434d86bd0c8a1d8c12994ed2645019605f92d100ca2e5c2c58b8680cb16342c78b7a809700b4192804b05de01f2025c02d004a069400582af034e008c070803b03ae01441b087f0805b067c3b781d7112a069400580250046069c01680652abe48d4a75804a80cb1dbc44a82af0f561f8a016c19f0ede075c0d2800b004a008c0d38361112a00b4aaf9235009703bc3d787a90f5602b2016c2af086900960128361039e069c016804b03ae2c5a025d203246a4d34078402d83ae00941b081a725f22c5a012c025061a01f2012c065264e03dc11e8219005a00949e9804a80cb073c0e9806505f201f2032c1a50016069c03b936503ae4a1c0698b168047075c07e806501e603ec0cf876f004606940d381d706560c94041800b27a618dc91a87ab162e47dc943929900ba097c8a5936516b605342548bb480cb03cc0e980fb064a067c3b78083004606940d381d700160abc9e980fd01fe4d34a75955f01de1ea40328697033602ba07fcb170f560abc8fb92990152097c3108bb481f7008c03e40f98bb62fac2c38bd281ef4c9c85c40f58102163442940f383ae008c0d380f329d61eba079c1d7101103c6215812a81df1e4c088918280470d7c1b08375034a067c0d381d70016073c076800101de4be43ca92030fc204ac0508023107a508c3d786210d2d03be0eb828c81db075c4074015865a0cac00a40e7800e44fa070c8731e960a647a840bf817e16345c840df801a03ba06dc00d153d030e30280c30326099a06bc1bd08ea1252063c1150f3622ca058d0e1265e02c205fcb9d0b0a2e5a029c18b00a502c60068a9c815f41a483a829b1ea901fe0ac807e806719ac01940198bfa0062020c713008100063868000811f17f405f402985be00a407d828480fb0df4005837e80c31d8403e405b8b0e06c2024c12d0fdd00de02881f68017075c1bc800b00b62c5cab4837700160304041910b250e216401b8673034a0122005c00b03ae183c02e92870cf219cc1bc83772ad2020c3c894eb264a06a4024405d84be119a02dd2f9034e023a024c3772216090489482b701e1002e1bb81d700920de417e805b057e02c4ab4806100ba39e4021800a815b28bc6258d571a2a32fc0568d308017052c25c811301ce03e407a800a80bb016c0eb9569162d016e02d80c70582075c024814b06ee0de406b8b1680b7031c057806100b6012417e837706f2463c73c81c52406443c3668043264a444c9e882350cf24a1c02e40c791020ddc024814b01061084386870701ed02be070837724c2491c16a80ae80c34d74024405d8f5602f202dc1d71012075c03040498092068c0eb837706f207fc063870700b61e4c58b404983ae0ddc1bc80c700922c5c02dd10b2ad21242024c37906ee016c0ff87070e1a01240e780f305fa03848c78e79221e000409a80ed032605f476d405b83ae017402d806180221eba02dc1d700b60bf403087a1104501860eb87df00b501761bc80da809301241bc8116809303cc17e81d706ee0de40ff80c701fe1c1c02e8049046a069c03087930efe2c5a024c20d05e2020c0cb817d01be090c7f8817f05060c5c1838225256a442c1d38fbf20020d2c02481a70381037e041830105fe3ef47fa81a700c2037a079c10b020603cc0eb837706f204341bc810b022f0ddc1f741118e0a002a086c1a7033e020c03080df0efe05fc25c82ff1f19042e1bb837902061204079819f028a075c7b581a71f56042c0c2808300c2037c7d4410b83ae016c2e985d71f4e3e941fb851e82070bf407fc23b03ae0ddc1bc80fe81e70de41bb80f304760bf40eb80ff81620bc40f182bf2252463c99a8b1681e708b40798f8b06063d7a079c30105fe3d6a073c23301cd03c694a888081db0bc4063831703f20b2206bd10b01ad03ae14790a681af) (ReplayFast.packedGroup 6 0xd9c28290ae801b39e4000400ba31e0002004c001000a000c35886b71aae3a045d940078e76016c2ef83d48003001400180090002001c3cd86b3000a000c2e58b1703ae015c06e8a591892019c6988c010a22144c39c80eb001a15542528c4b02b20da424d8cbf298a35045d98d57117e561c08088490dba22ba000c0070f361acc00280030b962c5c029800b0012015c624835f06ae00040118c4b01c634c2005c005000600240298693000e1e6c35985cb162e075c02b80dd294a019c00085110a2634c400b800d080a312c0ac80e3007e008c8778bb2800f00140018b1703ae00140018b17000e03740044007800a000c0048d5d0b962c5c02b8c491806019c0008cf50a22144c699800d189a0b341a9803d00fe23d2002c79f0022001400381d70016003c2d48c4900ce095493080cd00c613ac149400f8f4a001c3cf80110f56003a005c7a50f3e001c00887ab0016003e02b8af6801700142d681d70016019c2888513001b0d64066806306560344271400b800e002c00285ad03ae004c01580310e960062005c0050f3e001c00885ad0f560e8c00480131892015a003c079000b1eac07e4001803600342ce8a59095a1da42e380050ce619dc89f808f000214442ff8007001623aca21846b011a089c273800e800f506c1858007018a00b2005c0050cee44fc2b98a590ce61e3c02980c70012006c00094110bfe144c288808f00161f4c00f801d010a05bc00a400b8036001433b800114b205b40138627009a1c7c0028677000201348a091da800f525404380a50d4e0af2000c0050cee44fc0008006800b000400d859d14b212b403385110a265044005808f10aa44fc87287dd0932008437c86dd0dee01bc04880048017006c2ce80672822144c288800d14b2171c30485390016506c1859495010e02940628029004900b6a0884cb04b21814064866f0fd204bca184029899600b430280c9005201b2016c02700de493c04887f880530964302866f0fd20424a1840258b3a0222005c00b0049009e1d8804d0ca50096006859d0375005612a80eb004a02f415d80aa8017009c00d816f0b3a182429c857300ce50442888a590ed2555c00580c700a6095423d87730fc602cc098801523b5009e00d816f02da05a42ce86090ae6019c28985110ed2017caaf9411001209543f18027016a1dcc00a86db0706092479140278106088c16b80488037167400081b7001b00340b1913f033e167409384ad000a51c4033400d824e167452c84ad0ed2151c2b9808f001a055c0b6816f0126067c0d580e72aae472c27e9471076e002c0078393072a006c194914b031a057412a80eb104a313447d803c80371e6c4658b4904fe11ec118815d04aa21ac4348c011896221487e83690072062419d400d8ae6296425693dd0b66006c00680b10f362a7a00dc59d004e049c4228419003619dc9e9808f14b20164017874728e213bc1c58653000e0ff4a12804f0f8a091c0f8401982520064a8740258026000c011401380260952011cb5b0f362d6200cc0290241004e3cf801180660d84009802300225264a5c910b29ae208c56d8a8b15822bb412880248027008c008841b2932000c0168035002600cc99b8019000e55a41b09335250e19cc02294a50d72144401d90e728e6007c02080370ea2499c3268bfb19d10106a08811327a60b640da80d501a100ee1c292f50076029ca088174807701c4a4a80c2802700b401180130fe500d60eb8033805a1fcc011cbef0022106c99b80230af100b63d5800280470d84a59401180222fbc1b094b30efd00461b09329293200b48a54003a652000c06594990021004e0359336802300440018c1f181615ac99b85731862129420281d7266a001c05b8c4109fa1c8c1cd84c101310046001949906c21dfca59825f1899000e0018011266e008c0f993350025008e2b98046802700440018023002631d4590833f1919004e01185c7002600443b193370aca15e4ab482ed16662d6c1148b0d059a00cc42e8b3b0e7e07aa019c7630f1e47e421786af0caa04cc59340238b8e097a009c0110006293c56b802306c90046001801300222b5ca5c8808804715cc0514013a66a4cdc0018361002601a42b9825f296633d2009d2870cee19cc1b08013266e000c0118d270ae652cc12f8d5280470d842a3809d069e09443db81e704da030487e80230af22f9c8c38c251a65008e1cd85470ae652cc0f9825f1806120c45b833702ae21ac422888521a2345a009c00318ea0d84a5c825f29663232001d3350a42004c001810f02b2020cab48361266e1dfc06c8b21026e13f403d40038026129400182510046004454d8ae915ea1844391809f14ea0d84012c051020e01ca011c0130aaa056412884a5000614841978361250e4cdc3bf808f0d1a171c05c8c830e46008c04b8025200a011435c92e70002061a012c0330da6118c2048c53004a2f1c016c32500f900963b1809f059a22dc646884722fe1cac47040238e4615540ac825104d6129401186e10db653cc13c81bf103a206c00388ad110a01fc27e84e505961312011d005292a3c5a009cabd002655a459980e30daa0392001c02300062af41a795691665008e574834f0341000e1a686110e46000c128869b069e004454d8af500c201cc53a810700a1000eab48a4f1642000ca7f400b81be)) (q (ReplayFast.packedGroup 2 0x557c0004007800a0004001800b1896463c26580e91aae002403c87cb03e634c423f8006801700140018001001a2ecc8fc8d152406002c6ab800900f2557c2dd81f3197e34c423f80e9000d003600280030016355c0048001001a34543c180792abe07cc65f858b08fe03a400780071a61003e2dd95531802) (ReplayFast.packedGroup 1 0x1000601e4323400380020014001800b1896001c1598d14800f00140018007197e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29531 : (runProg 6 (evenMask 217) (s29531,get4 s29531 0) p29531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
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
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h56 h64 h78 h79 h90 h95 h96 h106 h120 h124
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29531 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z7347,(R u1 Z4 1)⟩,⟨Z932,Z4656,Z932,Z932⟩,⟨(R u53 Z1874 53),(R Z5506 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2495,Z6298,Z2495,Z2495⟩⟩,⟨⟨(R u1 Z186 1),Z3707,Z7693,(R u1 Z186 1)⟩,⟨Z1113,(R Z4818 u78 78),Z1113,Z1113⟩,⟨(R u56 Z2040 56),Z5692,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u117 Z2745 117),(R Z6589 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3881,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1347,Z5071,Z1347,Z1347⟩,⟨Z2245,Z5796,Z2245,Z2245⟩,⟨(R u121 Z2934 121),(R Z6809 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z660,Z4346,Z660,Z660⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5263,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6010,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3208 u128 128),Z7078,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3533,(R Z7444 u95 95),(R u65 Z27 65)⟩,⟨Z969,(R Z4697 u124 124),Z969,Z969⟩,⟨Z1939,(R Z5550 u106 106),Z1939,Z1939⟩,⟨Z2581,(R Z6366 u95 95),Z2581,Z2581⟩⟩,⟨⟨Z250,Z3737,Z7760,Z250⟩,⟨Z1151,(R (R Z4849 u78 78) u106 106),Z1151,Z1151⟩,⟨Z2083,(R Z5722 u124 124),Z2083,Z2083⟩,⟨(R u53 Z2763 53),Z6666,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4014 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1419 u32 32),(R Z5135 u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2295,Z5821,Z2295,Z2295⟩,⟨(R u57 Z2952 57),(R Z6853 u95 95),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4414,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1736,Z5296,Z1736,Z1736⟩,⟨Z2430,Z6082,Z2430,Z2430⟩,⟨(R u64 Z3270 64),Z7134,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3587,Z7484,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z4730,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1971,(R Z5574 u124 124),Z1971,Z1971⟩,⟨Z2666,Z6434,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z335 4),Z3786,Z7827,(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),(R (R Z4867 u78 78) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2157,(R Z5751 u124 124),Z2157,Z2157⟩,⟨(R u53 Z2821 53),Z6737,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4142,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1473,Z5166,Z1473,Z1473⟩,⟨Z2345,Z5845,Z2345,Z2345⟩,⟨(R u121 Z3036 121),Z6934,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z773,(R Z4541 u124 124),Z773,Z773⟩,⟨Z1802,Z5445,Z1802,Z1802⟩,⟨(R u79 Z2446 79),Z6150,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3351,Z7198,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3644,Z7595,(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R Z4779 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2008,(R (R Z5669 u106 106) u124 124),Z2008,Z2008⟩,⟨(R u53 Z2724 53),Z6514,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3837,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R (R Z4886 u78 78) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,(R Z5769 u106 106),Z2220,Z2220⟩,⟨(R u64 (R u56 Z2879 56) 64),Z6775,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R Z622 u15 15),Z4222,(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5217,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2361,Z5954,Z2361,Z2361⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7049,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4593,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),Z5479,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2467,Z6226,Z2467,Z2467⟩,⟨Z3415,Z7297,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3472,Z7360,(R u1 Z12 1)⟩,⟨Z941,Z4668,Z941,Z941⟩,⟨(R u53 Z1885 53),Z5527,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2504 u128 128),(R Z6314 u95 95),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3713,Z7724,(R u65 Z207 65)⟩,⟨Z1117,(R (R Z4823 u78 78) u124 124),Z1117,Z1117⟩,⟨Z2058,Z5700,Z2058,Z2058⟩,⟨(R u117 Z2751 117),Z6610,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z453,Z3885,Z453,Z453⟩,⟨Z1363,Z5095,Z1363,Z1363⟩,⟨Z2258,Z5801,Z2258,Z2258⟩,⟨(R u121 Z2939 121),Z6823,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z664,(R Z4358 u124 124),Z664,Z664⟩,⟨(R u65 Z1689 65),(R Z5269 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2404,Z6018,Z2404,Z2404⟩,⟨Z3231,Z7097,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R Z7457 u95 95),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4704,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1948,Z5557,Z1948,Z1948⟩,⟨Z2607,Z6382,Z2607,Z2607⟩⟩,⟨⟨(R Z280 u78 78),Z3750,(R Z7777 u95 95),(R Z280 u78 78)⟩,⟨Z1161,(R Z4853 u78 78),Z1161,Z1161⟩,⟨(R u57 Z2093 57),(R Z5729 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2787 117),Z6690,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4028 u78 78),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u96 Z1426 96),Z5147,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2316,Z5826,Z2316,Z2316⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6872,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4474 u106 106),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R Z1760 u106 106),Z5301,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u79 Z2434 79),Z6102,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z7141 u95 95),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3594,Z7518,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4754 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1975,Z5580,Z1975,Z1975⟩,⟨(R u56 Z2671 56),Z6462,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u4 Z345 4),Z3792,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1231 u120 120),(R Z4871 u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2162,(R Z5755 u106 106),Z2162,Z2162⟩,⟨(R u117 Z2845 117),Z6744,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4156,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1498,(R Z5175 u124 124),Z1498,Z1498⟩,⟨Z2349,Z5852,Z2349,Z2349⟩,⟨(R u121 Z3040 121),(R Z6962 u95 95),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4558 u106 106),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1813,Z5452,Z1813,Z1813⟩,⟨Z2455,Z6170,Z2455,Z2455⟩,⟨Z3357,Z7236,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3671,(R Z7602 u95 95),(R u68 Z166 68)⟩,⟨Z1070,(R Z4799 u78 78),Z1070,Z1070⟩,⟨Z2021,Z5675,Z2021,Z2021⟩,⟨(R u53 Z2729 53),Z6538,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3854,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1326 90),(R (R Z4891 u78 78) u124 124),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2224,(R Z5774 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2918 57),Z6782,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4242 u124 124),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1566,Z5228,Z1566,Z1566⟩,⟨Z2365,Z5970,Z2365,Z2365⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7058,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z877,(R Z4609 u124 124),Z877,Z877⟩,⟨(R u68 Z1848 68),Z5486,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u64 Z2471 64),Z6246,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3422,Z7303,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z7386,(R u1 Z18 1)⟩,⟨Z954,Z4674,Z954,Z954⟩,⟨(R u117 Z1909 117),Z5535,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6330,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3722,(R Z7733 u95 95),(R u65 Z218 65)⟩,⟨Z1126,(R Z4840 u78 78),Z1126,Z1126⟩,⟨Z2067,(R Z5710 u106 106),Z2067,Z2067⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6630,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R Z466 u26 26),(R Z3990 u78 78),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1389 u95 95),Z5101,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2273,(R Z5808 u124 124),Z2273,Z2273⟩,⟨(R u121 Z2943 121),Z6829,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z668,Z4378,Z668,Z668⟩,⟨(R u65 Z1700 65),Z5277,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2412,Z6042,Z2412,Z2412⟩,⟨(R (R Z3259 u95 95) u128 128),Z7112,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3575,Z7468,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R Z4722 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1959,(R Z5563 u124 124),Z1959,Z1959⟩,⟨Z2623,Z6402,Z2623,Z2623⟩⟩,⟨⟨(R Z306 u15 15),Z3763,(R Z7789 u95 95),(R Z306 u15 15)⟩,⟨(R Z1177 u95 95),(R Z4858 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2125 121),Z5736,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6716,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4038 u78 78) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1448,(R Z5151 u106 106),Z1448,Z1448⟩,⟨Z2321,(R Z5835 u124 124),Z2321,Z2321⟩,⟨(R u57 Z3002 57),Z6888,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4502 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1764 u106 106),Z5306,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2438,Z6118,Z2438,Z2438⟩,⟨Z3323,Z7155,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3611,Z7562,(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R Z4767 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1984,Z5656,Z1984,Z1984⟩,⟨Z2680,Z6478,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z352 4),Z3806,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1254 57),(R Z4876 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,(R Z5760 u106 106),Z2198,Z2198⟩,⟨(R u56 Z2865 56),Z6760,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4180 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1509,(R Z5180 u124 124),Z1509,Z1509⟩,⟨Z2353,(R Z5860 u124 124),Z2353,Z2353⟩,⟨(R u64 Z3064 64),Z6979,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4570 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1817,Z5462,Z1817,Z1817⟩,⟨Z2459,Z6186,Z2459,Z2459⟩,⟨Z3380,(R Z7261 u95 95),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3680,Z7649,(R u68 Z170 68)⟩,⟨Z1088,(R Z4806 u78 78),Z1088,Z1088⟩,⟨Z2027,Z5680,Z2027,Z2027⟩,⟨(R u53 Z2736 53),Z6562,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1335 90),(R Z4896 u78 78),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2236,(R (R Z5780 u106 106) u124 124),Z2236,Z2236⟩,⟨(R u57 Z2925 57),Z6788,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4250,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5248 u106 106),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2376,Z5986,Z2376,Z2376⟩,⟨(R u64 Z3170 64),Z7065,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u90 Z892 90),Z4616,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u68 Z1857 68),(R Z5491 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2481,Z6262,Z2481,Z2481⟩,⟨Z3428,Z7321,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7428,(R u65 Z23 65)⟩,⟨Z964,(R Z4684 u124 124),Z964,Z964⟩,⟨(R u117 Z1917 117),(R Z5543 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6350,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z242,Z3729,Z7742,Z242⟩,⟨Z1134,(R Z4844 u78 78),Z1134,Z1134⟩,⟨(R Z2079 u120 120),Z5717,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u53 Z2759 53),Z6646,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4008 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1393 u95 95),(R Z5112 u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5816,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z2947 57),Z6845,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z672,Z4398,Z672,Z672⟩,⟨Z1726,(R Z5289 u124 124),Z1726,Z1726⟩,⟨(R Z2423 u15 15),Z6058,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u64 Z3265 64),(R Z7119 u95 95),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3581,Z7476,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R Z4726 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1965,(R Z5569 u124 124),Z1965,Z1965⟩,⟨Z2660,Z6418,Z2660,Z2660⟩⟩,⟨⟨(R u79 Z322 79),Z3780,Z7812,(R u79 Z322 79)⟩,⟨Z1182,(R (R Z4862 u78 78) u106 106),Z1182,Z1182⟩,⟨Z2148,(R Z5744 u124 124),Z2148,Z2148⟩,⟨(R u53 Z2817 53),Z6727,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4046 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,Z5159,Z1469,Z1469⟩,⟨Z2330,(R Z5840 u124 124),Z2330,Z2330⟩,⟨(R u57 Z3012 57),Z6914,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4512,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1788,Z5422,Z1788,Z1788⟩,⟨(R u79 Z2442 79),(R Z6134 u95 95),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3335,Z7165,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3637,Z7576,(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),(R Z4775 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1998,(R Z5664 u106 106),Z1998,Z1998⟩,⟨(R Z2716 u124 124),(R Z6498 u95 95),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3826,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4881 u78 78),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2213,(R (R Z5765 u106 106) u124 124),Z2213,Z2213⟩,⟨(R u56 Z2871 56),Z6769,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z609,Z4206,Z609,Z609⟩,⟨(R u96 Z1528 96),(R Z5190 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2357,(R Z5867 u124 124),Z2357,Z2357⟩,⟨Z3072,Z7028,Z3072,Z3072⟩⟩,⟨⟨(R u1 Z814 1),(R Z4584 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),(R Z5472 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2463,Z6210,Z2463,Z2463⟩,⟨Z3386,Z7281,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3686,Z7663,(R u68 Z174 68)⟩,⟨Z1100,(R Z4814 u78 78),Z1100,Z1100⟩,⟨Z2032,Z5686,Z2032,Z2032⟩,⟨(R u117 Z2741 117),(R Z6581 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3876,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1339 90),Z5058,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2240,Z5789,Z2240,Z2240⟩,⟨(R u57 Z2929 57),Z6794,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z656,Z4328,Z656,Z656⟩,⟨(R u96 Z1649 96),Z5257,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6002,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3204,Z7072,Z3204,Z3204⟩⟩,⟨⟨(R u90 Z908 90),(R Z4638 u124 124),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u68 Z1863 68),(R Z5496 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2487,Z6278,Z2487,Z2487⟩,⟨Z3445,Z7337,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,Z7349,(R u1 Z5 1)⟩,⟨Z935,(R Z4662 u124 124),Z935,Z935⟩,⟨(R u53 Z1877 53),(R Z5507 u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2498,Z6302,Z2498,Z2498⟩⟩,⟨⟨(R u1 Z187 1),Z3708,(R Z7701 u95 95),(R u1 Z187 1)⟩,⟨Z1114,(R Z4819 u78 78),Z1114,Z1114⟩,⟨(R u56 Z2044 56),(R Z5695 u124 124),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u117 Z2747 117),(R Z6594 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3882,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1349,Z5072,Z1349,Z1349⟩,⟨Z2248,Z5797,Z2248,Z2248⟩,⟨(R u121 Z2936 121),Z6816,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z661,Z4350,Z661,Z661⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5265 u124 124),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2401,Z6013,Z2401,Z2401⟩,⟨Z3209,Z7079,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,Z7447,(R u65 Z28 65)⟩,⟨Z970,(R Z4698 u124 124),Z970,Z970⟩,⟨Z1942,Z5551,Z1942,Z1942⟩,⟨Z2582,Z6370,Z2582,Z2582⟩⟩,⟨⟨(R Z275 u78 78),Z3738,Z7761,(R Z275 u78 78)⟩,⟨Z1153,(R Z4850 u78 78),Z1153,Z1153⟩,⟨(R u57 Z2086 57),Z5723,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2784 117),Z6674,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z529,(R Z4016 u78 78),Z529,Z529⟩,⟨(R (R Z1420 u26 26) u32 32),Z5137,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2299,Z5822,Z2299,Z2299⟩,⟨(R u57 Z2954 57),(R Z6854 u95 95),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4418,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1738,Z5297,Z1738,Z1738⟩,⟨(R u79 Z2431 79),Z6086,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7135,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3589,Z7499,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z4731,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1972,Z5576,Z1972,Z1972⟩,⟨(R u56 Z2667 56),Z6438,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u4 Z339 4),Z3787,Z7833,(R u4 Z339 4)⟩,⟨(R u96 Z1216 96),(R Z4868 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2158,Z5752,Z2158,Z2158⟩,⟨(R u53 Z2822 53),Z6738,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4148,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1495 u95 95),(R Z5169 u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2346,Z5846,Z2346,Z2346⟩,⟨(R u121 Z3037 121),Z6940,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4542 u124 124),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1803,Z5447,Z1803,Z1803⟩,⟨(R u79 Z2447 79),Z6154,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3352,Z7217,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3647,(R Z7598 u95 95),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R (R Z4781 u78 78) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2010,(R Z5670 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2725 53),Z6518,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3839,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R Z4887 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,(R (R Z5771 u106 106) u124 124),Z2221,Z2221⟩,⟨(R u56 Z2882 56),Z6776,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R Z623 u15 15),Z4228,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u96 Z1541 96),(R Z5219 u124 124),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2362,Z5958,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7053,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4596,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),Z5480,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u64 Z2468 64),Z6234,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3417,(R Z7298 u95 95),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3488,(R Z7365 u95 95),(R u1 Z13 1)⟩,⟨Z942,Z4670,Z942,Z942⟩,⟨(R u117 Z1900 117),(R Z5529 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2505 u128 128),Z6318,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3718,Z7725,(R u65 Z208 65)⟩,⟨Z1119,(R Z4825 u78 78),Z1119,Z1119⟩,⟨Z2060,(R Z5705 u124 124),Z2060,Z2060⟩,⟨(R u117 Z2752 117),Z6614,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z461 u26 26),Z3886,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1367,Z5096,Z1367,Z1367⟩,⟨Z2264,Z5802,Z2264,Z2264⟩,⟨(R u121 Z2940 121),Z6825,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z665,Z4362,Z665,Z665⟩,⟨(R u65 Z1692 65),(R Z5270 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2406,Z6022,Z2406,Z2406⟩,⟨Z3237,(R Z7098 u95 95),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,(R Z7458 u95 95),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4705,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1949,Z5558,Z1949,Z1949⟩,⟨Z2608,Z6386,Z2608,Z2608⟩⟩,⟨⟨Z281,Z3754,(R Z7783 u95 95),Z281⟩,⟨Z1165,(R Z4854 u78 78),Z1165,Z1165⟩,⟨(R u57 Z2095 57),Z5730,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2788 117),Z6694,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z543,(R Z4029 u78 78),Z543,Z543⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z5148 u106 106),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2318,Z5827,Z2318,Z2318⟩,⟨Z2999,Z6876,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z742 79),Z4478,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1761,Z5302,Z1761,Z1761⟩,⟨Z2435,Z6106,Z2435,Z2435⟩,⟨(R u64 (R u56 Z3281 56) 64),(R Z7142 u95 95),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3595,Z7525,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4758 u78 78) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1976,(R Z5584 u124 124),Z1976,Z1976⟩,⟨(R u56 Z2673 56),Z6466,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u4 Z346 4),Z3801,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,(R (R Z4873 u78 78) u124 124),Z1235,Z1235⟩,⟨Z2189,(R Z5756 u106 106),Z2189,Z2189⟩,⟨(R u117 Z2846 117),Z6745,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4166,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1499 u95 95),Z5176,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2350,(R Z5854 u124 124),Z2350,Z2350⟩,⟨(R u121 Z3041 121),Z6968,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4562 u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1814,Z5453,Z1814,Z1814⟩,⟨Z2456,Z6174,Z2456,Z2456⟩,⟨Z3359,Z7238,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3674,Z7610,(R u68 Z167 68)⟩,⟨Z1076,(R Z4802 u78 78),Z1076,Z1076⟩,⟨Z2024,(R Z5677 u124 124),Z2024,Z2024⟩,⟨(R u53 Z2731 53),Z6542,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3859,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1328 90),(R Z4892 u78 78),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2225,(R (R Z5776 u106 106) u124 124),Z2225,Z2225⟩,⟨(R u57 Z2920 57),Z6783,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4244 u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1568,(R Z5232 u124 124),Z1568,Z1568⟩,⟨Z2366,Z5974,Z2366,Z2366⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7059 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z885 u26 26),(R Z4610 u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1851 68),Z5487,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2472,Z6250,Z2472,Z2472⟩,⟨Z3424,Z7304,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7390,(R u65 Z20 65)⟩,⟨Z956,Z4676,Z956,Z956⟩,⟨(R u117 Z1911 117),(R Z5539 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6334,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3725,(R Z7735 u95 95),(R u65 Z219 65)⟩,⟨Z1127,(R Z4841 u78 78),Z1127,Z1127⟩,⟨Z2071,(R (R Z5714 u106 106) u124 124),Z2071,Z2071⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6634,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z3994 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1390 u95 95),Z5108,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2275,Z5809,Z2275,Z2275⟩,⟨(R u121 Z2944 121),Z6835,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z669,Z4380,Z669,Z669⟩,⟨Z1706,(R Z5282 u124 124),Z1706,Z1706⟩,⟨Z2413,Z6046,Z2413,Z2413⟩,⟨(R (R Z3260 u95 95) u128 128),Z7114,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3577,Z7471,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R Z4723 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1961,Z5564,Z1961,Z1961⟩,⟨Z2634,Z6406,Z2634,Z2634⟩⟩,⟨⟨(R u79 Z315 79),Z3775,(R Z7791 u95 95),(R u79 Z315 79)⟩,⟨(R Z1179 u95 95),(R (R Z4859 u78 78) u106 106),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 Z2126 121),Z5737,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6718,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4040 u78 78) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1450,(R (R Z5154 u106 106) u124 124),Z1450,Z1450⟩,⟨Z2322,(R Z5836 u124 124),Z2322,Z2322⟩,⟨(R u57 Z3003 57),(R Z6892 u95 95),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4504 u124 124),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1765,(R Z5310 u124 124),Z1765,Z1765⟩,⟨Z2439,Z6122,Z2439,Z2439⟩,⟨Z3327,Z7159,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3613,Z7568,(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R Z4772 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1986,(R Z5660 u124 124),Z1986,Z1986⟩,⟨(R (R Z2713 u120 120) u124 124),Z6482,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3808,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4877 u78 78),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2207,(R Z5761 u106 106),Z2207,Z2207⟩,⟨(R u64 (R u56 Z2867 56) 64),Z6764,(R u64 (R u56 Z2867 56) 64),(R u64 (R u56 Z2867 56) 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4182,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1510,Z5181,Z1510,Z1510⟩,⟨Z2354,(R Z5861 u124 124),Z2354,Z2354⟩,⟨(R u64 Z3069 64),Z6980,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4577 u106 106) u124 124),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1818,Z5463,Z1818,Z1818⟩,⟨(R u64 Z2460 64),Z6190,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3382,Z7273,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3682,Z7650,(R u68 Z171 68)⟩,⟨Z1090,(R Z4808 u78 78),Z1090,Z1090⟩,⟨Z2028,Z5681,Z2028,Z2028⟩,⟨(R u117 Z2737 117),(R Z6570 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3868,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1336 90),(R (R Z4901 u78 78) u124 124),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2237,(R (R Z5786 u106 106) u124 124),Z2237,Z2237⟩,⟨(R u57 Z2926 57),Z6789,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z653,Z4252,Z653,Z653⟩,⟨(R u96 Z1643 96),Z5250,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2377,Z5990,Z2377,Z2377⟩,⟨(R u64 Z3174 64),Z7066,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u90 Z895 90),Z4626,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u68 Z1859 68),Z5492,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2482,Z6266,Z2482,Z2482⟩,⟨Z3430,(R Z7323 u95 95),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,Z7430,(R u65 Z24 65)⟩,⟨Z966,Z4686,Z966,Z966⟩,⟨Z1924,(R Z5544 u106 106),Z1924,Z1924⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6354,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z243,Z3732,Z7746,Z243⟩,⟨Z1135,(R (R Z4846 u78 78) u124 124),Z1135,Z1135⟩,⟨(R Z2080 u120 120),Z5718,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u53 Z2760 53),Z6654,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z517,(R (R Z4010 u78 78) u106 106),Z517,Z517⟩,⟨Z1394,Z5114,Z1394,Z1394⟩,⟨(R (R Z2292 u106 106) u124 124),Z5817,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z2948 57),Z6846,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z676,Z4402,Z676,Z676⟩,⟨Z1729,Z5290,Z1729,Z1729⟩,⟨(R Z2425 u15 15),Z6070,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z7124,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3583,Z7477,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4727 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,Z5570,Z1966,Z1966⟩,⟨Z2661,Z6422,Z2661,Z2661⟩⟩,⟨⟨(R u79 Z327 79),Z3782,Z7815,(R u79 Z327 79)⟩,⟨(R u56 Z1186 56),(R (R Z4863 u78 78) u106 106),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2149,Z5745,Z2149,Z2149⟩,⟨(R u53 Z2818 53),Z6732,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4048 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1470,(R Z5162 u124 124),Z1470,Z1470⟩,⟨Z2334,Z5841,Z2334,Z2334⟩,⟨(R u57 Z3013 57),Z6919,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4514 u106 106),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1789,Z5424,Z1789,Z1789⟩,⟨(R u79 Z2443 79),Z6138,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3337,Z7168,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3639,Z7578,(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),(R Z4776 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2000,(R Z5665 u106 106),Z2000,Z2000⟩,⟨(R (R Z2717 u120 120) u124 124),Z6502,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3830,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1274 121),(R Z4882 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2215,(R Z5766 u106 106),Z2215,Z2215⟩,⟨(R u64 (R u56 Z2876 56) 64),(R Z6770 u95 95),(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨Z619,Z4212,Z619,Z619⟩,⟨(R u96 Z1530 96),(R Z5191 u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2358,Z5868,Z2358,Z2358⟩,⟨Z3076,Z7040,Z3076,Z3076⟩⟩,⟨⟨(R u1 Z817 1),(R Z4586 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1828 4),Z5473,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u64 Z2464 64),Z6214,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3390,Z7285,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z175,Z3689,Z7665,Z175⟩,⟨Z1101,(R Z4815 u78 78),Z1101,Z1101⟩,⟨(R u56 Z2033 56),Z5688,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u117 Z2742 117),(R Z6582 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3877,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1340 90),Z5059,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2241,(R Z5793 u124 124),Z2241,Z2241⟩,⟨(R u121 Z2930 121),Z6798,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z657,(R Z4330 u106 106),Z657,Z657⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5259,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6005,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3205 u128 128),(R Z7073 u95 95),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z913,Z4648,Z913,Z913⟩,⟨(R u68 Z1864 68),Z5498,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2489,Z6282,Z2489,Z2489⟩,⟨Z3446,Z7339,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3470,Z7356,(R u1 Z8 1)⟩,⟨Z938,(R Z4664 u124 124),Z938,Z938⟩,⟨(R u53 Z1879 53),Z5508,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2501 u128 128),Z6306,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3710,Z7719,(R u65 Z202 65)⟩,⟨Z1115,(R Z4820 u78 78),Z1115,Z1115⟩,⟨Z2052,Z5696,Z2052,Z2052⟩,⟨(R u117 Z2748 117),Z6602,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z436,Z3883,Z436,Z436⟩,⟨Z1353,Z5088,Z1353,Z1353⟩,⟨Z2254,(R Z5799 u124 124),Z2254,Z2254⟩,⟨(R u121 Z2937 121),(R Z6820 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z662,Z4352,Z662,Z662⟩,⟨(R (R u96 Z1658 96) u128 128),Z5266,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2402,Z6014,Z2402,Z2402⟩,⟨Z3211,Z7080,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,Z7451,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4701,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1945,Z5552,Z1945,Z1945⟩,⟨Z2585,Z6374,Z2585,Z2585⟩⟩,⟨⟨(R Z276 u78 78),Z3739,(R Z7770 u95 95),(R Z276 u78 78)⟩,⟨Z1155,(R Z4851 u78 78),Z1155,Z1155⟩,⟨(R u57 Z2089 57),Z5724,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2785 117),Z6678,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4024 u78 78),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5142,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2304,Z5823,Z2304,Z2304⟩,⟨(R u121 Z2977 121),Z6861,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4420,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1744,Z5298,Z1744,Z1744⟩,⟨Z2432,Z6090,Z2432,Z2432⟩,⟨(R u64 (R u56 Z3275 56) 64),(R Z7139 u95 95),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3591,Z7508,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z4732,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1973,(R Z5578 u124 124),Z1973,Z1973⟩,⟨Z2668,Z6442,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z340 4),Z3789,Z7834,(R u4 Z340 4)⟩,⟨(R u96 Z1219 96),(R Z4869 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2159,(R Z5753 u106 106),Z2159,Z2159⟩,⟨(R u117 Z2843 117),(R Z6739 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4150 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1496 u95 95),Z5171,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2347,(R Z5850 u124 124),Z2347,Z2347⟩,⟨(R u121 Z3038 121),Z6942,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4552,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1805,Z5449,Z1805,Z1805⟩,⟨Z2448,Z6158,Z2448,Z2448⟩,⟨Z3353,Z7223,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3649,(R Z7599 u95 95),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R Z4782 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2011,(R Z5671 u106 106),Z2011,Z2011⟩,⟨(R u53 Z2726 53),Z6522,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3840,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u90 Z1319 90),(R Z4888 u78 78),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2222,(R Z5772 u106 106),Z2222,Z2222⟩,⟨(R u57 Z2916 57),Z6777,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z625 u15 15),Z4230,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u90 Z1544 90),Z5220,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2363,Z5962,Z2363,Z2363⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7056,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z859,Z4600,Z859,Z859⟩,⟨(R u4 Z1837 4),Z5481,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2469,Z6238,Z2469,Z2469⟩,⟨Z3418,Z7301,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,Z7380,(R u1 Z14 1)⟩,⟨Z948,Z4672,Z948,Z948⟩,⟨(R u117 Z1903 117),Z5531,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2506 u128 128),Z6322,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3719,Z7728,(R u65 Z212 65)⟩,⟨Z1123,(R Z4838 u78 78),Z1123,Z1123⟩,⟨Z2061,(R Z5706 u124 124),Z2061,Z2061⟩,⟨Z2753,Z6618,Z2753,Z2753⟩⟩,⟨⟨Z462,(R Z3982 u78 78),Z462,Z462⟩,⟨Z1375,(R Z5099 u124 124),Z1375,Z1375⟩,⟨Z2267,(R Z5804 u124 124),Z2267,Z2267⟩,⟨(R u121 Z2941 121),Z6826,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z666,Z4366,Z666,Z666⟩,⟨(R u65 Z1694 65),(R (R Z5274 u106 106) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2407,Z6030,Z2407,Z2407⟩,⟨Z3254,Z7103,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3543,(R Z7459 u95 95),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4708,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1950,Z5559,Z1950,Z1950⟩,⟨Z2610,Z6390,Z2610,Z2610⟩⟩,⟨⟨(R Z302 u15 15),Z3756,(R Z7785 u95 95),(R Z302 u15 15)⟩,⟨Z1167,(R (R Z4856 u78 78) u124 124),Z1167,Z1167⟩,⟨(R u121 Z2121 121),Z5731,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2789 117),Z6702,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z546,(R Z4032 u78 78),Z546,Z546⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z5149 u106 106),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2319,(R Z5829 u124 124),Z2319,Z2319⟩,⟨(R u57 Z3000 57),Z6879,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4490,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1762 u106 106),(R Z5304 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u79 Z2436 79),Z6110,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3317,(R Z7143 u95 95),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3596,Z7528,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R Z4761 u78 78),Z1023,Z1023⟩,⟨Z1977,(R Z5585 u124 124),Z1977,Z1977⟩,⟨(R u56 Z2677 56),Z6470,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u4 Z347 4),Z3803,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R Z4874 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,(R (R Z5758 u106 106) u124 124),Z2194,Z2194⟩,⟨(R u117 Z2847 117),Z6746,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4169,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1500,Z5177,Z1500,Z1500⟩,⟨Z2351,Z5855,Z2351,Z2351⟩,⟨(R Z3050 u124 124),Z6972,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4564 u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1815,Z5457,Z1815,Z1815⟩,⟨(R u64 Z2457 64),Z6178,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3373,Z7244,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3675,Z7613,(R u68 Z168 68)⟩,⟨Z1082,(R Z4804 u78 78),Z1082,Z1082⟩,⟨Z2025,Z5678,Z2025,Z2025⟩,⟨(R u53 Z2732 53),Z6546,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3861,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u90 Z1330 90),(R Z4893 u78 78),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2233,(R Z5777 u106 106),Z2233,Z2233⟩,⟨(R u57 Z2921 57),(R Z6784 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4245,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1571,Z5233,Z1571,Z1571⟩,⟨Z2367,Z5978,Z2367,Z2367⟩,⟨Z3158,Z7062,Z3158,Z3158⟩⟩,⟨⟨Z887,(R Z4612 u124 124),Z887,Z887⟩,⟨(R u68 Z1853 68),Z5488,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u64 Z2473 64),Z6254,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3425,Z7305,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,Z7393,(R u65 Z21 65)⟩,⟨Z958,(R Z4681 u124 124),Z958,Z958⟩,⟨(R u117 Z1913 117),Z5540,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6338,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z225,Z3726,(R Z7737 u95 95),Z225⟩,⟨Z1128,(R Z4842 u78 78),Z1128,Z1128⟩,⟨(R Z2077 u120 120),(R Z5715 u106 106),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6638,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨Z493,(R Z4002 u78 78),Z493,Z493⟩,⟨Z1391,Z5109,Z1391,Z1391⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5814 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z2945 121),(R Z6839 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z670,(R Z4382 u106 106),Z670,Z670⟩,⟨Z1712,Z5283,Z1712,Z1712⟩,⟨Z2415,Z6050,Z2415,Z2415⟩,⟨(R (R Z3261 u95 95) u128 128),Z7116,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3578,Z7474,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R Z4724 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,Z5565,Z1963,Z1963⟩,⟨Z2635,Z6410,Z2635,Z2635⟩⟩,⟨⟨(R u79 Z316 79),Z3776,(R Z7794 u95 95),(R u79 Z316 79)⟩,⟨(R Z1180 u95 95),(R (R Z4860 u78 78) u106 106),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 Z2128 121),(R Z5740 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z6722 u95 95),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4042 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1458,(R Z5156 u106 106),Z1458,Z1458⟩,⟨Z2325,Z5837,Z2325,Z2325⟩,⟨(R u57 Z3010 57),Z6897,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z753 79),Z4506,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1782,(R Z5311 u124 124),Z1782,Z1782⟩,⟨(R u79 Z2440 79),Z6130,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3331,Z7161,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3620,Z7572,(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),(R Z4773 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1990,Z5662,Z1990,Z1990⟩,⟨(R (R Z2714 u120 120) u124 124),Z6486,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3809,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4878 u78 78),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2210,(R Z5762 u106 106),Z2210,Z2210⟩,⟨(R u64 (R u56 Z2868 56) 64),Z6767,(R u64 (R u56 Z2868 56) 64),(R u64 (R u56 Z2868 56) 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4188,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1520,Z5182,Z1520,Z1520⟩,⟨Z2355,Z5862,Z2355,Z2355⟩,⟨(R u64 Z3070 64),(R Z7006 u95 95),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4578 u106 106) u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1822 4),(R Z5465 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2461,Z6202,Z2461,Z2461⟩,⟨Z3384,Z7275,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3683,(R Z7657 u95 95),(R u68 Z172 68)⟩,⟨Z1093,(R (R Z4810 u78 78) u124 124),Z1093,Z1093⟩,⟨Z2029,(R Z5684 u124 124),Z2029,Z2029⟩,⟨(R u117 Z2738 117),(R Z6574 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3873,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1337 90),(R (R Z4902 u78 78) u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2238,(R (R Z5787 u106 106) u124 124),Z2238,Z2238⟩,⟨(R u57 Z2927 57),Z6790,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z654,Z4314,Z654,Z654⟩,⟨(R u96 Z1644 96),(R Z5255 u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2382,(R Z5994 u95 95),Z2382,Z2382⟩,⟨Z3183,Z7070,Z3183,Z3183⟩⟩,⟨⟨(R u90 Z899 90),Z4629,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1860 68),Z5493,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2484,Z6270,Z2484,Z2484⟩,⟨Z3441,Z7328,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3530,Z7432,(R u65 Z25 65)⟩,⟨Z967,Z4690,Z967,Z967⟩,⟨Z1935,(R Z5546 u106 106),Z1935,Z1935⟩,⟨Z2560,Z6358,Z2560,Z2560⟩⟩,⟨⟨Z248,Z3733,Z7751,Z248⟩,⟨Z1137,(R Z4847 u78 78),Z1137,Z1137⟩,⟨(R Z2081 u120 120),Z5719,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u53 Z2761 53),Z6658,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4012 u78 78) u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5128 u106 106),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R Z2293 u124 124),Z5818,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z2949 57),(R Z6850 u95 95),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z677,(R Z4410 u124 124),Z677,Z677⟩,⟨Z1734,Z5291,Z1734,Z1734⟩,⟨Z2428,Z6074,Z2428,Z2428⟩,⟨(R u64 Z3267 64),(R Z7128 u95 95),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,Z7479,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4728 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1968,Z5571,Z1968,Z1968⟩,⟨Z2662,Z6426,Z2662,Z2662⟩⟩,⟨⟨Z330,Z3783,Z7820,Z330⟩,⟨(R u56 Z1198 56),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2151,Z5746,Z2151,Z2151⟩,⟨(R u53 Z2819 53),Z6733,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4122,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1471,Z5163,Z1471,Z1471⟩,⟨Z2342,Z5842,Z2342,Z2342⟩,⟨(R u57 Z3014 57),Z6920,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4520,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1796,(R Z5428 u124 124),Z1796,Z1796⟩,⟨Z2444,Z6142,Z2444,Z2444⟩,⟨Z3339,Z7175,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3641,Z7584,(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R Z4777 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2001,(R Z5666 u106 106),Z2001,Z2001⟩,⟨(R (R Z2718 u120 120) u124 124),Z6506,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3833,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),(R Z4883 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2216,(R Z5767 u106 106),Z2216,Z2216⟩,⟨(R u64 (R u56 Z2877 56) 64),Z6773,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4214 u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u90 Z1533 90),Z5192,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2359,(R Z5872 u124 124),Z2359,Z2359⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7042,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4590,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),Z5474,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2465,Z6218,Z2465,Z2465⟩,⟨Z3412,Z7295,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3691,Z7683,(R u1 Z176 1)⟩,⟨Z1103,(R (R Z4816 u78 78) u106 106),Z1103,Z1103⟩,⟨(R u56 Z2036 56),(R Z5690 u124 124),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u117 Z2743 117),(R Z6585 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3878,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,Z5067,Z1341,Z1341⟩,⟨Z2242,Z5794,Z2242,Z2242⟩,⟨(R u121 Z2932 121),Z6803,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z658,Z4334,Z658,Z658⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5260,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R Z2398 u78 78),Z6006,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3206 u128 128),Z7076,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z917,Z4652,Z917,Z917⟩,⟨Z1865,(R Z5500 u124 124),Z1865,Z1865⟩,⟨Z2491,Z6286,Z2491,Z2491⟩,⟨Z3451,Z7341,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3471,Z7359,(R u1 Z9 1)⟩,⟨Z940,Z4666,Z940,Z940⟩,⟨(R u53 Z1881 53),Z5523,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2503 u128 128),Z6310,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3712,Z7721,(R u65 Z206 65)⟩,⟨Z1116,(R Z4821 u78 78),Z1116,Z1116⟩,⟨Z2057,(R Z5699 u124 124),Z2057,Z2057⟩,⟨(R u117 Z2750 117),Z6606,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z440,Z3884,Z440,Z440⟩,⟨Z1358,Z5093,Z1358,Z1358⟩,⟨Z2256,Z5800,Z2256,Z2256⟩,⟨(R u121 Z2938 121),Z6821,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z663,(R Z4357 u124 124),Z663,Z663⟩,⟨(R u1 Z1663 1),Z5267,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2403,Z6017,Z2403,Z2403⟩,⟨(R u64 Z3221 64),Z7096,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3539,(R Z7455 u95 95),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4702,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1946,(R Z5556 u124 124),Z1946,Z1946⟩,⟨Z2598,Z6378,Z2598,Z2598⟩⟩,⟨⟨(R Z279 u78 78),Z3741,(R Z7772 u95 95),(R Z279 u78 78)⟩,⟨Z1158,(R Z4852 u78 78),Z1158,Z1158⟩,⟨(R u57 Z2091 57),Z5725,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2786 117),Z6682,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4026 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1425 96),(R Z5145 u124 124),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2310,(R Z5825 u124 124),Z2310,Z2310⟩,⟨(R u121 (R u90 Z2979 90) 121),Z6866,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4472,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1750,(R Z5300 u124 124),Z1750,Z1750⟩,⟨Z2433,Z6094,Z2433,Z2433⟩,⟨(R u64 Z3276 64),(R Z7140 u95 95),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3593,Z7509,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4753 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1974,Z5579,Z1974,Z1974⟩,⟨Z2670,Z6450,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z341 4),Z3791,Z7846,(R u4 Z341 4)⟩,⟨(R u96 Z1222 96),(R Z4870 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2161,(R Z5754 u106 106),Z2161,Z2161⟩,⟨(R u117 Z2844 117),Z6742,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4154,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1497 u95 95),Z5172,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2348,(R Z5851 u124 124),Z2348,Z2348⟩,⟨(R u121 Z3039 121),Z6961,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4554 u106 106),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1808,(R Z5451 u124 124),Z1808,Z1808⟩,⟨Z2454,Z6162,Z2454,Z2454⟩,⟨Z3355,Z7232,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3651,(R Z7601 u95 95),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z4783 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2012,Z5673,Z2012,Z2012⟩,⟨(R u53 Z2728 53),Z6526,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z387,Z3841,Z387,Z387⟩,⟨(R u90 Z1325 90),(R Z4889 u78 78),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2223,(R Z5773 u106 106),Z2223,Z2223⟩,⟨(R u57 Z2917 57),Z6781,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4241 u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1564,Z5221,Z1564,Z1564⟩,⟨Z2364,Z5966,Z2364,Z2364⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7057,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z864,Z4604,Z864,Z864⟩,⟨(R u4 Z1838 4),(R Z5485 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u64 Z2470 64),Z6242,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3420,Z7302,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3493,Z7384,(R u1 Z15 1)⟩,⟨Z952,Z4673,Z952,Z952⟩,⟨(R u117 Z1905 117),Z5533,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2507,Z6326,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z213 65),Z3721,Z7730,(R u65 Z213 65)⟩,⟨Z1124,(R (R Z4839 u78 78) u106 106),Z1124,Z1124⟩,⟨Z2065,Z5707,Z2065,Z2065⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6622,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R Z464 u26 26),(R Z3984 u78 78),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1388 u95 95),Z5100,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2268,Z5805,Z2268,Z2268⟩,⟨(R u121 Z2942 121),Z6827,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z667,Z4368,Z667,Z667⟩,⟨(R u65 Z1698 65),(R Z5276 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2409,Z6034,Z2409,Z2409⟩,⟨(R Z3258 u128 128),(R Z7109 u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,Z7462,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),(R Z4721 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1954,Z5561,Z1954,Z1954⟩,⟨Z2611,Z6394,Z2611,Z2611⟩⟩,⟨⟨(R Z303 u15 15),Z3757,(R Z7788 u95 95),(R Z303 u15 15)⟩,⟨(R Z1176 u95 95),(R Z4857 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2123 121),(R Z5735 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2806,Z6713,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4037 u78 78) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,(R Z5150 u106 106),Z1447,Z1447⟩,⟨Z2320,Z5830,Z2320,Z2320⟩,⟨(R u57 Z3001 57),Z6886,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4501 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1763 u106 106),Z5305,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u79 Z2437 79),Z6114,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3319,Z7150,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3606,(R Z7533 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4765 u78 78) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1982,Z5586,Z1982,Z1982⟩,⟨(R u56 Z2679 56),Z6474,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u4 Z351 4),Z3805,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1253 57),(R Z4875 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2196,(R Z5759 u106 106),Z2196,Z2196⟩,⟨(R u117 Z2848 117),Z6754,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4178 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1508,Z5178,Z1508,Z1508⟩,⟨Z2352,Z5856,Z2352,Z2352⟩,⟨(R u64 Z3063 64),Z6976,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4569 u106 106),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1816,(R Z5461 u124 124),Z1816,Z1816⟩,⟨Z2458,Z6182,Z2458,Z2458⟩,⟨Z3375,(R Z7248 u95 95),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3677,Z7646,(R u68 Z169 68)⟩,⟨Z1087,(R Z4805 u78 78),Z1087,Z1087⟩,⟨Z2026,Z5679,Z2026,Z2026⟩,⟨(R u53 Z2735 53),Z6554,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3862,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u90 Z1331 90),(R (R Z4895 u78 78) u124 124),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2235,(R Z5778 u106 106),Z2235,Z2235⟩,⟨(R u57 Z2922 57),Z6787,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4246,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5234,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2368,Z5982,Z2368,Z2368⟩,⟨(R u64 Z3169 64),Z7064,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z888 u26 26),Z4613,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1854 68),Z5489,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u64 Z2474 64),(R Z6258 u95 95),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3427,Z7320,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,Z7405,(R u65 Z22 65)⟩,⟨Z961,(R Z4682 u124 124),Z961,Z961⟩,⟨(R u117 Z1914 117),Z5541,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6342,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z228,Z3727,(R Z7738 u95 95),Z228⟩,⟨Z1129,(R Z4843 u78 78),Z1129,Z1129⟩,⟨Z2078,(R Z5716 u106 106),Z2078,Z2078⟩,⟨(R u53 Z2758 53),Z6642,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4004 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1392 u95 95),Z5110,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2290 u106 106),(R Z5815 u124 124),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z2946,Z6842,Z2946,Z2946⟩⟩,⟨⟨Z671,Z4386,Z671,Z671⟩,⟨Z1723,Z5284,Z1723,Z1723⟩,⟨Z2418,Z6054,Z2418,Z2418⟩,⟨(R Z3263 u95 95),Z7118,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3579,Z7475,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R Z4725 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1964,Z5567,Z1964,Z1964⟩,⟨Z2639,(R Z6414 u95 95),Z2639,Z2639⟩⟩,⟨⟨(R u79 Z321 79),Z3778,Z7810,(R u79 Z321 79)⟩,⟨(R Z1181 u95 95),(R (R Z4861 u78 78) u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2147,Z5742,Z2147,Z2147⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6725,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4044 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1459,Z5158,Z1459,Z1459⟩,⟨Z2328,Z5838,Z2328,Z2328⟩,⟨(R u57 Z3011 57),Z6910,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4510,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1787,Z5312,Z1787,Z1787⟩,⟨Z2441,(R Z6133 u95 95),Z2441,Z2441⟩,⟨Z3333,Z7164,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,Z7575,(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),(R (R Z4774 u78 78) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1995,(R Z5663 u106 106),Z1995,Z1995⟩,⟨(R Z2715 u120 120),Z6494,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z366 68),Z3823,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4880 u78 78) u124 124),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2212,(R Z5763 u106 106),Z2212,Z2212⟩,⟨(R u56 Z2869 56),Z6768,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z599,Z4198,Z599,Z599⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5185,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2356,(R Z5866 u124 124),Z2356,Z2356⟩,⟨(R u64 Z3071 64),Z7014,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4582 u106 106),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u4 Z1825 4),(R Z5466 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u64 Z2462 64),Z6206,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3385,Z7280,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3684,(R Z7658 u95 95),(R u68 Z173 68)⟩,⟨Z1098,(R Z4812 u78 78),Z1098,Z1098⟩,⟨Z2030,Z5685,Z2030,Z2030⟩,⟨(R u117 Z2740 117),(R Z6578 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3875,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1338 90),(R Z4903 u78 78),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2239,(R Z5788 u106 106),Z2239,Z2239⟩,⟨(R u57 Z2928 57),Z6791,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z655,Z4326,Z655,Z655⟩,⟨(R u96 Z1646 96),Z5256,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2388,Z5998,Z2388,Z2388⟩,⟨Z3203,Z7071,Z3203,Z3203⟩⟩,⟨⟨(R u90 Z901 90),(R Z4637 u124 124),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u68 Z1862 68),Z5494,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2485,Z6274,Z2485,Z2485⟩,⟨Z3443,(R Z7334 u95 95),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,Z7440,(R u65 Z26 65)⟩,⟨Z968,Z4692,Z968,Z968⟩,⟨Z1937,(R (R Z5548 u106 106) u124 124),Z1937,Z1937⟩,⟨Z2576,Z6362,Z2576,Z2576⟩⟩,⟨⟨Z249,Z3735,Z7757,Z249⟩,⟨Z1146,(R Z4848 u78 78),Z1146,Z1146⟩,⟨(R Z2082 u120 120),Z5720,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u53 Z2762 53),Z6662,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4013 u78 78),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1417 u26 26) u32 32),Z5130,(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5820 u124 124),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z2951 57),(R Z6852 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4412 u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1735,(R Z5295 u124 124),Z1735,Z1735⟩,⟨Z2429,Z6078,Z2429,Z2429⟩,⟨(R u64 (R u56 Z3269 56) 64),Z7131,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3586,Z7481,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),Z4729,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1970,Z5572,Z1970,Z1970⟩,⟨Z2665,Z6430,Z2665,Z2665⟩⟩,⟨⟨Z334,Z3784,Z7824,Z334⟩,⟨(R u96 Z1210 96),(R (R Z4866 u78 78) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2154,(R Z5750 u124 124),Z2154,Z2154⟩,⟨(R u53 Z2820 53),Z6736,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4134,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1472,Z5164,Z1472,Z1472⟩,⟨Z2344,(R Z5844 u124 124),Z2344,Z2344⟩,⟨(R u57 Z3015 57),(R Z6923 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z758,Z4536,Z758,Z758⟩,⟨Z1797,Z5429,Z1797,Z1797⟩,⟨(R u79 Z2445 79),Z6146,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3341,Z7177,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3642,(R Z7588 u95 95),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),(R Z4778 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2003,(R Z5667 u106 106),Z2003,Z2003⟩,⟨(R u53 Z2722 53),Z6510,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3835,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1277 121),(R Z4884 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2217,(R Z5768 u106 106),Z2217,Z2217⟩,⟨(R u56 Z2878 56),Z6774,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R Z621 u15 15),Z4220,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 (R u90 Z1537 90) 96),Z5215,(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2360,Z5923,Z2360,Z2360⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7044 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4592,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),(R Z5478 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u64 Z2466 64),Z6222,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3413,Z7296,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3696,(R Z7688 u95 95),(R u1 Z180 1)⟩,⟨Z1104,(R Z4817 u78 78),Z1104,Z1104⟩,⟨(R u56 Z2038 56),Z5691,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u117 Z2744 117),(R Z6586 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3880,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1346,(R Z5070 u124 124),Z1346,Z1346⟩,⟨Z2243,Z5795,Z2243,Z2243⟩,⟨(R u121 Z2933 121),Z6808,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z659,Z4336,Z659,Z659⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5261,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6009,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3207 u128 128),Z7077,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z922,Z4653,Z922,Z922⟩,⟨Z1871,Z5501,Z1871,Z1871⟩,⟨Z2493,Z6294,Z2493,Z2493⟩,⟨Z3454,Z7343,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29531 ok29531)
