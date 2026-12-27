import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s21567 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 136347495596037) (lf 155659) (lf 155659)) (node (lf 3959808043) (lf 9371864823832450269238) (lf 3959808043) (lf 3959808043)) (node (lf 6510223439) (lf 8117288049742616723476) (lf 6510223439) (lf 6510223439)) (lf 8523800679)) (node (node (lf 112711552835723) (lf 1144009971319816220) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686313) (lf 9371954907919625748556) (lf 11879686313) (lf 11879686313)) (node (lf 136903762043033) (lf 8560081968405024210970) (lf 136903762043033) (lf 136903762043033)) (lf 991329)) (node (node (lf 1253401) (lf 7895990184446622285868) (lf 1253401) (lf 1253401)) (node (lf 33539064504349) (lf 792724802137096230) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690051153) (lf 936845484885524528) (lf 53332690051153) (lf 53332690051153)) (lf 3547567)) (node (node (lf 122056126677134) (lf 8486421103894734667822) (lf 122056126677134) (lf 122056126677134)) (node (lf 14564270279) (lf 8191201122429109239820) (lf 14564270279) (lf 14564270279)) (lf 1958059) (lf 3539325))) (node (node (node (lf 303109) (lf 1035951068658057312) (lf 303109) (lf 303109)) (node (lf 90673421238059478307602444) (lf 9298194941127789690934) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 828743699457835028) (lf 1728595) (lf 1728595)) (lf 2039929)) (node (node (lf 1187857) (lf 1008906378532012060) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 9298194954321929224270) (lf 31339638464533) (lf 31339638464533)) (node (lf 122060556353690) (lf 792721499508572192) (lf 122060556353690) (lf 122060556353690)) (lf 3227927)) (node (node (lf 14563942553) (lf 7600896322462261133356) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705583) (lf 6789068428839538032652) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510288929) (lf 8191327247407931654200) (lf 6510288929) (lf 6510288929)) (lf 3473749)) (node (node (lf 11476983971) (lf 9371981913024715604014) (lf 11476983971) (lf 11476983971)) (node (lf 13893197963) (lf 5903624714399380570126) (lf 13893197963) (lf 13893197963)) (lf 1957999) (lf 139646432673797))) (node (node (node (lf 598057) (lf 1135043454465704056) (lf 598057) (lf 598057)) (node (lf 8707655931444491223180) (lf 1008908577555513402) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761367) (lf 8191291198819703324692) (lf 1761367) (lf 1761367)) (lf 1121531562716496056)) (node (node (lf 11879456909) (lf 1117004865827602460) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669463) (lf 1144052852273938516) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980386013) (lf 990879885126254624) (lf 16980386013) (lf 16980386013)) (lf 3391789)) (node (node (lf 33537051025429) (lf 8486466138791496826924) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161600707) (lf 6936669403027247153164) (lf 14161600707) (lf 14161600707)) (node (lf 129757942939812) (lf 8191345264005464424508) (lf 129757942939812) (lf 129757942939812)) (lf 3424615)) (node (node (lf 100617059377319) (lf 1144026463994478644) (lf 100617059377319) (lf 100617059377319)) (node (lf 121510062301325) (lf 6936723447322287325198) (lf 121510062301325) (lf 121510062301325)) (lf 16040714415) (lf 136348368306228))) (node (node (node (lf 1006739467) (lf 963864884028997660) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 9298276008120105762874) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798002144061571222) (lf 8117414151631694954518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8523604031)) (node (node (lf 46732801187861) (lf 1117010363385823260) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622825) (lf 9298276032309361573990) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 828752495550857252) (lf 140202833862871) (lf 140202833862871)) (lf 3522869)) (node (node (lf 85837127663780156267462668) (lf 6863008546213539004462) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127007486173379) (lf 8560009903114404757516) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835915945) (lf 8560280156475442823248) (lf 136904835915945) (lf 136904835915945)) (lf 3424627)) (node (node (lf 3825541157) (lf 1144037459110920244) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929465358) (lf 6789095454835348815892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2023603) (lf 1135009369000722437)))) (node (node (node (node (lf 1204357) (lf 139646433132549) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 9371873831031705026614) (lf 12550774955) (lf 12550774955)) (node (lf 114912858317001) (lf 7674584206371291693076) (lf 114912858317001) (lf 114912858317001)) (lf 7986798647)) (node (node (lf 7527046280383705464964) (lf 5637570588) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 9372062994310682837068) (lf 3691421747) (lf 3691421747)) (node (lf 1008925627905540248) (lf 990876586591371290) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3547567)) (node (node (lf 2214797333) (lf 1008900880973856812) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860061) (lf 118753900298302) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338137) (lf 7674737344151785357360) (lf 6510338137) (lf 6510338137)) (lf 3260743)) (node (node (lf 10625756950164750401552) (lf 9371873826633658515502) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638012101) (lf 999876089398935564) (lf 15638012101) (lf 15638012101)) (lf 1024109) (lf 3441023))) (node (node (node (lf 1351813) (lf 1135030260460388448) (lf 1351813) (lf 1351813)) (node (lf 103915460059301) (lf 9372080996614564446262) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134419) (lf 7305757411287486660628) (lf 14430134419) (lf 14430134419)) (lf 113643491687329514818043960)) (node (node (lf 5435957263) (lf 1144014369366392860) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 9372081009808703979598) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810525) (lf 7969786161343779700768) (lf 1810525) (lf 1810525)) (lf 3473693)) (node (node (lf 32437539397651) (lf 8486340038001930223660) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685090977) (lf 7674512144379207122956) (lf 12685090977) (lf 12685090977)) (node (lf 123710025212113) (lf 936852081955291196) (lf 123710025212113) (lf 123710025212113)) (lf 3408215)) (node (node (lf 29140078338083) (lf 837769590141796404) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535388921925) (lf 7969660050658608447502) (lf 44535388921925) (lf 44535388921925)) (lf 909359) (lf 1135001672419213317))) (node (node (node (lf 1646727) (lf 1144050653720461432) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 8265105217603160948794) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 8191345242015231868948) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1007675)) (node (node (lf 14027202705) (lf 1035941170838618140) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 9371954913417183887446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 7969930276531855818784) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 51131384569883) (lf 8486511174787770613804) (lf 51131384569883) (lf 51131384569883)) (node (lf 11953832472922519257092) (lf 8117261023746805940236) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 999907975236206654) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359083)) (node (node (lf 127005875298467) (lf 1144027563506122804) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898132676) (lf 7674638246268285353998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7047094321) (lf 139646432870405))) (node (node (node (lf 10403029131) (lf 1135001672419213340) (lf 10403029131) (lf 10403029131)) (node (lf 1071953480082866342) (lf 9371873843126332932172) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1777753) (lf 6493974574551758274586) (lf 1777753) (lf 1777753)) (lf 17114775774)) (node (node (lf 10201768068) (lf 1117015860944044060) (lf 10201768068) (lf 10201768068)) (node (lf 94905178124558541550665770) (lf 792710506875322380) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967038159) (lf 6936768496512700645414) (lf 14967038159) (lf 14967038159)) (lf 3522871)) (node (node (lf 14966595739) (lf 9150404811357684154414) (lf 14966595739) (lf 14966595739)) (node (lf 8486466154191170060422) (lf 792710504392294412) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 893027) (lf 3252619)) (node (node (lf 11879653543) (lf 1144050653250650164) (lf 11879653543) (lf 11879653543)) (node (lf 114912858267791) (lf 7969687075554907602964) (lf 114912858267791) (lf 114912858267791)) (lf 8121131093) (lf 1144016568994218042)))) (node (node (node (node (lf 1335435) (lf 1117010363385823237) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 8265105215404137693238) (lf 11745452171) (lf 11745452171)) (node (lf 123709085573265) (lf 8117315071340380995604) (lf 123709085573265) (lf 123709085573265)) (lf 16712130775)) (node (node (lf 9961448974183116652550) (lf 136347495333916) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550856883) (lf 1144027563506171982) (lf 12550856883) (lf 12550856883)) (node (lf 14967087315) (lf 6125057710773940551712) (lf 14967087315) (lf 14967087315)) (lf 3227913)) (node (node (lf 5973155865) (lf 6863008545114027376684) (lf 5973155865) (lf 5973155865)) (node (lf 68723570745373) (lf 639588117061419020) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510338081) (lf 8560226095687728234544) (lf 6510338081) (lf 6510338081)) (lf 3490125)) (node (node (lf 1319057) (lf 8265105211006091182126) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 8117504218126684389388) (lf 1663051) (lf 1663051)) (lf 8389500973) (lf 138547525812229))) (node (node (node (lf 319495) (lf 1135033558256893957) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 8486421110491804434490) (lf 103915728511117) (lf 103915728511117)) (node (lf 51133264076821) (lf 8191201126827155750932) (lf 51133264076821) (lf 51133264076821)) (lf 136905641238745)) (node (node (lf 3288604689) (lf 1008908577555300380) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930791) (lf 1035951066443415636) (lf 34638441930791) (lf 34638441930791)) (node (lf 68725987057741) (lf 8117396142730743578656) (lf 68725987057741) (lf 68725987057741)) (lf 3211553)) (node (node (lf 12550627467) (lf 9371864818334892130348) (lf 12550627467) (lf 12550627467)) (node (lf 12617973920) (lf 8559955859918876213260) (lf 12617973920) (lf 12617973920)) (node (lf 1013431976714764448) (lf 7674737350748855124028) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227993)) (node (node (lf 11611185315) (lf 927843783054671924) (lf 11611185315) (lf 11611185315)) (node (lf 100344237589254090412032012) (lf 693632412101591054) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523735119) (lf 1116988373152940037))) (node (node (node (lf 1646725) (lf 1144052852743716988) (lf 1646725) (lf 1646725)) (node (lf 34637770711055) (lf 9371909862027747311674) (lf 34637770711055) (lf 34637770711055)) (node (lf 122610110881991) (lf 6493974572352735019030) (lf 122610110881991) (lf 122610110881991)) (lf 139104664395965)) (node (node (lf 10134659219) (lf 117653516222492) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 9372062999808240975958) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364418639) (lf 8117540257918819696672) (lf 69825364418639) (lf 69825364418639)) (lf 3522863)) (node (node (lf 33537319477261) (lf 9371981911925203976236) (lf 33537319477261) (lf 33537319477261)) (node (lf 1630279) (lf 6493974566855176880140) (lf 1630279) (lf 1630279)) (node (lf 1108016365787996358) (lf 8560226106682844512324) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3285391)) (node (node (lf 8486322021408760414342) (lf 139646433132596) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854109071898083468) (lf 8560226076996030562318) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 958515) (lf 1035927976698888199))) (node (node (node (lf 11476787339) (lf 837765192095219740) (lf 11476787339) (lf 11476787339)) (node (lf 1071952929991475342) (lf 1144026463994544204) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106603545) (lf 7674566195271317061658) (lf 48934106603545) (lf 48934106603545)) (lf 1040509)) (node (node (lf 118207768879251) (lf 1135033558256893980) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124557991190806554) (lf 792714904921833492) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827023) (lf 6936804525309719674918) (lf 1827023) (lf 1827023)) (lf 3359035)) (node (node (lf 10403111055) (lf 837765193840148526) (lf 10403111055) (lf 10403111055)) (node (lf 5436416071) (lf 7969786150348663422988) (lf 5436416071) (lf 5436416071)) (lf 811083) (lf 3506553)) (node (node (lf 12416524453) (lf 837769591886659638) (lf 12416524453) (lf 12416524453)) (node (lf 8191291231262545068174) (lf 6051252713483388846100) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7852433461) (lf 1144026463994478597)))) (node (node (node (node (lf 1597603) (lf 1144031961552699397) (lf 1597603) (lf 1597603)) (node (lf 90671650296583557193433100) (lf 8486511180285328752694) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 941365585509941392) (lf 7969786154746709934100) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114783927)) (node (node (lf 113811198713999) (lf 918834384642424860) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550824083) (lf 9150593980134220103758) (lf 12550824083) (lf 12550824083)) (node (lf 14832722075) (lf 6494001599448057430048) (lf 14832722075) (lf 14832722075)) (lf 3244303)) (node (node (lf 10805780629) (lf 8264961094718503436332) (lf 10805780629) (lf 10805780629)) (node (lf 16980091053) (lf 5682263784414951669772) (lf 16980091053) (lf 16980091053)) (node (lf 53332555735073) (lf 7674692312553558081592) (lf 53332555735073) (lf 53332555735073)) (lf 3244369)) (node (node (lf 15100813457) (lf 9150593962542034059310) (lf 15100813457) (lf 15100813457)) (node (lf 1679563) (lf 8191327223218675843084) (lf 1679563) (lf 1679563)) (lf 1941677) (lf 136347495137285))) (node (node (node (lf 1368199) (lf 1144040757645852677) (lf 1368199) (lf 1368199)) (node (lf 130304812884133) (lf 8265069188806141919290) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632852) (lf 999880487445446676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1121531563521933528)) (node (node (lf 10805715087) (lf 1144016568389681180) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407855654) (lf 1135033558256894036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51132995575837) (lf 8117414157129253093408) (lf 51132995575837) (lf 51132995575837)) (lf 3195173)) (node (node (lf 18143888236557) (lf 1035922479140995116) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 5903651734897633214476) (lf 4765294659) (lf 4765294659)) (node (lf 811075) (lf 8117504244514963456060) (lf 811075) (lf 811075)) (lf 3342687)) (node (node (lf 56628540203047) (lf 1135009369000722484) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 7674566188674247294990) (lf 121509793849485) (lf 121509793849485)) (lf 16040911055) (lf 1144009971319816197))) (node (node (node (lf 1384601) (lf 819749693805658140) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122137102) (lf 9371954898024021098554) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609976631447) (lf 7674638250666331865110) (lf 122609976631447) (lf 122609976631447)) (lf 139104597278908)) (node (node (lf 10403111059) (lf 138546787287068) (lf 10403111059) (lf 10403111059)) (node (lf 12416639129) (lf 9371981940512506298464) (lf 12416639129) (lf 12416639129)) (node (lf 15101321431) (lf 8560280130087163756576) (lf 15101321431) (lf 15101321431)) (lf 3391797)) (node (node (lf 51129237020685) (lf 837765192095268910) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393167559) (lf 7674566187574735667212) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908841) (lf 8191345269503022563398) (lf 1908841) (lf 1908841)) (lf 3506545)) (node (node (lf 2751782949) (lf 1144031961552699444) (lf 2751782949) (lf 2751782949)) (node (lf 52232238784527) (lf 8559964871516177481748) (lf 52232238784527) (lf 52232238784527)) (lf 2023669) (lf 1135007170716205110))) (node (node (node (lf 42334217805837) (lf 1008901980485435420) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215841098488869093392) (lf 9371909871923351961676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709622509769) (lf 8560009910810986151962) (lf 123709622509769) (lf 123709622509769)) (lf 1040481)) (node (node (lf 12282159251) (lf 1144052852273938460) (lf 12282159251) (lf 12282159251)) (node (lf 846779546229620890) (lf 81370504740884) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 17114587351) (lf 7674674293757002055728) (lf 17114587351) (lf 17114587351)) (lf 3506491)) (node (node (lf 999887088542466190) (lf 9297996778346138517550) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7047028805) (lf 8117396131735627300876) (lf 7047028805) (lf 7047028805)) (lf 1958125) (lf 3416479)) (node (node (lf 15637881001) (lf 9297996782744185028662) (lf 15637881001) (lf 15637881001)) (node (lf 8781650092016033906830) (lf 6936696429023057936404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023543) (lf 1117005965339246597))))) (node (node (node (node (node (lf 548875) (lf 138546787287045) (lf 548875) (lf 548875)) (node (lf 3959775243) (lf 7896134305132256542774) (lf 3959775243) (lf 3959775243)) (node (lf 5436465169) (lf 8191075026037589147668) (lf 5436465169) (lf 5436465169)) (lf 8523800663)) (node (node (lf 112711552868493) (lf 100059182432284) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 9298194953222417596492) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930377) (lf 846761396502233114) (lf 136904298930377) (lf 136904298930377)) (lf 3162371)) (node (node (lf 1677910037) (lf 8486285994806401679404) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860085) (lf 846773493613166640) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338141) (lf 990888681219276848) (lf 6510338141) (lf 6510338141)) (lf 3195205)) (node (node (lf 1318945) (lf 9371864819434403758126) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 936825693676224524) (lf 15638012103) (lf 15638012103)) (lf 1663147) (lf 3359103))) (node (node (node (lf 565253) (lf 1117015861816655968) (lf 565253) (lf 565253)) (node (lf 97318390292645) (lf 9371981917422762115126) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 7674674278363839266836) (lf 5839167571) (lf 5839167571)) (lf 8121032793)) (node (node (lf 1140973581) (lf 1035927976698888220) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 9371981930616901648462) (lf 33538661720085) (lf 33538661720085)) (node (lf 122060556288154) (lf 7231916398394055458848) (lf 122060556288154) (lf 122060556288154)) (lf 3277079)) (node (node (lf 14564139161) (lf 837764094328520748) (lf 14564139161) (lf 14564139161)) (node (lf 69823216672815) (lf 6936642381429482881036) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510223393) (lf 8560262128882793775160) (lf 6510223393) (lf 6510223393)) (lf 3490133)) (node (node (lf 12013854883) (lf 9298276001523035996206) (lf 12013854883) (lf 12013854883)) (node (lf 1663171) (lf 6124985643284297842702) (lf 1663171) (lf 1663171)) (lf 909415) (lf 139646903238684))) (node (node (node (lf 79791760605869320014184452) (lf 1135043453861691399) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 1035930175722389562) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775720983) (lf 8560226080294565445652) (lf 52232775720983) (lf 52232775720983)) (lf 1121530463204868280)) (node (node (lf 14026940557) (lf 1135019264605519900) (lf 14026940557) (lf 14026940557)) (node (lf 828762948696850582) (lf 8486511197877514797142) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16980353229) (lf 999887084515213344) (lf 16980353229) (lf 16980353229)) (lf 3440941)) (node (node (lf 51129237069845) (lf 9150548925446248644652) (lf 51129237069845) (lf 51129237069845)) (node (lf 945866985711370435) (lf 693631312589963276) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 134155989450916) (lf 8560280145480326545468) (lf 134155989450916) (lf 134155989450916)) (lf 3457383)) (node (node (lf 127005875314855) (lf 1008919572671742004) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306155323533) (lf 8117315068041846112270) (lf 130306155323533) (lf 130306155323533)) (lf 1144045712428351662) (lf 138546787024901))) (node (node (node (lf 1812045835) (lf 1008900880973791260) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221927) (lf 9372062984415078187066) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076770979996205891734) (lf 8191201127926667378710) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 115457101795695841518534718)) (node (node (lf 83572884127876) (lf 1135024762163740700) (lf 83572884127876) (lf 83572884127876)) (node (lf 16711622809) (lf 9372063008604333998182) (lf 16711622809) (lf 16711622809)) (node (lf 15101321431) (lf 7674674287159932289060) (lf 15101321431) (lf 15101321431)) (lf 3408183)) (node (node (lf 85837127663781805736230924) (lf 7527091332868290822190) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023044291) (lf 747674508118507532) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712016073) (lf 8560289163674697580624) (lf 16712016073) (lf 16712016073)) (lf 3473779)) (node (node (lf 7046766629) (lf 1135033558256894004) (lf 7046766629) (lf 7046766629)) (node (lf 114912858300559) (lf 6936669407425293664276) (lf 114912858300559) (lf 114912858300559)) (lf 1728691) (lf 1135009369605242938)))) (node (node (node (node (lf 1335429) (lf 139646903238740) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 1008906378532257846) (lf 11611234443) (lf 11611234443)) (node (lf 123709085573325) (lf 6494001592850987663380) (lf 123709085573325) (lf 123709085573325)) (lf 7986667575)) (node (node (lf 918828891447050372) (lf 117653515960348) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959857203) (lf 9372081008709192351820) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867454570648) (lf 8191246166121964421146) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3383707)) (node (node (lf 5972893717) (lf 1035922479140732972) (lf 5972893717) (lf 5972893717)) (node (lf 33538661785629) (lf 5903597691702104670220) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690018337) (lf 8560181059691454447664) (lf 53332690018337) (lf 53332690018337)) (lf 3391821)) (node (node (lf 1297089471455625232) (lf 1008901980485746734) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564335817) (lf 1044912086343729164) (lf 14564335817) (lf 14564335817)) (lf 893005) (lf 3473791))) (node (node (node (lf 1613957) (lf 1144037459580928096) (lf 1613957) (lf 1613957)) (node (lf 103915460059277) (lf 7600977394952135344186) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728707) (lf 7674692292762348781588) (lf 1728707) (lf 1728707)) (lf 136905775456473)) (node (node (lf 2214731789) (lf 918836583665713180) (lf 2214731789) (lf 2214731789)) (node (lf 93091568007182266614972436) (lf 1008923970718318676) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332555767885) (lf 8117360113933724549152) (lf 53332555767885) (lf 53332555767885)) (lf 3490077)) (node (node (lf 32437539397643) (lf 9297996777246626889772) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685025441) (lf 7969660049559096819724) (lf 12685025441) (lf 12685025441)) (node (lf 123709890961617) (lf 990895278289043516) (lf 123709890961617) (lf 123709890961617)) (lf 3424599)) (node (node (lf 29140078370853) (lf 1008906378532012084) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 8117234003248553295886) (lf 42336231399437) (lf 42336231399437)) (lf 8523735143) (lf 1135001673023848492))) (node (node (node (lf 1187973) (lf 1144050653250650119) (lf 1187973) (lf 1187973)) (node (lf 34637904994343) (lf 8486466146488078221370) (lf 34637904994343) (lf 34637904994343)) (node (lf 103367511405016791359471638) (lf 8560280123490093989908) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2072701)) (node (node (lf 7674638256168252850316) (lf 1117005965339246620) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107986675685179542) (lf 9298194958719975735382) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332690001999) (lf 8117504229121800667168) (lf 53332690001999) (lf 53332690001999)) (lf 3408175)) (node (node (lf 18143888187405) (lf 9150593961442522431532) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931139) (lf 8191048000041778364428) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 1044949469739221054) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391851)) (node (node (lf 127005875364007) (lf 123151745450036) (lf 127005875364007) (lf 127005875364007)) (node (lf 8117504253868195217548) (lf 8117360104038119899150) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 663601) (lf 139646903238708))) (node (node (node (lf 11476770955) (lf 1144008871808172060) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1008918473160163404) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53332287348821) (lf 6789122479731647971354) (lf 53332287348821) (lf 53332287348821)) (lf 17114710238)) (node (node (lf 1237015) (lf 1135030259721961500) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 675621314609987604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587351) (lf 7305703377987562766374) (lf 17114587351) (lf 17114587351)) (lf 3178809)) (node (node (lf 10805764239) (lf 9297978763947629002798) (lf 10805764239) (lf 10805764239)) (node (lf 8486466157489772093574) (lf 7231916387398939181068) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 893003) (lf 3375481)) (node (node (lf 12416524455) (lf 1144052852273938484) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967695) (lf 8117261028144852451348) (lf 131405666967695) (lf 131405666967695)) (lf 8121131061) (lf 1135019264605519877)))) (node (node (node (node (lf 1597579) (lf 1135024762163740677) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 9150548930943806783542) (lf 12550758563) (lf 12550758563)) (node (lf 123709085556937) (lf 792714902438805524) (lf 123709085556937) (lf 123709085556937)) (lf 16712130743)) (node (node (lf 9961593089371192508422) (lf 138546787024924) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12282388643) (lf 8265105228598277226574) (lf 12282388643) (lf 12282388643)) (node (lf 14967087307) (lf 6493992592248802672672) (lf 14967087307) (lf 14967087307)) (lf 3260681)) (node (node (lf 10268893333) (lf 7527091331768779194412) (lf 10268893333) (lf 10268893333)) (node (lf 12685107373) (lf 7674485122781442850828) (lf 12685107373) (lf 12685107373)) (node (lf 53332555800657) (lf 8560280138883256778800) (lf 53332555800657) (lf 53332555800657)) (lf 3408207)) (node (node (lf 15100813457) (lf 9150548926545760272430) (lf 15100813457) (lf 15100813457)) (node (lf 5302231115) (lf 8191291194421656813580) (lf 5302231115) (lf 5302231115)) (lf 7315497005) (lf 139647037456389))) (node (node (node (lf 581639) (lf 1135033558861054054) (lf 581639) (lf 581639)) (node (lf 130304812916909) (lf 9298077849736501100602) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933972254741) (lf 936830091722735636) (lf 48933972254741) (lf 48933972254741)) (lf 136905641238713)) (node (node (lf 5436088337) (lf 1035930175722176540) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930775) (lf 1117015860944044116) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332555702301) (lf 846764695037116448) (lf 53332555702301) (lf 53332555702301)) (lf 3244321)) (node (node (lf 1269899) (lf 8265069181109560524844) (lf 1269899) (lf 1269899)) (node (lf 12617908384) (lf 6493929530858903093260) (lf 12617908384) (lf 12617908384)) (node (lf 1013431976714698912) (lf 8117459208518689669180) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277145)) (node (node (lf 11611218085) (lf 963872580610506804) (lf 11611218085) (lf 11611218085)) (node (lf 100344827939109294114947084) (lf 6125039686479826386958) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523735087) (lf 1135002771930857477))) (node (node (node (lf 1253521) (lf 1144052852877934716) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 8486511182484352008250) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610110881943) (lf 8117288050842128351254) (lf 122610110881943) (lf 122610110881943)) (lf 139104127525053)) (node (node (lf 10403094675) (lf 123151745450012) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 9372081014206750490710) (lf 66524279136309) (lf 66524279136309)) (node (lf 1576312652513853518) (lf 8191327234213792120864) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3244337)) (node (node (lf 51129505521677) (lf 9298276000423524368428) (lf 51129505521677) (lf 51129505521677)) (node (lf 56630687948871) (lf 6789122472035066576908) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365787996326) (lf 7969930297422576746566) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3408241)) (node (node (lf 8486322024707362447494) (lf 1008923970718318644) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1695823) (lf 8191327224318187470862) (lf 1695823) (lf 1695823)) (lf 811059) (lf 1116992771199516677))) (node (node (node (lf 7453250302387237781643) (lf 927837185984806940) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 8265105227498765598796) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 7969714100451206758426) (lf 66526963769431) (lf 66526963769431)) (lf 8523849825)) (node (node (lf 12282175639) (lf 1144040757645852700) (lf 12282175639) (lf 12282175639)) (node (lf 103366643826858) (lf 828743701940862996) (lf 103366643826858) (lf 103366643826858)) (node (lf 2089183) (lf 846767993571999782) (lf 2089183) (lf 2089183)) (lf 3391803)) (node (node (lf 14966546583) (lf 7896044228741662457902) (lf 14966546583) (lf 14966546583)) (node (lf 7047028807) (lf 8117360102938608271372) (lf 7047028807) (lf 7047028807)) (lf 811051) (lf 3187075)) (node (node (lf 15637749925) (lf 7896044233139708969014) (lf 15637749925) (lf 15637749925)) (node (lf 8781587041621250719886) (lf 6125039689778361270292) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16980582645) (lf 1144026464464650316)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144031962022789206) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 9150593966940080570422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1008921229322190992) (lf 8117360107336654782484) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16577781975)) (node (node (lf 13892706443) (lf 927841584031383580) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 9298167932724164952142) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14967005339) (lf 7231871362397781671968) (lf 14967005339) (lf 14967005339)) (lf 3260687)) (node (node (lf 12416393365) (lf 8486322023603420708908) (lf 12416393365) (lf 12416393365)) (node (lf 138551150198956) (lf 5903624713299868942348) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510321697) (lf 8117414170323392626744) (lf 6510321697) (lf 6510321697)) (lf 3375445)) (node (node (lf 1335331) (lf 9298167915131978907694) (lf 1335331) (lf 1335331)) (node (lf 13758980235) (lf 8560262104693537964044) (lf 13758980235) (lf 13758980235)) (lf 16980484301) (lf 136348502523932))) (node (node (node (lf 1630343) (lf 1144040758115811430) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 9150512904345811009594) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974708232082422267924) (lf 1044916484390240276) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1121531563521933496)) (node (node (lf 11879456911) (lf 927853678659469340) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 1144040757645852756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556701) (lf 8191201133424225517600) (lf 68725718556701) (lf 68725718556701)) (lf 3309861)) (node (node (lf 33537319477275) (lf 1116987273641623596) (lf 33537319477275) (lf 33537319477275)) (node (lf 13356277955) (lf 6125012663782550487052) (lf 13356277955) (lf 13356277955)) (node (lf 811043) (lf 8191291220809935880252) (lf 811043) (lf 811043)) (lf 3440993)) (node (node (lf 88859811084653856798556166) (lf 1144016568389681204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301381) (lf 7969714093854136991758) (lf 121510062301381) (lf 121510062301381)) (lf 16040911023) (lf 1144009971790233646))) (node (node (node (lf 1646745) (lf 837764092583575580) (lf 1646745) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 9150620990736868098106) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609976533143) (lf 8560081966206000955414) (lf 122609976533143) (lf 122609976533143)) (lf 139104060407996)) (node (node (lf 12013723795) (lf 139646433132572) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 9298276029010826690656) (lf 16711622839) (lf 16711622839)) (node (lf 15101321423) (lf 7969741127546529169444) (lf 15101321423) (lf 15101321423)) (lf 3424565)) (node (node (lf 51131384569877) (lf 1008901980485484590) (lf 51131384569877) (lf 51131384569877)) (node (lf 127007486189767) (lf 7969714092754625363980) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032807) (lf 8117540284307098763344) (lf 8121032807) (lf 8121032807)) (lf 3539313)) (node (node (lf 3288670247) (lf 1035951066443415604) (lf 3288670247) (lf 3288670247)) (node (lf 52232104534087) (lf 5903651739295679725588) (lf 52232104534087) (lf 52232104534087)) (lf 2007251) (lf 1144014369366392837))) (node (node (node (lf 80999653353768227677749252) (lf 1035923578652311580) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 8486511192379956658252) (lf 11879702701) (lf 11879702701)) (node (lf 136904298930391) (lf 747682204699901978) (lf 136904298930391) (lf 136904298930391)) (lf 1024121)) (node (node (lf 14429642899) (lf 783720896652492844) (lf 14429642899) (lf 14429642899)) (node (lf 102816283967642) (lf 972858890016981012) (lf 102816283967642) (lf 102816283967642)) (node (lf 17114587343) (lf 7231970450385677025328) (lf 17114587343) (lf 17114587343)) (lf 3522875)) (node (node (lf 122056529363094) (lf 918829987132964910) (lf 122056529363094) (lf 122056529363094)) (node (lf 7047094345) (lf 846753699920838668) (lf 7047094345) (lf 7047094345)) (lf 1941707) (lf 3441021)) (node (node (lf 1400875) (lf 9371783759039157452854) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 720657308400746516) (lf 1712209) (lf 1712209)) (lf 8121147495) (lf 1135020364117164037))))) (node (node (node (node (node (lf 548899) (lf 138547391594580) (lf 548899) (lf 548899)) (node (lf 11745468587) (lf 8265069186607118663734) (lf 11745468587) (lf 11745468587)) (node (lf 6510223437) (lf 8560009907512451268628) (lf 6510223437) (lf 6510223437)) (lf 8523800631)) (node (node (lf 774698310208405636) (lf 102258474123292) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 797232803100295312) (lf 9371981929517390020684) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 136904298930329) (lf 8117414153830718210074) (lf 136904298930329) (lf 136904298930329)) (lf 3416479)) (node (node (lf 2214797335) (lf 819749693805723692) (lf 2214797335) (lf 2214797335)) (node (lf 33539064438813) (lf 96763667529776) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690051105) (lf 7674728336952530599984) (lf 53332690051105) (lf 53332690051105)) (lf 3162439)) (node (node (lf 53328528777233) (lf 927837186387722286) (lf 53328528777233) (lf 53328528777233)) (node (lf 14027399365) (lf 972854491232059404) (lf 14027399365) (lf 14027399365)) (lf 130857723052202) (lf 3383707))) (node (node (node (lf 1155205) (lf 1117015861950873696) (lf 1155205) (lf 1155205)) (node (lf 103915728511147) (lf 9298276005921082507318) (lf 103915728511147) (lf 103915728511147)) (node (lf 1761491) (lf 8117396136133673811988) (lf 1761491) (lf 1761491)) (lf 8121032761)) (node (node (lf 2214731791) (lf 1116992771199516700) (lf 2214731791) (lf 2214731791)) (node (lf 93089501971846011145191444) (lf 9298276019115222040654) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 120960373571738) (lf 7305703374689027883040) (lf 120960373571738) (lf 120960373571738)) (lf 3293463)) (node (node (lf 7969822190145161576596) (lf 7896044227642150830124) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1432213954964668462) (lf 666609714825691148) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 106389051217826615441096736) (lf 8560289150480558047288) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3539285)) (node (node (lf 801734203301724323) (lf 9372062977818008420398) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1663115) (lf 6493920524759159963662) (lf 1663115) (lf 1663115)) (lf 1040495) (lf 139647037456412))) (node (node (node (lf 1253511) (lf 1135043454599921784) (lf 1253511) (lf 1253511)) (node (lf 8707709974640019669132) (lf 1135009369000935482) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232641372183) (lf 8117540251321749930004) (lf 52232641372183) (lf 52232641372183)) (lf 1024123)) (node (node (lf 11879587985) (lf 1144026463994478620) (lf 11879587985) (lf 11879587985)) (node (lf 1107986675685277862) (lf 9150593984532266614870) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 139103322218701) (lf 1044923081460006944) (lf 139103322218701) (lf 139103322218701)) (lf 3457325)) (node (node (lf 33537051025421) (lf 9298122878036193493036) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 7674539165976971395084) (lf 1613893) (lf 1613893)) (node (lf 134156257886372) (lf 8560289152679581302844) (lf 134156257886372) (lf 134156257886372)) (lf 3506535)) (node (node (lf 100617059360931) (lf 1117005965339246644) (lf 100617059360931) (lf 100617059360931)) (node (lf 121509793800333) (lf 6936768483318561112078) (lf 121509793800333) (lf 121509793800333)) (lf 860241) (lf 138547391594548))) (node (node (node (lf 1812062219) (lf 1035922479140667420) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221903) (lf 9372080998813587701818) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798002144061472918) (lf 8560226081394077073430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204243271902)) (node (node (lf 83572884127876) (lf 1144031961552699420) (lf 83572884127876) (lf 83572884127876)) (node (lf 1116994424628641944) (lf 9372081023002843512934) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15101321423) (lf 846766894060372004) (lf 15101321423) (lf 15101321423)) (lf 3424567)) (node (node (lf 10805797015) (lf 7896026214343152943150) (lf 10805797015) (lf 10805797015)) (node (lf 7896134315035445444742) (lf 8117315066942334484492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016041) (lf 8191345279398627213400) (lf 16712016041) (lf 16712016041)) (lf 3506547)) (node (node (lf 7046897705) (lf 1144040757645852724) (lf 7046897705) (lf 7046897705)) (node (lf 122609573945543) (lf 693635710636474388) (lf 122609573945543) (lf 122609573945543)) (lf 135256306499762) (lf 1135009369739460666)))) (node (node (node (node (lf 1597575) (lf 139647037456468) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 1135007169977679926) (lf 11745452195) (lf 11745452195)) (node (lf 114912858316945) (lf 747678906165018644) (lf 114912858316945) (lf 114912858316945)) (lf 17114800375)) (node (node (lf 918828891648401540) (lf 123151745187868) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3557187619) (lf 1117005965339295822) (lf 3557187619) (lf 3557187619)) (node (lf 1117012018962432152) (lf 8117504225823265783834) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3178761)) (node (node (lf 3825475609) (lf 1135001672419278892) (lf 3825475609) (lf 3825475609)) (node (lf 68723570810925) (lf 6124958620587021942796) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338129) (lf 8117504237917893689392) (lf 6510338129) (lf 6510338129)) (lf 3440973)) (node (node (lf 1319065) (lf 1135002771931168814) (lf 1319065) (lf 1319065)) (node (lf 15638077641) (lf 7305793435686459179020) (lf 15638077641) (lf 15638077641)) (lf 892973) (lf 3506559))) (node (node (node (lf 122887) (lf 1144037459715145824) (lf 122887) (lf 122887)) (node (lf 103915728511141) (lf 918836584202731578) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728659) (lf 7969840197942238478356) (lf 1728659) (lf 1728659)) (lf 136905775456441)) (node (node (lf 3288473613) (lf 927843783054671900) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 1135024762163740756) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 68725987057749) (lf 8560081971703559094304) (lf 68725987057749) (lf 68725987057749)) (lf 3522845)) (node (node (lf 12550627475) (lf 9371783753541599313964) (lf 12550627475) (lf 12550627475)) (node (lf 12416589985) (lf 8117234002149041668108) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961569) (lf 999902477678002236) (lf 123709890961569) (lf 123709890961569)) (lf 3473751)) (node (node (lf 10773096719422698307588) (lf 1135007169977434164) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 51132458639373) (lf 8191020979543525720078) (lf 51132458639373) (lf 51132458639373)) (lf 7449927759) (lf 1144008872278605868))) (node (node (node (lf 1253509) (lf 1144050653854679160) (lf 1253509) (lf 1253509)) (node (lf 26941189316623) (lf 9150548933142830039098) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038389123694614) (lf 6493947550754970746902) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 114852565098911132447113276)) (node (node (lf 1543675923) (lf 1135020364117164060) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 9371981935014948159574) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825498701911) (lf 8191291205416773091360) (lf 69825498701911) (lf 69825498701911)) (lf 3440943)) (node (node (lf 33537319477269) (lf 9298167914032467279916) (lf 33537319477269) (lf 33537319477269)) (node (lf 13758963909) (lf 8559982881516640485388) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563297027211302) (lf 990910671452045374) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3441003)) (node (node (lf 6715398561535624495238) (lf 136347495596084) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8707800064226900869260) (lf 8560081961807954444302) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13577299093589848621104) (lf 139647037456436))) (node (node (node (lf 13624254603) (lf 95661001654300) (lf 13624254603) (lf 13624254603)) (node (lf 1071953480082866318) (lf 1117004865827668044) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 48934106603593) (lf 6936696432321592819738) (lf 48934106603593) (lf 48934106603593)) (lf 140204243271902)) (node (node (lf 10256632912558071889926) (lf 1144037459110920220) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178124558541550600218) (lf 720657310883774484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 7674638259462424887334) (lf 1827031) (lf 1827031)) (lf 3277113)) (node (node (lf 14966595735) (lf 7527109347266800336942) (lf 14966595735) (lf 14966595735)) (node (lf 8486466157489704943750) (lf 7305703363693911605260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 892971) (lf 3449251)) (node (node (lf 15637749927) (lf 7527109351664846848054) (lf 15637749927) (lf 15637749927)) (node (lf 122609439695047) (lf 8191048004439824875540) (lf 122609439695047) (lf 122609439695047)) (lf 8389566549) (lf 1135019265209892940)))) (node (node (node (node (lf 1335443) (lf 1135024762768031830) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 9298122883533751631926) (lf 12550758539) (lf 12550758539)) (node (lf 123709085556881) (lf 7305703368091958116372) (lf 123709085556881) (lf 123709085556881)) (lf 17114783975)) (node (node (lf 11745239183) (lf 139646432870428) (lf 11745239183) (lf 11745239183)) (node (lf 12282388627) (lf 9298122896727891165262) (lf 12282388627) (lf 12282388627)) (node (lf 14967087259) (lf 6789140497428692369440) (lf 14967087259) (lf 14967087259)) (lf 3195149)) (node (node (lf 12416393367) (lf 819749695819005996) (lf 12416393367) (lf 12416393367)) (node (lf 16980091067) (lf 7969633027961332547596) (lf 16980091067) (lf 16980091067)) (node (lf 6510321753) (lf 8560289146082511536176) (lf 6510321753) (lf 6510321753)) (lf 3457359)) (node (node (lf 1843361) (lf 9298122879135705120814) (lf 1843361) (lf 1843361)) (node (lf 13893214411) (lf 8560226075896518934540) (lf 13893214411) (lf 13893214411)) (lf 2072813) (lf 100064618266652))) (node (node (node (lf 1171591) (lf 1135033558256893959) (lf 1171591) (lf 1171591)) (node (lf 130304007577741) (lf 9371864826031473524794) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632900) (lf 972858889278570516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641107641)) (node (node (lf 5436219409) (lf 1116994970222805020) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 1135030259721961556) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057693) (lf 7674692299359418548256) (lf 68725987057693) (lf 68725987057693)) (lf 3277089)) (node (node (lf 1532059) (lf 9298086849239174463532) (lf 1532059) (lf 1532059)) (node (lf 12349472928) (lf 8117243009348296425484) (lf 12349472928) (lf 12349472928)) (node (lf 1013431976446263456) (lf 8191246184813662093372) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162463)) (node (node (lf 774711505958748292) (lf 1008908577555300404) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 100344827939109294114897932) (lf 6493974567954688507918) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7449731119) (lf 1135002772535476270))) (node (node (node (lf 1384593) (lf 783720896249823260) (lf 1384593) (lf 1384593)) (node (lf 91277957880799342247591950) (lf 9150593969139103825978) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 119311441649815) (lf 8560009908611962896406) (lf 119311441649815) (lf 119311441649815)) (lf 139104597410012)) (node (node (lf 12013707411) (lf 126450682986524) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289750265880) (lf 9150621011627589025888) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1576329145255452758) (lf 8560262115688654241824) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3260721)) (node (node (lf 51131384602653) (lf 9372062976718496792620) (lf 51131384602653) (lf 51131384602653)) (node (lf 98530627489893313900199942) (lf 6936696424625011425292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108013067185733798) (lf 8560226107782356140102) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3457393)) (node (node (lf 8486322024707295297670) (lf 1117010363385823284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232238784583) (lf 6493929535256949604372) (lf 52232238784583) (lf 52232238784583)) (lf 679987) (lf 1135007169977434117))) (node (node (node (lf 1155085) (lf 95663149137948) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 9150548943038434689100) (lf 3288719405) (lf 3288719405)) (node (lf 66526963769429) (lf 8117288053041151606810) (lf 66526963769429) (lf 66526963769429)) (lf 1040505)) (node (node (lf 14429659287) (lf 1135043453861691420) (lf 14429659287) (lf 14429659287)) (node (lf 103366643826842) (lf 846758100450377748) (lf 103366643826842) (lf 103366643826842)) (node (lf 140202699579599) (lf 8191201136722760400934) (lf 140202699579599) (lf 140202699579599)) (lf 3440955)) (node (node (lf 14966546575) (lf 8264979110216524578862) (lf 14966546575) (lf 14966546575)) (node (lf 5436416069) (lf 8191147079233580695564) (lf 5436416069) (lf 5436416069)) (lf 614443) (lf 3219847)) (node (node (lf 12416589993) (lf 8264979114614571089974) (lf 12416589993) (lf 12416589993)) (node (lf 8781650092566125297806) (lf 6493974571253223391252) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2040053) (lf 1144026464598868044)))) (node (node (node (node (lf 106501) (lf 1144031962157006934) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651596) (lf 9298167919530025418806) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1008921229322158224) (lf 8191147083631627206676) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16577781943)) (node (node (lf 13892968591) (lf 100061195714588) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286629) (lf 9371954909019137376334) (lf 33538930286629) (lf 33538930286629)) (node (lf 14966939803) (lf 7969741125347505913888) (lf 14966939803) (lf 14966939803)) (lf 3162391)) (node (node (lf 14563877013) (lf 9371765739143089799212) (lf 14563877013) (lf 14563877013)) (node (lf 34638576148527) (lf 6124985642184786214924) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288977) (lf 8191201146618365050936) (lf 6510288977) (lf 6510288977)) (lf 3391829)) (node (node (lf 11208532131) (lf 9371954891426951331886) (lf 11208532131) (lf 11208532131)) (node (lf 13893198019) (lf 8191345237617185357836) (lf 13893198019) (lf 13893198019)) (lf 16980484269) (lf 138547391594524))) (node (node (node (lf 204817) (lf 1144040758250029158) (lf 204817) (lf 204817)) (node (lf 130304812884109) (lf 9298086856935755857978) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762974726246480931749908) (lf 8191246162823429537812) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1121531563521802424)) (node (node (lf 14026940559) (lf 112155823800348) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730988573316399126) (lf 1135043453861691476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718491165) (lf 936836688792502304) (lf 68725718491165) (lf 68725718491165)) (lf 3227943)) (node (node (lf 51129505521691) (lf 1144008871808499756) (lf 51129505521691) (lf 51129505521691)) (node (lf 14161584323) (lf 6493947545257412608012) (lf 14161584323) (lf 14161584323)) (node (lf 134156258181316) (lf 8117540273311982485564) (lf 134156258181316) (lf 134156258181316)) (lf 3514795)) (node (node (lf 100616656707747) (lf 112155823800372) (lf 100616656707747) (lf 100616656707747)) (node (lf 114912724033677) (lf 8117288046444081840142) (lf 114912724033677) (lf 114912724033677)) (lf 17114718415) (lf 1144009971924451374))) (node (node (node (lf 1646761) (lf 927836086473162780) (lf 1646761) (lf 1646761)) (node (lf 97318524510375) (lf 9298194943326812946490) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076798002144061571270) (lf 6936804516513626652694) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1139544861982818492)) (node (node (lf 14161207443) (lf 1008923970718318620) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297257) (lf 9372063005305799114848) (lf 136901614297257) (lf 136901614297257)) (node (lf 17114603743) (lf 7674638258362913259556) (lf 17114603743) (lf 17114603743)) (lf 3473717)) (node (node (lf 51131384569869) (lf 1135002771930906670) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023060679) (lf 8117288045344570212364) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016103) (lf 8191327260602071187536) (lf 16712016103) (lf 16712016103)) (lf 3359091)) (node (node (lf 7046766631) (lf 1117015860944044084) (lf 7046766631) (lf 7046766631)) (node (lf 52232104501263) (lf 6125012668180596998164) (lf 52232104501263) (lf 52232104501263)) (lf 2007219) (lf 1144014369836744758))) (node (node (node (lf 81000833945388945089052676) (lf 1116988373152940060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702697) (lf 9150593979034708475980) (lf 11879702697) (lf 11879702697)) (node (lf 123709622509721) (lf 792718200973688858) (lf 123709622509721) (lf 123709622509721)) (lf 8389599329)) (node (node (lf 14429905047) (lf 7527055302971760164908) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 1044916484390543380) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 7305757426680649449520) (lf 1843297) (lf 1843297)) (lf 3162431)) (node (node (lf 122056529363086) (lf 7896125293534955274286) (lf 122056529363086) (lf 122056529363086)) (node (lf 13490512069) (lf 7969840193544191967244) (lf 13490512069) (lf 13490512069)) (lf 1941675) (lf 3473789)) (node (node (lf 3154485291) (lf 7896125297933001785398) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412365) (lf 7674566191972782178324) (lf 53331750412365) (lf 53331750412365)) (lf 8121147479) (lf 1144027563506122757))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138547525812308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 9298086854736732602422) (lf 11611234467) (lf 11611234467)) (node (lf 101553310987325458780586000) (lf 738671706910261268) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7986798679)) (node (node (lf 918813498284261508) (lf 113254932578332) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 9298276018015710412876) (lf 1466419) (lf 1466419)) (node (lf 1117015867454570696) (lf 972862187813453850) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3514795)) (node (node (lf 3825410071) (lf 837764092583641132) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860077) (lf 972880880249536572) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690018385) (lf 8560172052492199690288) (lf 53332690018385) (lf 53332690018385)) (lf 3227975)) (node (node (lf 1297054836503805968) (lf 9298086850338686091310) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14564270277) (lf 990868890009976844) (lf 14564270277) (lf 14564270277)) (lf 1941613) (lf 3408255))) (node (node (node (lf 1220741) (lf 1135030260326170720) (lf 1220741) (lf 1220741)) (node (lf 97318390292621) (lf 9372062982216054931510) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 846758097967349780) (lf 14430134467) (lf 14430134467)) (lf 8120901689)) (node (node (lf 3288473615) (lf 1135007169977434140) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 9372062995410194464846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122059885199514) (lf 7674638256163890004000) (lf 122059885199514) (lf 122059885199514)) (lf 3326231)) (node (node (lf 1269787) (lf 8264979109117012951084) (lf 1269787) (lf 1269787)) (node (lf 12685090993) (lf 7231790286609372577804) (lf 12685090993) (lf 12685090993)) (node (lf 123710025212121) (lf 891816085010497596) (lf 123710025212121) (lf 123710025212121)) (lf 3359063)) (node (node (lf 1351717) (lf 9372080992216517935150) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 666610814337318926) (lf 1679437) (lf 1679437)) (lf 909391) (lf 1008900883457245228))) (node (node (node (lf 1384583) (lf 1144050653250650117) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488437388) (lf 1144016568389894202) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151174) (lf 8191327227616722354196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1040507)) (node (node (lf 14027071633) (lf 1008919572671741980) (lf 14027071633) (lf 14027071633)) (node (lf 1107986675685277846) (lf 9298167937122211463254) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138553499295948) (lf 8191246169420499304480) (lf 138553499295948) (lf 138553499295948)) (lf 3506477)) (node (node (lf 51129237069837) (lf 9371909854331165917228) (lf 51129237069837) (lf 51129237069837)) (node (lf 46734412161093) (lf 7969687071156861091852) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 990899676335603774) (lf 1892455) (lf 1892455)) (lf 3539303)) (node (node (lf 127005338427555) (lf 1135020364117164084) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306960629901) (lf 792711603903922190) (lf 130306960629901) (lf 130306960629901)) (lf 860209) (lf 138547525812276))) (node (node (node (lf 9597722763) (lf 1116987273641295900) (lf 9597722763) (lf 9597722763)) (node (lf 792729753094504590) (lf 8265069198701746569292) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 9076798001593970114710) (lf 6125039693076896153626) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114775790)) (node (node (lf 10000416900) (lf 1035951066443415580) (lf 10000416900) (lf 10000416900)) (node (lf 1531963) (lf 9372081032898448162936) (lf 1531963) (lf 1531963)) (node (lf 17114603743) (lf 7674692301558441803812) (lf 17114603743) (lf 17114603743)) (lf 3473719)) (node (node (lf 10805797007) (lf 8264961095818015064110) (lf 10805797007) (lf 10805797007)) (node (lf 8486430125394151096454) (lf 6936768482219049484300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129196200) (lf 8560289168072744091736) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3539315)) (node (node (lf 11342766245) (lf 1135043453861691444) (lf 11342766245) (lf 11342766245)) (node (lf 131405666967751) (lf 7674539170375017906196) (lf 131405666967751) (lf 131405666967751)) (lf 8389599349) (lf 1144016568860000314)))) (node (node (node (node (lf 1204363) (lf 1008923973335646294) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 1144014369366638646) (lf 12550791339) (lf 12550791339)) (node (lf 123709085573321) (lf 7969741118750436147220) (lf 123709085573321) (lf 123709085573321)) (lf 16712130791)) (node (node (lf 1171471) (lf 126450682724380) (lf 1171471) (lf 1171471)) (node (lf 3959873587) (lf 1135020364117213262) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454455960) (lf 8560226083593100328986) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3211529)) (node (node (lf 5972959257) (lf 1144008871808237612) (lf 5972959257) (lf 5972959257)) (node (lf 68723570810909) (lf 6493893502061884063756) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332689952801) (lf 8191291214212866113584) (lf 53332689952801) (lf 53332689952801)) (lf 3457357)) (node (node (lf 15100813465) (lf 1144009971320127534) (lf 15100813465) (lf 15100813465)) (node (lf 15638143177) (lf 8191246158425383026700) (lf 15638143177) (lf 15638143177)) (lf 8389501005) (lf 3539327))) (node (node (node (lf 188423) (lf 1117019159478976517) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 8265060181606887161914) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327672078421) (lf 8117414150532183326740) (lf 64327672078421) (lf 64327672078421)) (lf 136905775325369)) (node (node (lf 5435957261) (lf 963872580610506780) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 1144031961552699476) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 6936804522011184791584) (lf 53332555767837) (lf 53332555767837)) (lf 3178785)) (node (node (lf 1269907) (lf 8265060173910305767468) (lf 1269907) (lf 1269907)) (node (lf 12617973936) (lf 8191020978444014092300) (lf 12617973936) (lf 12617973936)) (node (lf 8302034753247350751392) (lf 1044938474622795836) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3490135)) (node (node (lf 95119098552483) (lf 1144014369366392884) (lf 95119098552483) (lf 95119098552483)) (node (lf 100344827939109294114947140) (lf 6125012664882062114830) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449927727) (lf 1008901983103090734))) (node (node (node (lf 1384581) (lf 1144052852273938437) (lf 1384581) (lf 1384581)) (node (lf 34637904994319) (lf 9298122885732774887482) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441748119) (lf 8559982887014198624278) (lf 119311441748119) (lf 119311441748119)) (lf 139104664527069)) (node (node (lf 1812127763) (lf 1144027563506122780) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 9298276023513268551766) (lf 1515577) (lf 1515577)) (node (lf 69825498701903) (lf 8560226086891635212320) (lf 69825498701903) (lf 69825498701903)) (lf 3457327)) (node (node (lf 51129505521685) (lf 9371954890327439704108) (lf 51129505521685) (lf 51129505521685)) (node (lf 918844288368394372) (lf 6125039685380314759180) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 999917870841004094) (lf 128108608413863) (lf 128108608413863)) (lf 3457387)) (node (node (lf 8486285992611741450374) (lf 138546787287092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898132620) (lf 990869989521604622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 958547) (lf 1008906381149601846))) (node (node (node (lf 10403045515) (lf 819750793317302300) (lf 10403045515) (lf 10403045515)) (node (lf 1071953480082833550) (lf 1135019264605585484) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 66526426882133) (lf 720660606935629850) (lf 66526426882133) (lf 66526426882133)) (lf 8523849849)) (node (node (lf 10256777027746147745798) (lf 1117019159478976540) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178115550791936065562) (lf 747678910258659348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114587343) (lf 8117360117232259432486) (lf 17114587343) (lf 17114587343)) (lf 3309881)) (node (node (lf 14966595727) (lf 7600896323561772761134) (lf 14966595727) (lf 14966595727)) (node (lf 4899528773) (lf 7674638245168773726220) (lf 4899528773) (lf 4899528773)) (lf 909355) (lf 3473785)) (node (node (lf 11879653541) (lf 7600896327959819272246) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092566125297862) (lf 8559982885914686996500) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8389566517) (lf 1135019265344110668)))) (node (node (node (node (lf 1597587) (lf 1135024762902249558) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 9371909859828724056118) (lf 1417261) (lf 1417261)) (node (lf 1008921229322191048) (lf 7674638249566820237332) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114783959)) (node (node (lf 13892722831) (lf 837769590141796380) (lf 13892722831) (lf 13892722831)) (node (lf 12550824099) (lf 9371909873022863589454) (lf 12550824099) (lf 12550824099)) (node (lf 14832787611) (lf 6936714450018637217824) (lf 14832787611) (lf 14832787611)) (lf 3162383)) (node (node (lf 14563877015) (lf 7896026213243641315372) (lf 14563877015) (lf 14563877015)) (node (lf 139100906021037) (lf 8117206980551277395980) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555800609) (lf 846777889176649784) (lf 53332555800609) (lf 53332555800609)) (lf 3490127)) (node (node (lf 15100813465) (lf 9371909855430677545006) (lf 15100813465) (lf 15100813465)) (node (lf 13758980291) (lf 8117540246923703418892) (lf 13758980291) (lf 13758980291)) (lf 1941709) (lf 123154362794012))) (node (node (node (lf 1237127) (lf 1135033558995271782) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 927843783457488954) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762089264516544363790356) (lf 990873288056487956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136904835801273)) (node (node (lf 9731956877) (lf 1135009369000722460) (lf 9731956877) (lf 9731956877)) (node (lf 34638307581975) (lf 1144037459110920276) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725718556749) (lf 7969840204539308245024) (lf 68725718556749) (lf 68725718556749)) (lf 3326241)) (node (node (lf 18143888236565) (lf 1008900880974118956) (lf 18143888236565) (lf 18143888236565)) (node (lf 103366442483872) (lf 8559964867118130970636) (lf 103366442483872) (lf 103366442483872)) (node (lf 843875) (lf 7969930291925018607676) (lf 843875) (lf 843875)) (lf 3318163)) (node (node (lf 1368103) (lf 1035930175722176564) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 7231844330904412749838) (lf 114912724082829) (lf 114912724082829)) (lf 17114718439) (lf 1135002772669693998))) (node (node (node (lf 1646737) (lf 94561490010140) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 9298167921729048674362) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804250415255) (lf 6936723451720333836310) (lf 135804250415255) (lf 135804250415255)) (lf 139104597409980)) (node (node (lf 14161191059) (lf 136347495596060) (lf 14161191059) (lf 14161191059)) (node (lf 12416639145) (lf 9298194964217533874272) (lf 12416639145) (lf 12416639145)) (node (lf 1576329145255452750) (lf 8191345248612301635616) (lf 1576329145255452750) (lf 1576329145255452750)) (lf 3375413)) (node (node (lf 33537050976269) (lf 9372080991117006307372) (lf 33537050976269) (lf 33537050976269)) (node (lf 113812943986883) (lf 720652910354235404) (lf 113812943986883) (lf 113812943986883)) (node (lf 1108016365720617126) (lf 8191327255104513048646) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3482023)) (node (node (lf 1384489) (lf 1135024762163740724) (lf 1384489) (lf 1384489)) (node (lf 44535523106831) (lf 8117243013746342936596) (lf 44535523106831) (lf 44535523106831)) (lf 111830139851395718072385586) (lf 1135007170581987382))) (node (node (node (lf 42333143965709) (lf 963865983540641820) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288703017) (lf 9298122895628379537484) (lf 3288703017) (lf 3288703017)) (node (lf 103972048137830297584074776) (lf 8191075029336124031002) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 8523817057)) (node (node (lf 118209782161559) (lf 1144050653250650140) (lf 118209782161559) (lf 118209782161559)) (node (lf 103366643761306) (lf 846758102060990484) (lf 103366643761306) (lf 103366643761306)) (node (lf 14967038159) (lf 990883183661137958) (lf 14967038159) (lf 14967038159)) (lf 3473723)) (node (node (lf 87971266216078) (lf 9150422825756193669166) (lf 87971266216078) (lf 87971266216078)) (node (lf 5973286981) (lf 8560081960708442816524) (lf 5973286981) (lf 5973286981)) (lf 109412288176133264657432618) (lf 3375485)) (node (node (lf 15637815465) (lf 9150422830154240180278) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092566125265038) (lf 6789122476433113088020) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2072821) (lf 1008919575289135182)))) (node (node (node (node (lf 172037) (lf 1035951066443415557) (lf 172037) (lf 172037)) (node (lf 90673421238057828838834188) (lf 9371954895824997842998) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1008921229187940496) (lf 8560081965106489327636) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16577650871)) (node (node (lf 7600842263877932630150) (lf 963870381587218460) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 9150621001731984375886) (lf 33538930286613) (lf 33538930286613)) (node (lf 122060556353738) (lf 8117315077937450762272) (lf 122060556353738) (lf 122060556353738)) (lf 3211543)) (node (node (lf 12416458905) (lf 7527109346167288709164) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705591) (lf 6493920523659648335884) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287299617) (lf 8560226100085774745656) (lf 53332287299617) (lf 53332287299617)) (lf 3424597)) (node (node (lf 12013838499) (lf 9298194936729743179822) (lf 12013838499) (lf 12013838499)) (node (lf 1695947) (lf 8560280119092047478796) (lf 1695947) (lf 1695947)) (lf 15906480301) (lf 138547525812252))) (node (node (node (lf 598033) (lf 1135043453861691397) (lf 598033) (lf 598033)) (node (lf 6936768500368374268044) (lf 963872580610719802) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400518164) (lf 8117504222524730900500) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9187586568371679461560)) (node (node (lf 10805715085) (lf 1008918473160097820) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 1144050653250650196) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 972865486348337184) (lf 15101305037) (lf 15101305037)) (lf 3375405)) (node (node (lf 15944730714125) (lf 8265105209906579554348) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 6789095450437302304780) (lf 13624729795) (lf 13624729795)) (node (lf 134156258181284) (lf 8191327249606954909756) (lf 134156258181284) (lf 134156258181284)) (lf 3408231)) (node (node (lf 127004935774371) (lf 1008918473160097844) (lf 127004935774371) (lf 127004935774371)) (node (lf 130306960662733) (lf 8560009904213916385294) (lf 130306960662733) (lf 130306960662733)) (lf 17114718383) (lf 123154228576308))) (node (node (node (lf 7379454317793767374980) (lf 94563637493788) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 9371981919621785370682) (lf 97318524510351) (lf 97318524510351)) (node (lf 8191327264458147414166) (lf 846759197478977558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 1035945568885194780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 9372081019704308629600) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843423) (lf 8560081973902582349860) (lf 1843423) (lf 1843423)) (lf 3506485)) (node (node (lf 85837127663781805736280084) (lf 1144009971319865390) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393151171) (lf 8191075021639542636556) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835915977) (lf 8191345275000580702288) (lf 136904835915977) (lf 136904835915977)) (lf 3391859)) (node (node (lf 3288670245) (lf 1135030259721961524) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644900102929465414) (lf 6493947549655459119124) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023635) (lf 1144014369970962486))) (node (node (node (lf 81000834017446539126980612) (lf 1135002771930857500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702673) (lf 9298167931624653324364) (lf 11879702673) (lf 11879702673)) (node (lf 136903762043081) (lf 7674638252865355120666) (lf 136903762043081) (lf 136903762043081)) (lf 1024097)) (node (node (lf 7896026202252887867526) (lf 783720898799976492) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064504365) (lf 846759199962005526) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051161) (lf 8191201142220318539824) (lf 53332690051161) (lf 53332690051161)) (lf 3350935)) (node (node (lf 122056529330318) (lf 8265060175009817395246) (lf 122056529330318) (lf 122056529330318)) (node (lf 14027399367) (lf 8117414146134136815628) (lf 14027399367) (lf 14027399367)) (lf 1958091) (lf 3506557)) (node (node (lf 3959791659) (lf 8265060179407863906358) (lf 3959791659) (lf 3959791659)) (node (lf 5436465229) (lf 7969714097152671875092) (lf 5436465229) (lf 5436465229)) (lf 8121147447) (lf 1144027563976278094))))))
set_option maxRecDepth 524288 in
private def p21567 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbae32482ea85df1924177464d8c8a1932331c6470cc5372e0f38dca9b9b00e46e6408581820212071c02701c536c60138db08477030c11d4d9780d236ca0e6c0390399073e01c81ce83a300e40e841d5807207521b4c03b06d10db601d836c86cf00ec1b3436580760d921b5c03b06d50cfe01d833e83a700e40e9465d89861972045c0250115021e012808681cf009c073409f806a027a341c0271b2d03fe01b80fe81130094044408d804a0232072c02701c906d601481b4869f00ac1a740078d06001a6c1c36906821792214c4270852006a38bc717196a147465b47178a46148469b46878b56152a1f0c6470b620f8433186870e2d31262718d8285bf0b7c62444cd9cc2133c2668a949cc32a6c2688ac69afb17d46be853c8c87184423085db0c79190632085d90c852e1e5c38c370296330272fc381070e0d0a71bc4831c6d2d2609b814b1691397608b81150c79396e242853498930b7402f4b9d973a053c0a98b2e973b31240a58b9c9cb32d5c5fd815919812eb66208bad07ae30f272bc61305be03cc16347dd86420c743ee46f18a6e16bc30486f09c8f184c7234e55832a0cd2378c1b90a951a2e34586f09ca7176c227863c8dcb1bd43b686e50575394636e86c58eae1b126b9cc6917ea04fc5a84c67840235ca5a7cc67169e04fc5f94e4f844a161238ac7570e29331661d8b8b02963312726cb4116aa04fc6364b41826e052c5a04e4b85361792724c64904020c741744d9b8d9e1bda366cd9b0bad09662d7860903721b3412c4e4785b60b12722c2db0669390e308847b0c71390616d86130c7538fe27285349c7b16ac2a446918ed21a440214e3b822a017a71cc10f0a420ddc398c18b0e6211da34ec7730d3938de242805e8ebf1de43af85d69c6b0624711ce230d4138ce359818a9c630c0c4934e2f921e0c0c4964e2d8f7a19cc3d74e2b819a03ba6e2c1870d2b371434a4e298c0218245144e2785160a3c4d64e258eda1b923b0c76d0ec2175a36cc7790db11a5e3b986968e631cc4711c7690d6538863a186f69c3f0c74514472d8c0e111c39685489c3b1dd434a40c58242031402f4e1b863e0c844b54e198d2a1dd434f4e178e3610e270ac6f30dc5384e05e805e9c23048c02f4e0f8c2a16dc3334dfd9bfa199a395c76d0e551d2e2d383ff0aee1d2c1ef4e0d8192017a37dc7010df5382e13d82688e871d5c3a14e0989ce19aa6ecc5771bb21bda703c31b06653756324831f1ba938166c687769bb714dc6ed4e0386a61522700c2f30bba195a1fec4b30b2601e41fe4dff8712017a349c693008535b62c18213042a35b23a5c74b0ef21c4a377c7370ddd1a2e34586be9bfb17841794dfb862a36926f5c3151bd51d3e3a785769bd7196c32c857d1bd537e626086591bef176c24f4de98bc60a5c14c8de9094d353e2188d4e939b17b44e64df5841e0bda6f3cde70b0937ce04e83f489170a4417a4487890e016c2454df1826a378a232c61f01fa0b3222fc4650bbe117a1d0c3a1073a006a2a6c5370a99199630b86649bdf07b40f3853e832f065c16c83308e931a2c3a485769bdb138c29a4deb8bba0bca6f4c3a30035379e1cd8397003537963a087889bc7109427684a68e1f1d5c3874dc18b1a0ffc1c9807907651b462cf8dc08d9717dc2ca853e8d0b187c07e82c684b714dc2bb874b0d0a1b2c39f878704b615341ee86628d131a2436846cd8a961b343a0c76d0e81378610082529bbf07f413a82529adf35bc2bb4ddd863236926edc3530a991cb63a187570e5937663ab874e9baf16041794dd5851e0ba26e9c201051e0bc26e8c423088d373e212861f09da03f42334d158b96171468a46cf8eae1b3a05cc0b901760cd26e6c1cd0b7607426e5c039039a16ec6d64dc98c260b6c31f46ed85aa010c37686938ea21a4a6e3c2950bca03741634085804a08c40424dc58eea1ac26b4c4250941035e055818681ab035c06a85e481d3009c07443ed8c3a35a21f2c3ed1b860dac1b483e506760f226e1c37d06fe0f221f6c3ed067d370610485849b7f16e41ca85849923076c0ef8c908477009411d83c3011136de01c8db69b7b00e40f5805e81c7034c08d80e29b7736bc0438db9840a167c1cc85849b6f074400c83689b6b00ec1c1805e999f171c2e58cce9b6708dc6d74db181a6038a6d7c02501091ae63ba86b89b5b079c01c819d03a136ae01c81e903a51c163b987049b5318346d344138826017a6d3c5bf0ccd36962ca85f70cad368e17082e300bd368616d83309b3f0e3402f45698ad219343bb868b0de21d7417485730bad15a62b4856d1b3b175c1748d9b8ec21db437a4d99826a36226cbc0d101cd365602984889b27108c23584469b2317041fc4d8f825e04cc00d4d71884a35c425383a306cd36363c286f0837b0a4c16b81bd0589362e0c680f302fd106e0c880ca882f105c02b841a87fb0ff41c983b29ad735ac2534d8984120c4c17b4d758b2635d26c3c0e10871361618a86570afa0bca6c1c0fd08c136061cc84a48cbb166c1cc865d1aff176c2524d7d870e18e2274c42509d20e7c24f4d7b884a13a46bcc39f094d35de3c386f38ef21bca6bac079043d35ce14582e89ae30e7c21284a69adf1de43a5478d851e0bba3c1c7850f051a1e343878c9adb12946b5c42b085a006a6b4c5bb0396155a19fc33f06d9) (ReplayFast.packedGroup 6 0x9b27b4c1a305353d9e2cc853c9ecb045c22a80fe99eb0e042464ce9873e0fd25e2c19d03692f065e0824f04a233a25e0cbc104962f140ba8cfe978333d40ba8bc09ec707a40fb855485e70a5c10982f29cef155c73b85509ec315140f9853c9ebf37c407f4f5d8b2e0d2c2a24f5b823a36c27acc60d0ccd3d5e06380c906653d5616b8e9b03e206927a9c037006a06027a8c1351e9f37a47a54f4d873212fc2514f4b826a3d2c17d4de98bc637a27a5c583042608546b54f498732127a6b6c613058d1dce29b87728937178c248849b1ada0bea7a0cf411e773ca443f8f3b110219ec43e8f4789ce3ab27a2c5c507bd3d0e2de84fb0cd93d0643c867f10fe3cec6fe88809e7f185c3344f3d8be638aa6f4c4a7074a37a279dc67910f23ca4338887e9e73109422e42c983920b2279bcdf1026a160c17d4f35826a0bd2799c3991bc53cc609a8ef49e5f13646dd4f298bee3ca2796c61b0aa11dae3b586289e57063c23e85349e53165479446bf8e921afa270c4e10b6d3ca626086549d6f184c75b4193832639ba793c615069e0cec22e4f2589ba19b2791c2890d1d3c6e2ae863e90db3c6c4364f21859e11a431e4f1f86a61cb278ec1ff05d13c6e2f888749e3306740e64f138bbe18fa214c6310c561792078c015001e03c421440d581aa3c4a78bc0ff01b7037406d85e484d316ec13443d18af215fc1e643cb87a215ec1e543b9878e0ee42c24f15852e084c17c4f1382320392788c5990a7d3c3e08a81eb057e0b92780c4c306351de61c78f0087ef1de41fb4f0d8192107a785c3c1083d3c260fb86409e0f0e0c1b54f058c3219a21e1c61d0b76072c2a942cb876e0f0c2c242c3859617841614f038e861d32780c6370acd3bfe03480869dfb03540734efb8aba16d277cc05308313bde31b83349deb0e7c27884a69daf0e8476b4ef38c260b126ffc02b1bfd3bc621284609ddf11ac69bcd3f1a6e143c65b4eed8d9a1d5a3b5c68f0ed53bae05380a5194d019603280929dd302cc0548bb49dcf3b9c4f485f1157d3b9e2f485eb13a110a621484609dcb178c2304ee38402095a2dac37d0b693b8610385849dbf0474074428d80f2058a0d4c28d03520ab276ec46b01c23b6e21184389db316e40e485569daf16e42c24ed58a8a069c6ba4ed38b66198a768c6db05513b3e07082a89d9b078c3494ecb862a122a754c5ed1d513b261078da70bc20bea763c3111cd317b47344ebf85223afc7604ec585ea0bdc2f085810ccd3b0e070843c859b072c1664ec18c32199a75fc58105f53af60d383450a893aee2ce83190cad3a6618187569d270c4c7494dfd862a3a646fe86569d7318646d34eb785b617cc31e4eb58526073a759c20504d93ac612283c50a89375e334866b0bc2375a73fc5f51cfd3a9e2f785911d4d3abe38e87289d5b183433444478bea111a755ce6104d939d62f78e748e3317d438c4ea98b1e1932753c30d0c993a9629b86090ec13a8e10a82f69d431a3c3bb4e9f80ba01642474e9d851e0baa74dc1eb03a537f62bc857d1bf93a662ec85dd1bae199a74bc053083d08e611c85849d2b16642a24e9384120bca748c06b1b5d3a3e08f805e9b770e646dd4e8d88163a2e25f85329cff183c73f47198aba18e230ac33d069d16de30a85b70cd91c0638087189d1312442f24e7f8aba37be2a885550af216ec6f78e7f03993a1e2dd85509d0b17cc307855d0b2a36946b8853f06320b84741c19f03693a0632687230efd111e307855d0c7218ec23482e1088e0d442a885550af2373473fc19d0a7d39f619d83649cf70e3c2a84e798906157c31c4e7783da073273ac30f0c9939ce2ca85f70ca935f62b18d7c869b165c1a6853c9ccf16547334e718be635c41c7863c9cdf104429a4e6d8332368a735c26d04de08340e84dd3841e0bca692c6270c463492690cdd31a4139a62c8864c9ccf17dc29e4e658c221204731c5f50c79398613f827d00bd394e23486409c7b16fc3354e2b8b36130c32a4e038c2e369a6efc59b0cad19962de86649ba718946b34dbb897e127a6b8c5f30c75319e141828100bd3126212849e969308041784b4183ee159a3c6c60d0f0b16f433647798afe0fc22dac33b06d1096e2da825a8e970e4c3a545698c8a15a2396c5370e591dd60128dba84b314dc12c47738c0e380a1f2c03b07c91db601d8d708d0f14dc34347698c3e31223b3c5df1ca51d960a78b488ec705345a047578c92319a3aac02f1c551d4629b8e3c8e9f16a46ef473d863a374a176c64905d9152629b8548835b00840d6434980460d2203fc01d00fd01ee00e807a80fb007403e40ef805e03ba076c02f01d902460168090812700b404941bb806206ea393c6490f190d5601983548a9714dc2a546c18ef21b02385c7790e151c763bc871c8d1f1e1434747098f0a1c9a36ac7510da91a6e3a8869a8e0f1d4438446bd8ed21af2350c7690d411c063b487068dd31c0437446e18e021b82364c7010d911ab638086ac8e5f1cf439747238e7a1c8a388c73d0e211aae39e86aa8e731d5c3a747378eae1d5236dc76d0db51c7e3b6871e8dff1bfc39c46bb8e6e1aea381c7750e05001e3b980068e6b1dcc39a46fd8ee61bf22ebc7670bad1d763b285d68e9b1d8c2eb468f8eba175a2bbc74d0aed010e34780428d1b1a3402142e98c920ba2178c64905e1)) (q (ReplayFast.packedGroup 6 0x150c1be833b0b2e0d3a5c3cb871cb2053c0a98b249cf7123467a8e7a9f9315fc2534fc781860f5a134c1cb04d10b3630e82cc9f8b00dc01a817e9f873e3c29e83831ec33d842b3853c9f83123408b8123058506d67db805d071206d429f4fbf8b1a08727dec599045a14fc2a2838916813d3e09a84df1e9d1136305853706a6360c3ae82b70e5e11327ddc4e51f7302740be4fb78a8a3d840da4df38b8237ca7dac20f05f53ece034808a8dcf0ae412986cf0dcd3ec604b83f694db08340e281a49277235c536807912753ebe25084a3085a3eb61d2801a9f5307240d24f9d88560e8c24f4413882a104a34ac6490d291da623d84250ed13cbe2128f2e9f0b15e42ec86669bf3196c2bd8df88d7f09d40fe86bf043938062ce82091c011e0636487809e8306541994f1d85160bfc78e4eb1859e0cba12dc64704b5360e29b8f849a4b165c758474b8076360a0f2c58b0e9503c606781e4809b0134078477983f21de2690cd251a413cae1478fa8858304541604e8d89c63caa0c9c4e5032539e63078e788737136c7464073873601ca78cc1f91f3915b61cf856c8ee716b43b94ed98c3a3b62763c4bb1d8d3bae0548eea9dd302d477446878c021a1a3aac1030ea91d4630087508e7b192439e48719e8221c2332c0670cc9079e0f38f1880e302ec0384e7d86fa39f26e5c19d1b953eae2e0809d04e13ea60ff831f05d13e9630e85569eab0e3c2474e1183ea38427a5c1ef03693856061808c9ba70e2c24642c185820b9430880fe9b87017402d81cd002a03fa6cfc5f50a7d353e23d845e87e717041f94c8781820f5a36ac0c307823bfa006c00d069d1ad636a86b4988f18442334c35817a027a5e9c1f71b3d2f0606481f705092eb6063841e97330a3c15e8e1505d129be2ba856f0e2a1d0c1ef85c50a910ebe1c983ae939f39d41448ea08ecf176c2ef863c84df117c308876708b9099e137858104cd095e2d482568f0b15741e1473389f628e2266c5950cb50f265e083c8896706c40d244318b2e0f3a040c291010110be1488dd2817f02fc1ebc0691b5d03562598195095203540de83991f56177c21784bb117a0f5a217c3991f56177c0ca8671117a2ada1fcc5e309363d2a040c2db058d01ce040820b00e50f5e0ca867111d906f60de88d3096e22fa0dec4bd097629aa06ac195031a12a441388eb156a20a425c8a7f073231247d58ac70bb610842f185df01aa06f4264816902da13cc278849b15be2a6c52b85b107ae165c7d243d78c060f5c50e82c706520b6c56d89df08de0c040708c2c87af191c147831f0cc61e241eb8af9186a10bc3b043d7828610c464341bd895206544758ab5097229fc1cc8fab0bbe176c06a842b085a178c6248829104e06340c884a31e96059c0998a570036311c1eb805f07f2273c0de8a1d063e1e14266873307e91e166a78c3887f320a420e878515be1ccc1fc8d83037e0d942b0867515b51cce2c085b90b823d5433a863d15b50fc62668ade87af176c0ca88eb097229fc1eb838d06990f5e02e85df032a2b1c47584b914fe20a40c6819109521ccc6e183c907e237fc54d8fa915b611bc1eb84cd139f19a456f43d797a635741eb8d568e6723ac25c8a7f095215e42cf866d07ea36bc56f8a9b079613341be8bad02b210c45cc44b3832a06340c884a90e6612cc25a84af100a201c537839918922ab47d585db0bc6177c216842b01aa3ebc2518f4b0266006c4e78c4789123e941c583871783167c6d783ca939f177c25784b5139e2a3c3c28fac939f12bc25984b514de12a426589cf1f522af42398c4702b634fc1948d20939f132c2ef85e3100e20140c68191139e017c6ff8679071a2b041e485790cd9273e52281f703e607b40d289cf041a081c180898d06362f046964faf89e63eb633c8ac09f53177c2ed86388e6712a439984ad0956230c1cc8fa90bbe3eae2528169093d3ea625688bd1f4f19e447c4fa589120e2c1c383c8989313b462448bd89e619a2399c4a911b212c445e83991f4a13cc3994fa5893e177c33487338ce6236a23bc6930e6611da7d1c05d00b212221b2c3651f020da203ec061014601f27d0c5970a7d001600281ac8ddf0ce43774f9f8702017a0c4c18900f93dd60618f74848f14b4090848e847f08fc2be82469f3b048c31b82e49f3704fc71a4f9987060da27cbcf6703693e561e280869f27048c31b838f09193e4605f80869f1f0cec1be834e9f1b0e1c2444e3580c601f2377c37106a907960828e3501dd041e0fc805e81db041c0f280ed05aa1bbc3524f8b80ce02dc0434f89833e0a6a203c37107aa101a7c3c05300ae123a7c2c75f0e7e1532000c00100f93e0e2088e369f0316e42a94f7f80d601b42c24bc583ce2f12044c05500ba0224009834e8ccb02dc6d744f589ea19922b6c4f1093d088602c805b0a9e159a10cc2190ada08827bec36b06da015c009809e9ef704740724d9580ae3652719c1f903e214fa12fc0b11c6501c6038825f013d367e0648d9e8ec71d8c58c813b16453de608180cd01d909160148025048901ee031807a9eef01640744f758782021a7b9c1230702123a7b8c6a301dd1a5639c86f705dd046608c80e885d70bac0af86ab0df1034e06980e683131a540c44f6f812e0fd208dc11b01d13c2e0618f0a9c671a447194f6d819210727b5c5790afa) (q (ReplayFast.packedGroup 6 0x14c46e985328447088c11785849e4714dc78186f09da31d0c3784113822603fa70bc30b03fa09d47ef4e0584020c1403c827505d21a2c7df48278402209a700cd8d0ead37de2dd8f2c9bd337dc32a4d7b85a62c26070830105512bde211876085e30a3c178425984b22b5a413c2e91c0a193232fc53715b117f62fe865f104e19ec50e8dfd0cea287a4edc5e91fc9209e32f89db1bfa19ec41388291f85276e32f8f1f062a380433a89e105120b4c416882b0cbe3c7c18a85e9129e23b483180e106162bdc1548af50dae3c8c2118de915911dc602982848ed703844ef435f86be0d0a337ced10ef5118e24784628cbf1dac2fe866f0cea287c7078a190bf6197c8148a11084611bc45085f70b2a36947398ebb1c560bf4254891913fe1dc44d5476b8cde197c2fb8d7b1b4a40a473984a905fa3aec707828f0bfe19242f4876b16120b4c07082a90dba1b7c3a1872313b614dc2ad86f11c2e41ba584c28f0bfe2c2418e903f12b51dae707828f0bfe19242f488dd11ce2234211846f0a6e156c169876a9af719bc2ca85f70bfe19d432f88ed1af62b24211846f1b4a39cc75d8e2b05fa12a44a789e115021dc60ff80e10ee135ee33a866f11da17dc32f828f0bd236947398ebb1c560bf4254894f13c22a040ff82d301c20aa436e86d70e1e36346e08d7b0e4d37be29e8f8f1bdd41be81f8990a0cb22f42ec86570af213cc3354d7b9af62a726efc399098637dc6ef4d9d860a3caa584c621090e19242f489d31212108c23781ff1b391cce0dc86f51c4a0ae2333c7890cc5197e33785fd0bd227d42ff8b090cbe383c529855b2052292423787331c7a25d437887430cce1dbc16986288e6711bc21185a30ab6132439683530e652c2633a8a588cdf2c2483285fd20de19bc18e867b207e266a226c5ad089919be2fe866f063e19ec56f506d884a129c8368d68961317f48328f1f161241be33d8a1c961340a47078b090c9217a42ff828f0cf62b1c56b84230ebe1b8c39f906f133638f42ad84ef0ee62a6a337c66f14393c7e33d8f1ea0df17fc0dc86f10c4a0ae239ec73d1c421bc2836c399098d41ae25d83090ad141a613381ed1cd5419e08a80fe8cdf19bc50f4b098c42121c29b8b0908de2b0a832c67b14ad418e06980e705320bd282fc64903fe3f6a82cc399098631227edc3931fb541560dc900c9bd304d42768de91e6d3f0e2798f509f2316f427d866a9d971c8c21c4667936a37f44f045fd8bfa377433345518c3a15426a9c0691f2117f62fe86750cce18846a98fc320561884243866713c229644a78ac901c20c2c765831508de034c6164fc38b2a17dc71590588bfb19d482a82fd0cce16542fb86211aa63f0c82c8e73095240ac4a789e115022b240ff80e1084611bc2fe87709f87417c3334d538cce16542fb862111da18647a18e2b2052383c4638417117e121c46e88e71f860ffc1a9846f1aa5418638e873ea0bf17dc715477180f217a421c87210e4a1c8c36286ad0ee235d47ef8163034e09cc0c1853f066a15641678628a0bb17f470b505b9f1e373a1a3c34704bd41668228dcf01fa3e3c7e18f730a7a153c1614e178bd2108c237868f1c2d196e2ce865aa0af02742e08df30b0609b282acda50ccf19ec3338f1f8cea2b7a333c67b0c32199c3348e0f0b4216f42648ad70ab62a6c8148ac7084611bc78f4d9d96123672829c18306693ee62788fb8a0a302740bf504f86960d0a7d6cf9d1f5a127a826c5ab0a99276e2f489db158603847f2504b84020bba134c20504f609a2824c1e90509411e53f83ff1535410e82189bea08b187c21280fd09da118214ac2930529410e1ff89c2a08304d481e503f89e638f2251c39f09e2128a81ec4ed1ad140ee25c88ea9af7049c6bd5039813a099a81bc09904cd40d609a8fb48ba7192437985d2a06705fc0bd806f013d01fe03080a300fd40c61c3848ea05f0e0c22f502d8bb6119a814c617205140ae30c88bca05313e433450278eae266a7eac4f3026a3f522e9c5d30ebd40961ca83cca047055c59c4f238bfe3c8a810c02b005215127f2c4231fc90f3e1cc83cea03f12dc25d88c48ad30a3c2f68568a03b12fc7f44fd189ca3f422a8c5b90aa1406e2f686452033108c7f345d38ae6174c1744569884615a280bc47b1de3184477850158bea3eda789c5db1e25404e09f8b5c88ef0ddc23b4fd188163f42808c60f0aa1403e2ee85e10c7d15a630585688aaf00e401d85568e9f06e43a7500d8b46156c2fd854aa01716642a04189804600741da406380c602ac09c8188a013007c011843c8d6f1bfc35b50078dae14dc303868e9fcf14dc7f34a6d852629b2725c0170032392a802c7230dbd400e1ff83aea0030e7c6f94fff89be128a7fec7430ee53fee04a80ca9ff31c8c3ae4ff78a6e16b439c4ff5884a17927f9c4d91e713fc627180fd02f50a5614a801a9fdf1c4436f4fed8b820e7c2c24feb83960b127f4c4df1e9a3e746c74af395e61a3a7f3c6070ec13f9623784389fc700a4012823e867b0cf41c4834e9fc319940be4fdf80f2164c10e4c7d982631f409f8b689fbb30bc5bf814b19713f6e2c987389fb316bc5724fd782ae056465c4fd585f616042c1866d0bbe129a7e9cf7f010d3f461ca8df29f9f03040464fcd8aba183c2a94fcb9f6e06d41a74e598bea157473f837d8a7e) (ReplayFast.packedGroup 6 0x128c54c456b80261c4403a88e909720ec41a286ab074e0bf41da83b307220e4c54c856b0b3208dc4ee854501c2176c52d81608ad73ecc25143b58b0e163c2c98adb129617dc11b8544836b23a44ee80e103aa295418081b5010e014c0748c2a87630ed42b583b0836b23a40ea8a55001e039c4ee830101c230aa009c1d514aa004c56d81b5060627722b7ce0f039d094e2d486f10372171c12941b580262b6c3388add0e26252c5368999040a382c0db81b50b021d1437c81d514aa35bc6d38e0f05d217642fc8ad51b5a15bc2a585591e2106d653681b5133129b62c086f903aa295453690808e27160437c81d514aa07fc1748713133229b6190848a8e271be42c081d514aa07fc17481b514363cac24541b580262b6c75c8fea802723a40ea8a5513ba0c042c086f90e260bbc09380131c560e642618d7e8027369418c894b0b02075452a86f911d227741808ebf1cee2b7419089990e260bbc093831f14361b1c53e80791fbe35d42e581a714da17dc2ca81b50a8a3f2c30a8ab30026005c77a80e10116039c20b8b288e27075452a81ff0e253afe37c81d514aa277478e87129cef277437c81d514aa39dc78e894b0632419273bc1d51ade29522c0c1d514aa0a2c4ee448b9ade2b7219dc31d1c9206e46cd825283ab0cec4ee81351d7e37d44cc848b14362b540dc8f1503aa3f0c6cc894b0b0233ca411c1f905c9160618588e8867704d475f848b1bea366441288231e2a0bd417b85dd0bc20a642be8581042a3edc73b833b00353afe09a831515b63afc7648fea9d7f428c3be86cf026a3f0c6cc894b13323d1456e8ebf1c1e286c3a78ad4a1470c5456d88e91b32428c4a54f45862a3d12109c29704260bea6edc4c7170d16b62d68ddaa1473b1c55950a187460d0a7e1d0a115b620944118fc31fd5428618a8dfd15ba42844cc832314360a4479a50a1862a04d46fa50978be20384156508d897a163c73a4e0b8b7e382a7f5c67115b93d163388ada8cb70c6432d4d6f89e63faa389cddd129515de2d683530a6e15dc6b787410e263d143b94feb9c7a3c144cc831d143511d623a8add08d62b427e4c17b00de05fa7b7c40d1edd0876360821c8cdb3f243364edb8af20fba2ffca650bfe28a276ac1351b01297e1cc8d8f1bc512ae25584af118511d623a85fc94bb11ac76d497783fe1c9a4b4c969063e25da52dc12709491c0627283f68ddf131c2b646cd8c8e0a3c3668dd4880f1bbc380840684af09d412b4a5381921062525c2850669290e1cc84a6946317742ec8fea936f139c334498989ce3c12494c5a70b522622459c38106d1041e1c681068f1b0e7c6c846ad8d5a294c7948a5c8d5b290c459878d095e1ab4518478d94ba424471584f30be6425c52f46ada11a292c3c68a5d148611ac21185f7136e17c407084390e4a1ab432b8ebb05fa24a403c8a5b0a46058a52dc0790b2617c407084390aeb1c8438786c5076a0ecc1a285751da91e362bc86790d02297c7ac8a5a89f713ec3c64a5d94ba428433f8a52a14319c452f84e70cf63ab452d509f85b6184c31e509b81e60b641634dbb89be36ea846d08d21363ca4529509ba052426a84ec3bf041a3fb284dc67914bd426614485f10ebd425e33b8a5aa12b048402f838121270e2c1fb508f834e1b2a846d02914be19c452e41a183d2068412e81cc80c30184048508b8be61952833c231190d41365a9815917ed3b2e76586dea02f1b2c5e28552a0030de41a44fd782963f5a026c04500993f963018fe49f7b18048264fa989b2405a746c4f1200138ce1498fa8939f17bc4e742e78cf63a342ff862105ce0abc2798e3d0b6e22f433586810bb2177c2bc857f0b7a17f42539067032a04bc18d8fbd066a38cc6e982c12065419e26e8e3d205238240ca857f0b7a22f419983310bbe129c0979067200b40cc05d817e9d1b17fc6f4908a8bff17fc8454d7b86020c1448745ff9e5219d447c85ff151612e47468ad313d603846bd900513b53a368468f290cea23e42ff8a8b0972188417382af13d635ec36e86d70e1e1b146c68e49134e3a344ab831b03fe3f7c1398f409d1b0654545858b0b3209ec1029073066a2aa46e9839307fe0ecc03a824103660b9402d84191d194236794867511f2415618089ea973b2e7466b8c0302b22d7a792ce491c424152399c28f0e6639226f4c4dd0982423432a8de90bb215fc792508d89ba15e42bd8f250bbe127a796c5cb1fbd2bce07f800f01b2027c0be45ffa116423c33d908b211a0b4c2f486750bfe18841478649032a131447c80e11af612fc79784df0dae08bc7968ad30a6204742118af2a11b19ec846908f211542461cc859b098637a2847c4e70cd2177c6dd508d8cea27ac261859b073237a426f908a898b1314739508b8d0217f2844c2ff12ad3be602d8ef8a10f16fc7044fff824e3ffa842c033005e112a810c59520410e967d9808b074a378a6c8c09d1b21420e2558a8a9c930a3c724508184020ba283fc4c709453f6e2d88fdaa0fb16ec6dc507b873e136c25350799d7a35d239cc64903fe163439c5077824e3bd283ac7870de636726fcc4c11bf141ce04e827b0b823aca7ddc1951f7509ae2c1826aa0e3156c3b9506f8982272a3bacf7f0ee9418e0ca85329fcb16c426886629af717a41478d7a9e5b08bc09185309ba7015402982e4845f)))) (q (q (ReplayFast.packedGroup 6 0xea47d788510b1217bc18187a70c9900963da8faf07523e44428804b0f5a08fc41580251d4e202c25b8fbf0fe500961d48f9110160ea40048f910f7600943f382010efa1b3c02587ad04ea16a43da823f10563ebc42887771b1a3a64272830305160bbc093819502fa023c12a81b70fba3fc440d877b203620ec2dc8fcd1f69012e7c883a91f5e214433d8805109100961d48f911f5e214402580250cfe20aa11fcfaf07522ffa025c3a900121eec1398275047e1eb2012c3a91f220094015804b07961fca025cf910f6a012c7d783a910a200243dd83130f5a1e8c3c0908c80970ea47c88faf10a219ec42485890c8a00243dd85a90f6a0094015804b047e1eb418681fd160633ec5b383ab075a1d243bb8ea680970024025804f0d7d08fe0128029047d1ed67d787c507521f2c33d867f0f823d1c3df47a79f5e0ea442884bb0f451e760a5813716790cee100833a8eb706e42b546c986421d5a1d4c67100120ea47d787b4875319d433880090096013c7d7884107521afe4028284875319c433a884107521e9a217cc1316d2052c65043a98ce219d442088330ce21e743e2858b0cea21042d28647004a00a401582751296385c03c86c915d22dac35f875b075217342ac842e8faf17cc75d47818f02385a11fc313047d1eae518863c885f17d42a140278bea3a52004cfeb1f5e27742fa8e950fda002465787ab0f8a1f8c4cc8027004a1e74070807909722cb42638fc309be2cba004cfd50fc627740048faf0fae10bc3e2879d01c22054419c8050f5520563ce8027004a085c18d8b2300f21e9e2fa8e950fd9196607e82c2801340044cc8fb7055e2774004800b053620543d585f30cb213043d348159f5e2664147831f0fc62774323802900561f142f88f1d0dea17d42a1855d10663a9421084230bca184440a50019f6e3ebc18d47a78cf21e9a7dbc80513b93a56014802b0b2e1512402c02900563a523f1c9991f5e19c4402442f8f8a0bf421787e305fe3edc3d549dd93ba3fae338899893bb26647d789dc8d9b18143664c739b9a099a5ffc67f10a12d6e5ff8b5b027e31ca657c3131f6d325664a82a3195d26664cc8da91fd53fee600901318e93fae7d78feb0f453a562fa8e949fd700940148feb0f5a081413d859904813fae428880b09761f2c18780e11332009c012800b0056085c763877d0efe1c3c355867f105640542be85970fe601e46e0816116461ffc093831b20f6178c17d4999a07e21247d789989fc72c8c5fc813917c53f567d787e29f8719845924fbf804a00ac1e54fb784f63f8a7dac67b10913ebe2fb9020800b00148004f9f8176412235ac6b503153d8609682991f6909e612682789e9307a41614e239c46061a7a2c2271d213c8e33f88b69e3f18247914a439486131a01fc1211ced00f601e803f1e3e03ba79bc33906a93c7e351870706a91a4e1b9869281e304e40784e35827238d26ffc1f91bfd1ad635a82789e2b19ec55a4ed78ce22872764c6750f353afe183864c9d63108c21e40ed856603b273bc38b091138be1e08e149c2719fc50f4e0b9be627ac4dd8309112937ce6f9830f060229926f9c8f9060622e26bfcd7f14ca42244f545ff8bfe2b026efcddf11b623e425688ec9bbf377c55b84bb15bd377e25a84af1581361618e8a649aff38bc18683071375073e0f681ce896312b42588a709adf19ec5314c518b46169c5514c2985160c0c1534b898716107252aca5500252e1647b89e901c22afa57bc9eb11f203845604add91ee19ec47c4adb93d619ec4f44ad585223cda562c5c718a12ace60e8661182529f633a8abc94db29f452dca6d14b6004a53eca7d153319e40094a7d8cee3c7a536c68114a9296e33f8ae694ab17f455b4a1b8716384a4eec6751081266633d885092971e7418587c491d30a446c2466f8cde1932412c1911ff519b62ec85db0cd9185e30b89b68e6710947a447138092011424445ad9be616b46c846f99f3a363c7d7466d806e00ec23343cb897e102c1e5465d8c3e0a4c2f245b7826a3f542f085e30cd9167601d8f9e867716bc19d4581859e0cc419a827b0635122e11783e58bbe178c84d424382962dea0eac31d051e378472482b904e60bf4758406b970a14245c4401383aa29542db848b0b022b6c37c8ab300d6252c53e88e900f2075452a83050b6e0c844cc80130e221aac25c89dd01c205840b1812703063ee46e08a9880d7075452a85b70642266418f8a1b0b022b6c2ce8319040a41cc13d82691532090c55983e500d629f21f2c58115b62acc56a88e903aa295426190591bbe19744ee80d3158a0f9418080e106a630a22dbc58115b616dc37cce2b0b0217dc56d45b794fa16dc4a589dd11d201e40ea8a55060a07fc2c08adb00261c4478e86f70d8a3efc6ba85cb034e17dc2ca85451ce60d1425483b080d70ffc03545b78b02377456d45ad86fe0da22c7c60b0be22bda2c0c8e903aa29541848feb1ade13cc8158e3d0b6e286c4cc8ad51c92080437b86cf0e86094a2b5c6070b5913366c68e48876b180433141b58c121cca045cf1d00eb35dc7f2406b80261c444128075004a0e9c47484b907620d140da84c70bee16546d28545076a08dc1d9808d01160e4c02b8011001e01ac54c8ed71ec106d6009871100ea23a425c83a70ad6133456d858f036a0ecc06183931dfe) (ReplayFast.packedGroup 6 0x1fec3ff82a5066a1fb405d87b306421f8438082910e950a96234880308460aac15287fa855716ac1a984d10e590a963c887dd0332200c23485ab0c021ffc152875106a213947d842a58046007c39f87410e3a1e2402786630952132429942199006108c30086470a6e0862135c8030846191c2fa8e410faa08663e18803051217c4347871b1075026626e881f1e52009404c864105c60b842fa8e410faa06244098791032a064c3fd83530f321ecc10c81eb0fda02547b582671b5a367a10cc2190477137c29a4219803a008c1c2837f0a862e3429e8f97002208ea0c9c19509ca064c3e985348133062440985ab0bea007401085590ac6026431e86130faa065413587fb0ee61e6439f87b30d823954139827b06621ea417e821884d7065400e802309ca14c429a84a907f6102c3f583b10b161c443ac85cd04e6395204cc791059e0b6c17181eb0f861f5414487910042007c0c987fb0ee61e6439f87b30db21fb404c41898bea1e4423d86111c8618f43e185630aca0b3c16d82e303d61f9c3ea82890f220084011801f09c6064c29885350ff612a420987f30fd6040c38686db01330a9417e8f40804b137440f80230ce206547a387930bea0fcc2b28099103211ec30884e30c7a1f2401285310a6a1ed417187fd09521f6c20982890fe209ac7f78102813317d41f985591e8e162404c88091e8e065421d87fd09ca0aac29885350e4212a41fd840b0e1e06243f8443b8bda008c00f87730e7e1c7475884a909be14c204cc5590046007c234809910121ff42f684230ee6418421d43f39e8e14dc72087db0c12390c40c87c90512202421185ed0c8a008c00f868f0dae1c6c1358e5308750aae2f68023003e1e84758426b8042007c16787c90bde0aaa04cc7930aca158c2ac85a30c8a14dc011801f08d2121423d86370fba1ffc40488190bda108c21d86070e421c6c3a1868f0a96152414381b706a220043dc85c10fda026413583f290031bc477987da8fa7103c0f540258bea11ec30886390c7a158c2b282e3004a00ec3e987c0804b11ec6a7819300491fe62ac85488fa71f9c73747b58c260b6c31e85dd0c820654722909b0fe614d23d8c469059e19023ccc3230f691376794883f09ba2044814882e89bb207c4a587f910023ca441f8969108e1e6439087430ad6137471e87b103723c143e947998bda008c00f879892d33ca4338883e8f333ac425d879892973ca441f882f125316f4704484f8c223fca424c1b71c8d20ee011801f08d211ec21d8423102520e67a3884e9063136429847a1901212ec3d0482f8ce2211a40fc83b106220bc794881e905f20bc33c8838905f212441788518c1a22f2424c83b106237a4340881e90830bf46d2421f855a394410f48158b3e0e6425f8ee1102920ee41d867f103d20ee33d8671105e3d1c41c40098012286a2cec0090b391be600486f89067002452f482b80124252414c0091ea10a560048294904f00246c7482580123eb240dc009203920560048fe8901700247a744138012104a402c0091c211ffe0048f8287f300241fc47f380122f4a24dc00909351fb60048e608fcf002473647e38012319a16fc00905bd1f760048e36874300241d047cb801235aa3e2c0091b791f060048db48037002400d405f8012017a3dfc5e10c791ed60dc87b48f7725a4191832113ed1ed62b58de51fc9063e0c78e5a8f5b10ac212836c8adf3ae42b7427980120e2c70641e3814e09e2002c1e30009009e14580268f4f17f478a4363895e0d8a3d1c5ef18511e362c88ebe84ff09fc41244ad872a3dba255c4ad095506d618e81b48b9f17c42e7478586de3cda005c38100151e061308f9e884f13c43c6435f884e0d7a3a4c5a5125101860518060838309f40e082668d7f19144e7425b8c02096a2f3c6471fb5173e1458b088b5317c476741038b16400a062c009071e07dc06240038206033422280031ee1144e188830d11290d8e2f88edc85830d8c16044658ce220a2231c6750025116e33f8852809317cc022803b006e01242ec85db08c5116601d8037084a311a1aac51319990b06004829508c90afe0048dc71bcd07ae0048da2820f00240834093837a23aa001c69b0e0e024c001835481b7002415f81eb022a00e40be82c1039a07446e6860f01b603fc22d84590bca37dc14d855f041e3aaa160c2bf022a07ac00a81a3058203fc22c85e485bb0b74779405580ae01542b344b78012177c31c876703f23a3a21fc2c31d6a0b1a21bc5e70bde2732086c10d0a22062a1e5cf4d1f150eb60558e348757093c1268cf687532f2c5e1824b179d086e2c681fd04ea086a12ac67f158109160108ecc847f10141ff8a3880a32a5c4a383fd11c9013e21f85cf086d00ae004805f1c2207dc31d40298b761e147e68bc51cb1009600480371c75002e22a8f65002e0da2004c009001600a401585431f0a1502005c0091c1e002c015804f00a2159c0128f590af24052013c5ef004d012e1818e9906761bdc2e38ed0804f0c0c4134025805200ac0278051100a16642b3854080130ea401287ff00961df439b8faf10a2162400487bb0b5200a4015867b1092009c3f983ff100a17d43d6854304ea15642e6402787523ebc428867b004e2122025c3a90f6a202c02587e7047e1eb410483130b32091211fcfaf075221443d38ea68097)) (q (ReplayFast.packedGroup 6 0xd8a4bdc679149125de33c88be92db180c211864701c217c42d486d70e121a3c29b8af90d5a198422349698cf222c24a0ccc1186e04dc64441d183460742027c04f137d242e02789bc86d30c7445440178e96005c1b449058a463102464c28b051e26ba44dc05d083d21ce4648873036a226a480c941036a240247dc8fb121624140da89068f430a2c3d048bf851622fa4b3c31d064228024b1c13f02722fea092c18d0249252e05d805e926f225433c888c8dcb0a3c30286e51d3924c633c89ca925f00dc01c82c2923f40a455b491383fe1b7436f86c50d563f7c146827320a520c6260883091fb1bdc36288e99e5a061245fc28913e907b601c81ed00bd22ae04e8e6a907703842f885f31ae218e416784691d9616a206dc26701b605da3eac2891e3d19762f98e2b0cb90f6e1ed804e8cbb16543088d7d1b4a0c543eb85f3084a3fd43ea865d20b640523eac0171f960d3c3ea48398cf226d2417c67920dd207e2118ff91d61206633c8918902719e443148118cf224da404c6791211200e33c89be85e307fc178415782ae0544601480182ce0cca396c411081e017a121c24316ae32cc0ab8bfa8487090c0a6872c8ffb148c2908d5c8ff722fc1ff88c68ff30c8c438468b8d161c9a3facb811862052c65d47f1819a03b23f5c05700ba0a1211fc23f145e100451547e78fce172c2e38c8e8fcf31fc2e28c808fb7172c69847d39eae107a3e4c5c71a1d1f0e3dc87c306a6284418f8ac88f87281418f8a9c8f73286418f8ad88e9f19e452047398c2240bc31c45d58baa296450f831d133917562ea8975064627d22eac321063e259a2e8c5d11a76144465a45d18a1a148c65d43db8fae1f4c3eb83db12621f5c33c892e87b70f6c815891287b70c7c18e87c8809f1f5c12987870de6013c78e892f05160f6c3eb86f31e3a41943dc43db85fa420447e8da90f71013e12987890e3e013c2ea85d1051237ec4f68eb708d239cc2548a2d1b0e22aa027c7d70fa6094c3c486db0e3e17cc1ed8eb70fb611a42ca8da51ce60bf42548a2d009e22aa1edc4fb07b637ec35643db9bf6094c3c586cf145e27b43a7867907b513ee30785f30b2a138c2ae82db1bdd0ae630282b887b737ec51a8da912d9094e1ed82530fae1faa129c25307b613ec145873889f737ec27d8a348e73094c1ed873909f62a1239cc7c30e72094c1ed84fb1e3a1bd436d871f05fe17cc2ca8e730fea12a453c88c50c221f9c50087f11d6d1fd6462836314e11f9e78e86f51c4a1b6c38f82ff0be616546d28e731afa12a446287e70c7a1fc62348a71009f038484b8ebd009d1f9e3fa8609059e0c9c0f581b50572260c0db90368fab067c2a2473984a60f6c27d8a8084a70f6c3e187d70faa0bfc0ff8f1d0dee1bd436787430e3e1b6c33c85a50fd629ec29b83b50e7213241c885950fce184c4ff825312fe36447f6820d1f1e40523f3c8bf1ce612a42ca828b0be61f9c53547eb8b721f823edc5f311d11f5633c8dfb145d0f6e2f987d514ce1f6c7f28a7307b628bc18a86570af637c21edc7d514ce1f0c3ed8fe514e6184432385a70b1a17cc0ff8f1d0dee1bd43a186db117e3fd47428a6b14f6173c30083b51fee0b3c1ed87f91ae11f6e4288a808fab1f5433c885114d11f563e187d50cf23c7437a86db0e3e0bfc14585f30fb6184481485951ce612a44628a710fcf03842e79097059e069c31e854508d20d1402747db8802169c2c68f1d0dee1cdc3a185f30fb639042ac85cd04ea1f9c6d4897d1c1e1dcc4c047e78ab229e43b9855d15091f6e78e86f50e561bdc36282ff0fae1f6c5008a790c161fac54287e71306086c2ae908e8fd7132c1a98d9314e11f9e2dd87e18c1e157480b47db8802169c78e86f50e5636a43ed897d12c6182c3f08e0f13011f8626583531b2625ea3edc58d1e3a1bdc39b86c505fe09d410d85cd034e156436547d58cf237ec4288a348f871f5c3e1892e8fa737ec48f47c9926236a447e47c38fae21443dcc67912611ece2888509197d0f8604783e0802f005c00c829a8f5327ec14489ba8f430a24488479392b206e44d4479199ca345c1508c268487090c613475984020c84176474189e220a214cc299025a0bd2396cbfb02a22c9238ec68112a91c0634089e88db301e407084b9165915365cc84450a99016e02d8e968d83049c4bb4027863a009a108c31f14ad072e0e582108967081c25941e58a6e0d4c0f242cd8bea1792138c5991b3d08462dc8fa506c202741388211041a0a5400d80f9059915261908ed289c7183c2ae84dd8bea18ea21ec60514410ed62d583b488771c6c36b85f101c2173c790843887e7025c0c8817e87131a0455342ab8cfe1a0456987d715a10a9684d8d8b01360a52135cfc90529061603c870f0d8a41e41d840518b2a17dc4ec881d0fae251c84581ff05fe239455784c314f2014436386df1fbe35d42e78273034e0b3c6cf8545066a0e242b281638322063402f4051928e23942ca908b13b20bfc2548aaf01c2130c53c807909822b2431086ab0e221c8c0b0816300a2049c0c28ef5084210e471c843c8433162473a419986c617c42118ff88313030c20c40998ef61932012cf2909ba009441c84dd103e3ca401285f50f2214dc30081891026026423484850906200c211826b0ab2159431b862b0fba066410c87d50556) (q (ReplayFast.packedGroup 6 0x19e447342bf8dea19e44508f2b10c5098e4b488b884bb3ca43eb8da505fa0c5432e80170ad60aec12e85f3126e098c25c88390cf226ac484828f1e5607fc26686f712b61c3c3628dc11fbe35d44e18273034e1704213809d0fc241a41be42638be638ac401425d8be626ec4d788c90b1e22542f9890f13b23ca44f084af0c9207fc20288ad12be1654271818513ca1bdc39482ef1392049c1a041c59d6e005c3098e710cba122408b81210be601143eb8335058616545e2825d038a098c2a282bf0b0a0e8c1a7456b8ad627444178e728ad715ac46d88711ce515ae6d283150cbe291c2b58e728cbf005c32e8da505fa1f5c2f9864905160aec32f81ff0dba283c55785951ce6138c2548abb1c5613045388ab7115a1d3c4c786f705de049c36f81e515220d061cf842709e20d0236fcaaf0992132c548839f084e0d0677a83410b591b763eb82bb0cbe369417e85f31c5619e47948a0b14d60c7c2ca8e73095220ea32fc93d0f4239ca15dc2bb1ce513ee24287ed1ca913361908e048577130412fceb70be639041c78613002e197424480590242045c73984e3066a10fc16182611b1612540bb41fd92fa1d72027c5f31c82156475b84691ce612a421c87210e8621243434017802e19246d28e730ca612a416d82cf0cba0bf43eb85f309f6013c12f85f1051607f46d4860d1c1e0aec42c89171236173c211900685772404211860b0576219448184cd08750aee14585f10c9214dc0da868f087621520fec1fd123a130440c41fd83fa251c26082778cf224fa0fec28b0be2108c30581fd0dae173c43584c1102507f63248d8d0d1e15cc29b8dd503fa254212fc04f1ce6369416d82cf062a0bf43eb825f121e1304404425f9b52383c47d404f90a20aec00b81ff09f6369473984a902360ca419382db059e197417e804f0cbe173c14586dd0dae1b7c370870f1b1a1c8c17482ef024e097c50b83630982287a12fc28b0c9217cc190825f12ca3ee47158a031b8227f212fc0e10be2108c1b18eb10c0640242eb84390a6e2bc4576837708e209dc2e3825f15fa15743e8465f935e130433c89aa809f3694739865305b619743eb81fd009e005c14782bb09f619247398da5064e0b6c17082cf0cba0bf42f987950be2173c36f86e10e46130402885f10846182c1b1865f0bad1e560ff89d913ca06d44af8795098227823cac9e50c921ca415c89c88e53132c0f2858f9c56270215cc5c11155013e00b828f057613ec7398da5064e0b3c32e85f3063e19e46ce86f50df61b6c712878f0b9e0ae40db84c113a638ac7f2804f138640e4456895a8577005c27d8da51ce6194c194832705b60b8c32e82fd0fae1ca43ca81fd0576130449b42bb859e163c14781ff0c9217cc2f882bb11ca1e9447988810846182c29b8ea50d1e1bd436b82ef054e049c0d38810857717c414784a90b4a0c7c33c86051e561bd437d871f0db638943c782a70576198c0d38545068a21b446f8423088610d2436c28f0c923a9421184c111b91e560fe8883051617c4454889f0c06108c3ca81ff0c920b3c2f988a30a6e3f9c2eb86f50dc20ba417782a70642049c0d3886f1023036c3658545012a37fa394c01703fe13ec3248da5064e0b6c167865d05fa17cc6d4860d1eb219a470785bd099221cc394889f1146079471588988e531924147858f10f63ca443c887710da14dc303846b08460d4c3af87291ba1163e147864904ea0c740da8e49160a223c46f858f0de913ee00b8da505b60b3c17e87d7102223f427d88db113a36a47078875036a235247ec915127a36a470788ff036a24e2456c31d1c0913ee40884fb10a2274227dc5f31c5639cc260801703fe20446d2865309520bf414584fb12163c7470286f70e1e37043a78da90c1a3d0c4c2474f956e10140c244fb85b6369400b88110be638ac4568e73098207fc324865309520ca4193865d05fa0c744288aaf131e29c455b84fb080a2aec0c286f705de049c3a78a9109960792456c851141d204600b8e7305b6204418f84c10cf2282a408ce73102221c633c84c111a5204640880171b4a39cc32984a905fa17cc2608e2b121624c441dc1ff11fa3c72408ce730fae1e8626088108f272f94637814b168507f62f98792802f36947398653064e197418a87d70be607f449180170ad6291a3c9c55d0fc239fc29e85b91cf91d3e04e80da8aef29bc2bb456b89821d3a00bc2db13e228fc6d4860d1eb2383c4b88e9b0b7a1ab40dc8275146e35f41a9801719d507f673984a91b4a046c194832705b60b3c32e831505fa1f5c4b68da90c1a3d647078e9b0b4216f435681fd0be215ac457885b112e21c445684230c0e09d414481b906a62c046c1456b81c21ab42b589f3124a25cc0dc8275181515ae07085f10d5a108c303856b0f2609d448887a1124206e41a98aef1b051e4e3568c13181609440dc8ba513de3df41a98c148ad7108c4b0896f051216a441d86dd043b15647fe41fd910a241c4d9895913621e4c2c681fd04ea15ac64c8c0b0e7e052c10e496d9b4a39cc18a896d137619e426089b492db25b44bf8e7305b60b3c32e8da5062a0bf452887a90b521b7c3918363098229624b6ce730cba369418a896d12ef13044bd496d92fe39cc6d2811b05b60b3c18a82fd12da13044bb497f9ce6369418a88b90cf21304458497d8e46) (ReplayFast.packedGroup 6 0x30ec0a58b8a8e531ca4625814b173d08d611a880902a6053c58f47e18fa2204c5f7479d8fc21e7409c8b1e9027052c5a64811826e052c5a246fd8dfa2eaa404cb730296306a15fc2f305320afa10ac215003509461288cee8283050463a4113828631c2068c0d10225200e02e8802891b015c029848c8acf0e3c2b3880380b212323fec1170a711fee1198e4e85771d945f58139165909de09182e4828b0aec13b814520462f6a3f0c79d17bd1f5e59f814b17c11f4609b813916611a4e0fb86928f732cd40a58bd68f432234475830311611e565ac815919950eae1d583a88dd72ca40a98c3e846b32ac3758bf48353343c60b8bc916de34240d48c58844f089c11a85848ee30f24043415d8f421dc43ca8b1b02ba30023d0c7a102a205340aa8b2c8f433f740a7815316451e560ad8fd716b91dc65aa8fd717f11d8e3fd8405080222ea3aecc0516c204fc63c423987020daa114c22904711d3e09f8b588e53053c0a98b308dfb052c0a78b168dd705645a8469582b22d8232ac1ff0d290ade2d28c508547352c68f82b318c90a8632a8c58853f317468b82b719e102d63758bf117ee0a745fc4023816a008c61582a119cd02d6011829f053a3022011cce318460a8c68c401d803e008c00e8b26815f02d405880ae816b02bc05a80ad16b119a605880b31a2117ce05885f2814f17cc05a80a6833b3e5c00c819d06c90dd61ba866886f7028420f80ae86eb0dd41bd8d06807300e40f4805e8dd7325414f82a1192d1b7e28887fc88cb19e423246dd8aea1fb2349c035129519a668883791a09197e2e28c5a8cbb2f242e28bcc8b1f2ddc2e28b6e815f02bc05580b316dd02be5a880af194d028e2c78bb501462d42052c0a50cba02bc0548b0a8cbb2d640518bb8814b02ac05980a51625195667c82b31a01152e688854b1a1118365fe85c5180917e601a80b700bd17ce7758ee91791179e65385c51959166e60f85c5182d163e05580a5161d15e62bc88450cea214a2c6c67b0cfe004a2bcc6710cf621322bac5bb0aad029e0538bb88ad7003c07f40cb8196017a2a9c0a7015a2c2a2a5c0330d2514e606c80fe899b092c1278ba287b7030c20f43a38b962e521bec0130cfe28921b8c5cb18850d3e2cc83418bea14f2018c1211f1900b6018802d17650c9614f82a319c10ba627e867914b50b562ce838f1d0d073613081e9039900f619c803c857f3a8c00d42bb84ee05443b142878b8e313a0a2c141028a2c6a13bce4d1fc5098e288890480070dc41ea800283530f740d441e783ce3e0212fc6751171049607a812484bb19f447b42538bc2177431d85630aca017a124d0a10035072623d8dec838b3b641ad81c900be154c0fc82c4835717c47614009806a00220d4c0a30005067e1e28efe825702f401a8123020d04a6064838d0831013e0908488804301643b840178be21f52003c017000e183473885f30c7a36a432e87d71eb219a42bc908b0a4e365424480590242292a003cda5062a0bf43eb85f30ad609742f8819f01c2001c0108f3d009e24b451a858d00f212e42ca8e730982296452e84050ae9013e794804e8203120c27d404f8ad609742f8819f01c2008433c86470846001c00b8da5062a138c35681011fce0a1c02788be8203001c6d28315002e1f5c79e856b04ba17c40cf80e1004219e427186ad0a6e165451784b9124e180c32386c30e1a385c6e08975147207147f688bf041a207c1a2901480a3138c3564021800e19746d2831514a225dc73940079e5209742b585f10cba094c0288253033e09742b580171b4a0bf42f9800709c62b643038276800f097c0ff856b0846094c12e828b0c92067c07085f1002e19746d282fd0be612bc2358a5d0e421c6c392870f1b1a1c243708f1d05de173c84b81a9024e04ac09480210356092434790850a6e14e400386eb0202177c3078ef51c562a8c1fe8a84820317cc310863d1ce23bf42448101022e0b541598aea8493005c32e87d70be618842fc860b0c7a39c46ca848900b2040409082d5066a1bac14286fd04920c9212fc56b0846094c12e828b0c92067c07085f1002e1f5c4a784af14ba1c6c131860704bd098e347853704bf138c4a8425384ba0a2c324856b033e17c400b8da505fa1f5c2f982630846180c33c825305761a3c3b0878904be10ec25484b90caa166c1ed42bb8a6e138c4a4425f884619242ef86130c1e24644a4831f1fce3f9437a893320ee3a72129c25f002e138c12942a795f21b32129c5f31b4a0bf42b5825d033e098c15381ff0c06108c14585f114321ee479585d30dee1e1c3628e2b04a6165425c88e8854f180c13bc4230516192407085f10a6e1a3c36b90970b2a39cc0d384a90a8a0d1440f426384ba0a2c2b5819f01c2005c32e8da505fa17cc2ca8e7309c612a413181ff0cf22b0c29b8e2b14e613344898991212e097c0d38a110d9615147958efb0dee109c2f38a9284c719743eb8276833f09743eb8da5062a197400b856b1e52098c14586490be20bf42f985951ce6138c25482bb10d6239447688f303fe108c23585370b46181c7f3875f0bae1a3c37a873f0dc21c6c1748435068a15147339015034e2f140cf8559054e3bcc2a582b111510aee32e8f29057619e446e42bb802e138c12e87d71b4a0c542b58f2904c60a2c2f882fd08460aec32482bf1fce))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2c26385f50ca60032019c0330f0a0dbc1ee869117a2075c2fc40638f2a14441b88109074602bc45081870d62387403183a710c9018e031807d0fce05c443d4069810e019e0368de280cb0f54203400181260004030c0610bcd0006000809300c3219401ec3bf07760d02017c3790d621c0c1a4400181263b7c1b883ad020a00bc00084410eaa1a9434f86a30d3a1aec3818065007a01a403080a1016619a41eb8eff1b2e3e543e84005800a3412030cedf06e2007c35780611a22148c0c540618b8a019c020837500c2152a033c5c50d1a09140ee882f19da08dc5e2403d875a110476f83710eaa1a74357803c80cb0eb422080931dbe0dc43aa869d0d5e041400080b10316144424a879480c30f147c7403d820a0e8c45080d68003024c76f847f0882000401e85e71e1601845a88c6917ea1d5434f86a31c3a1a6c38380650142028c1bd8b8907760f4c1f48ca30f0a3292032cf9b074e21b420b80bd07a601945da406180c2171c63c406180f602b4033806080f7171c5b040678b8e2d8409f8c0480c3171c5b08c050eaa1a7c3518e1d0d363e6c03d83a704ea21b403080bd177d00f65628c54800311fc0498edf00ce3c2c2208001014202ac05880a31712107c32f8b3d07a60fa41dd80cf16da00f45b5400181263b7c23f80671e16166c2208001074e0332000c7c9050e04140c386af0d621a7470e800101dd03364368417017a13dc0bc4067812611041d683a906e21d54352869f0d761c0c06680a1016202cc33480af014e3e2c33280671f2a36cc3e8c3a7042e3414002882e819b0eb422080cc8b371e742cd88fd0b8e1f422cdc14b0272171c5f74287850e166c43b47c98cbe041447d87c9167923ee47d88fd8b8e2d3232fcb330b8e2cda2cdc10917aa171c5ec43ad8cbe166a066c0cd02120eb2078c5e708821f9c09c80f10b3623ee08287c9819e0eb671180ee81e3197c08280f1019e03bc20283ac85471f2433c867f15150a8615185c70541232614a82c6909f234c2fe801280970c740254131825a04c23d4c8c90f5103c605580f083c7076c0f145b785ae3d221cbc397209d159623d884e836715940d9439d89e616da1afc39d06bd19be2f7866e8a7f2a741ff8a8087b719e43388ab4845708ac33c8ed68457384c51441af9efe08aa049c1af0236024c19481ae812706bc091902901263d54247838b0bce237c28d83aa876f374c1eb4093876e06bc31b83ab06e2179c0a781af0c6e179c1d584ed18921ccc3ca857b0a0a422c04943b7871614fc1ed83b7189114fe0d781230716123c003863720521ca43b241f39032266c338899c811319e433f8af6801b179429f800d01123a0a0d7c1af207906960f981a4903319e440c43ad9c320eb2474c5f50aca18ea30ac6151f1e119a065c38b018e1072006ce67001a032a412c17708a605f20d7c1af02ce0cd2274c5d92059106e8148a6c835f40a42768733035e354c19a41af89d213b43998417025e06bc7398a6c835f31242c1857b09da4104212847f090211648458825063609040d7841b00bd237e009867514a9206633f89a68f9329fc3388a808f77001c3b2407f8eaa1a7c3518e1d0d3601fc13a806088cb09345b1422b845636ba22dc46508b620b23cacd150f92358a3b2c2bb0b9319fc7d342bb91da19c4475415b8f76056c531831d144d056e3dd89a482933b243d24141857605040a48c0102762faa0a4c81902922f6a0a0c2bb02b605340a042bb85762fe440c8c2e8577056c65c81371909056667f8d450b9234ea0a3c1ef178a3a0c723414385761d940a18b3902b22f6a0a1c14702862c6a375c6eb0f2a2ff2375c6eb0296053c5c841b3836609c2065c271036608dc06548d5834e086a2a9c38b0aa522fe1c78b408cbb3ab424340a994ae0c044ef40038b96345432e8d0b18b602a4001481f835e207a394c2350d2b171c1b9c72919b21a546024287850e31320d4cd1103520dcc68448bb90a213cc71e8f05090e123449481952066045c57948b19a0e172c6a84553817a1062051c553014520466ca8b888faf1f5c09c813716411d3e3a78be7102231c23a7c74f102204e4594474f8e9e2ff2455c33103ea09da451c285066521ee43d8854914322842f3459b8b363162450c3a302960dc244ec89d06610a5e33f88a6826304c414b801a900b0e1c0f58805113b419c19a48998cfe224a409c8131979056e0ad8819028631b243dc5cb0cb908ae2cf822b0b0920be66f85c519b91e763ce8d728753179c3f383a9026e20ba43bcdc507591d963b282bb027a054c58c45538162154a40fc59f0be7081c12040a78be6029a402c33306620304402437d8b1a0df450e41138226207a43ac0c10055197e2e5865e8b1f07c474143a38b1e171c1d1459b8b8e31921bec68106f90dc62cd85c706e121262c688f50d0223aa422c087047a3dfa1d5c8491089044e1d5811317f921ce3f1831a90e308c47e748498b962122436c38b083d219600384c687570eac40f48559792171c5e8484d8b962f1a424c5c51a25211668685c71ac120ee05d802a907319fc43f482f8b3617241b842bb85763fea40fcc8d187e04dc66543ab829e04f45f343a98fce179c40f81370b8e310a128c3ab07520944681481f98fe305c09b8ca68bcf333c2f34819829e055409e8be290272e0c0a58c329013) (ReplayFast.packedGroup 6 0x18ec06f85dd1ada0aec2ea8371045613dc2818ac889ef0f6c338876a835f183c2e181af108a02320d7c3c7035d06a60d484f701be14161c7804e81bf18ec02787130bba397c06f44f789ea00c426383cd879a167c18d41a989ea1784309860f09ee0cac0278fa31cbe074c06f85d5057631f40d481f28a072adc56f85018ad2296227fc32b09ea013c06a838f075513de410880f0f9e20b43fb87990f5d13d60038486894b15ec2bf83991fa5126e49788c884430e0c11081ec816b126c2524023816a147c011448f89ea1b7c24744f58dbe334c2868cc889d30a4c6b644d38586184c6b681ed0bba18fa266c6330c5a1792258cce91af20fdc2dc842b1f323c4a247c51d0a12333223ac68302f5119623288ec88cf03844e9446591ba1344463445784c20b0a22ac00711bd0c360a082ba860f0c1c18688ea860f0c1c1878311121102a63d080a90f420c2418789b488a7253c48c831f124d0c36446830d10c50c1e4a688eb0616277a040c613010106f60de8a7f20762ad2014c0290b69071e0e38faa85970c1c165830d1c610c1e4ef89b5060e2422165c94d05fe295a076c3db156d030e0618e151d220b2a067c0cf01d9114608a82db0a71113e1908b48887b22dc44982ff10d1107e206840903d5101e45c886b05fe225216ec0c917820a1480781e905b90f766f989bb061227aa1ecc7f30c810f560618efe85930a5416443a3958211ac569437b8962420c560405b80b6374c44d82e486f337cc44a4375870a0dfc1a1436f8bfe2b9a16cc2d905ae017a1afc311120d0d56183830d11090bee33a8a8685a7180c3028a1084d709ac169426384c60bea1a4c475155e0ce6239846b157d0a1e14382a085f734f465c850b1a810b4e16983390a16143c6ad42d399a2335c2838cca84d70bec169426384d6098a150c2a10a12144466843399abe147c6b242878a060a1a169c2d306aa334a17dc4ff0a0a140466442d38a2e14646ae42a19aca148466b42878a2a146c669426b89fe141465b42639976145c69f425393460c8453040d781ae23da125c9a71c3e2992123cc1d02962dd2122c7b918a5085637e8bbc815f19dc05741dd96ca30440a58c9e815f19f405740ef81de300c5af813f18ed01f6288807c835306a40ebc1d70496093c58641d788ca2c420d4c187027e06a4125824f175d06a65d8824d18f5061e2668c0d049a2e9a078c98312ce28d2077c0ef17da04e459740ef829604dc5a540d781ae236a06fc0df0426085417d40d791720b9c45440cda04e277a065c29b1f1217ca063c9df1e3a2532057ca6513d6269c5148ae505a606d2056c03500760fda055c26b058d024e6bb854880f7389c19090810df61e3c1da843d0a9100ae013888080070a242d4400189da00ac739802b1dbe00040038f3f065601ec0558003015a237a001c0010056001c18c809304fa0e3c7aa88bf022e186c00140ad807a098c30640ab8056194471540a1806a20ea031c0630a7e100453440938fd60084247402b80020c9c049902914da11fc05c803514da184424085f50055024e814809308fe29b2049c4ed00020cac0bf8001006e045c3f1906d026a0c6a03fc07f0cfe19e4554407f953a19c454d407d8a1a332a03dc00107163db4786832b00fa01ec003848f00b213dc1ca809280f700041c58f6d09ea01ec03f4093819205fc1f5809d01131fec142407f80fa00041c58f6d09ee0004195838b1eda13d4536861101920e2c0bf8fc507d213a4015407d8716045c03e8007091d01f600083270716045c01b827908ae3db427a88e914d901ee2408a6c80cb38843a84063880a14fa000c065000204847aa806302d218c431b861108b23fd40c8825280c70004032812100c63d52036cf33098d000e30a86510ca60c64001854480cb00040328f5502460cd2034c51103161adc26940659dee0002031c09300c33ccc43240039d063fd2000c0010006024c1c5848f0246091c19a401f909e1a04006c67911ed000e00180011f0e01841d1801f08a61a0c3ca8371001a05943f39029027e00f442740619dfe01a200fc093098e13b43ca801f048e0e1c73340038002000c049806120b23e1c227811720620f1c2298a431b2e1502030c00308a600043ca8683001a0594799400d801a179a001c001000613e476f837111be00f634086791709000e00180011f0e00cc18c841a806719941eb8180805f004c2fe8675123d000e00080930f2a0e9c220801f048e0e047998f5b02ce000a00fc3a30bce02bc0788f5b001b2284288884e8003024c23f8611090200040068f0b018e032c5d6832909ee0eec31d835f0cda20cc3a0805f103e3c02006c09310ca024c000800d089e114c0038165148500360008611001a0ca431d85db09da119a001c3a3075a0dc400f81a90b8a000a006c3ad000200343088edf06e211042288795065240a4003863b0eaa177435382c701121bfc11584d309aa0a8433083d91099007e2e5807f10a900360b38f328003024c030809310ca024c01e80930c223b7c00084530f2a1154227848108fe1104031800d10ca1e5428883a7078a007c68886691a160194458401f874e1e5428885c51a12341419c801f014e05c41d48ead1a021984476401f86e20424017818a801b144476f83710212007c05885c70b96062c6aa86af0d661c1401988b1078a)) (q (ReplayFast.packedGroup 6 0x1e0c38486e11fca1124075808101ca08aa008c08700c600c40038093002102963388a57035208ac83a80a48023365476f831b028205141e38daf078a004480a4093801e13c4003800f099200c40548edf000e204433884f7158e295c4ef8603011a07cc13d8ef706e1023619080930ead021e6ca80630062021c0038d89098e0232043cd9500c600c400384c7010e02360468edf0285021e0318007098e003c2788fa31b2a00c476f8143028204147c58087046208f43ba80111c8a31ca082c00703e606f4263881100c600c44a08113064208fa04fc5a5013e198a052c6630c0a08aa031c0630f75024618485890bda1932031c00f02e605d4018849509e204d4099849d1eb63654234881101222b2455b8a590846018c1a28007156e2b7c6ef8589061217b4740843480c71dc41e480630dd502460038f5b1b2a02441eb831b02b902464088f5b1b2a1c4c048859f079220141e74091824e06f477f815d170e085412280a50dd60bf48239043047e1624145831f064239d43bb8d8d05de080c04886990d2e1a843578f79180204140c5412d83720772090c671158d003e756800e823b1e4c4b18b57026e2c9207fc7fd206503e65fb8b53027e31aa072c289056616a206fc0df0fe901c67d1807081bf055c5af814d165d021611580dd158e2b7c55a8423010903763388ddf01bd021632383db045619c452b80cd13be389c37a85f11d4a138c56b40719b2a12242ce9092801f003c0188637066204840fb838f0c56001c0428053022e05fc0388f6d07c60fac828808880e300c408b817f011e0474029833103ee1564139807120a20a141898233044a0aec06e85d502de36fc0f9822b0926096206ec43f07ca36fc3774071806205ec44e817f1f8a40140ac807104ca20a415d80dd0732165c2c240df8ce22b242808ab681bb131c0b786eb035214fa042c00f00670e3c244400f8066003c0908031000e02141c58f0d072a037c08b811d02fe41441f483eb00421fec36880dc81bf39dc042c033001e04840188fc5000e0214091862f0c6a057c19380a1013a026c1c087eb0236037c78b80dc81bf0a641798e930742124400d40dd8baa0372042c00f024200c404280df022e414401083130661037e042800f024200c406f817d1b1202743f5848881bf00c47e280850066003c09087fd025a41441f98fa309121674142838706263a4c17985e302620e841a1409f83e60c8c1154085801e04840188085022e41440108331046608b46cf4085801e00cc0908031013e05ec0be80d10136021204fc033001e048401880070ffa05fc82883f30baa3e8c2448db1050a16741c3809f01bb02a415d8d2d18be309c693844508cd027e8338233057640940b740338062003c16d861301ba39dc0078031006605f404d812102f603e416d861301ba0394042c331000e021416581d08067003c01882db0c260374019809f010103767e2805901bd027e6ca8fa302e216741fb4033801e0b6c09080311f8a001c198906705961bbc439831b0b3e0e1c812400f80620484007812302360c9c16d8007006605ec07f80dd14860c32019c0310242003c091815f0c5e18d4050811b01760c9c0038451200a09ec0198031057605741a684c6801f04840188007030e070c0bd817d022e03fc06880bb001e037404f827b0cca074615d8a430285070e01883310242061c3fe900504f63f140038829063505660378158830f184c26e4159817605c422b809e824300c477b80310242048c170815f001205620b7cf8b1bb5057e0be845102fd05660188121066618bc0918fc5000e20a418d81590b3e35f42444159800e131c0de83aa824300c419a40df822e414406f40ab9f8a02aa076c1870296075a06fc117054a10fc1b08550807f14dc3b08fe70c022b22018c487117604840c8803105c2167416d832d000e0ca431a86370c5e013c38980d502360e2c01f816f02d2037c17b82f5057e160c24840df871602a410885d507560b5413381d11d1100fe3898829015208440ac85d506e2415c23284671e2e0eb422287db19f900c601f8030817f070c7c04031817e141401840bf81be1972018c48701be00c416580ad03223bd40b38fa3105500c61e68135090e001c31083cd02ca02fc06f81211b6200c40548d2d1a8a347463187f1186100c60278381000e035401883cd0e26059409380bf030611941f8812f026602a419782cb049213a410885d504f6114c0768e690efe1aac0af846701c2270c26889e08923178c72f446788ce2aaa1e6c48701be001c1658a43094102fe27a8491026a0cac2488a6d006203541d584c709320f341a780be892707cc338822b14b22b6402589e0892313d406f832b090e03541658a4307550b2e2ed85df0c75037e01f80de835f320c613813f16f5037e27880de819f350c6958c851a36033c63040df890e037c0b4816d000e22ec02780d507020e3c16581af0c76177479a8d6d0152175410841af800e03542f08f35000e02a40d742cb871e0e04003832f1bea09ec16584dd035f1764309860f069a06ba108cd2f0b8a34a20d7c4c71a7234ac69987c3047d037e01f88bb09ea037c53641a98ce2084411540df82de0cac06f8f6b009e00c41c7834081bf22ec27a8a6d02d213d40c884f109fe12442498edf095222ec0b7816d035206bc282832b05fa) (q (ReplayFast.packedGroup 6 0x288c55d860b051e17b425d84230c9a1df43bd87770e1e1d846c685730ae20bbc0938f4d02f62a1406883ff076604e409f8aec81330c242c48aa3013e2824548828f0bda12ec80d809880f7003c008867100f60414063835309a2137c0ca86750156045c69a8d4904a62af44f381130635031e33a8ae080f701ec26f8a3d0d5a0d4c2688647032a027c05589f9148a35244dc8423051217c4226407b818e134406d835300f6065408bc4df0156331c0aa813b02a205346ac8c8b171e30f409786d51ef614d203dc0db02520d4c26884df032a027c0558d35063601ec08b412986a61344301831f1fca1e2c3c38a6f0de6375208bc96b141a26b4089c27b01c2395408d8c3c81b7180c04f8a2115720c7c2118fe50f0e036c18089e281b70a3c2e985f113c5031e550809f140e031c18089c6818f2a3c2118603018e271c14785370c8e17c43ea85d70d9a261c37081ff000624d4167827b1ca9031e29b8559138e0a3c32385f10bae1b3437081ff212e24d40d38270815708e41b6833f06d61eb41ba8534813f137c045c1951b4239147e287b5090a120c4394011801e022c00840878aba021c73f4011813e2b4c008867b15a1004600880c6813f19c452780ab142a19d4567831f013d02ae00880958cea2b3a045c08b001d023626f8e8a811702ac1578095032a036c1b780f90c1619d418f8aa513ce022c7f284d10602254c3c58787011a137c83e870f0de6330c5438e9d02720e4c2c583ff027a0eca06dc0950ce235bc04a80ab0ce219ec18482af0f5206544f48589157e2e1425d80270cde16044d240ab81b602540ca812914522aa45328af713d62b04573861d0c9237cc14584df0226269c05586f50e1a412c0938f4d02f62a2c34184b90726162c1ff83b320ba04e457640ab89be1c7c36d89db0b9e12a41678f9d045e14c408b80aa8253036c04a80f90c06036c04a8195020a134409081130cea2892090c675011b279c4d183010119044e30e83c307da09a41c1831b0666065c36e41058cea2a9207cc67514c1036e04a86711ade025433880db061210dc0ca857915b6162433d828b108e212c5138abf170a12ec21180910cde1df43bd82cf0e1e1c7c36d8331066a10e4156831b045a0894236847103c238cc376881b08062a241c9807707650396070905c81bb086456d40db8cf62a9a04fc09f032a137c7e2860f0bb636ec06d853501ca046c319815f017a3e2c0f5811d06fe04cc7438c3481b7121424180da813f137c30781951cf23bf404f8531097e037204fc2af013d031e307819509be3f1406385350a6212fc06e80e502be18cc05e81eb06fe3a1c2aa8dc32065039619a81290c8103760ca85350c1e39e431e8419017a057a063c19509be3f142428483018e036e31a80cd866221cc19a40c79dbe120c04fc485032a027c050833505c23e4c2fc80091141027e26f8f1702fd0256008860f0bea39fc2ae8e5909c639e473e81f103390046307819505b63684722892f06360a0c14087dd0c7a19042ee855f058a426c01c400f801e00446fe809f012a004400780c7002617f452084f31c7a17f483282fd1316282c7928ab0818f001c008409fa056003a04ace0f001d004600784f30f4e3ab4009400f8022003c040c007109d004615d800f802237ec00780c7129e2b2400889e115be0c4452a8ab71d8e03843bd8081105a0fe406640818db62adc52a85ef143e0a2480d82ad15b2069c72c407f8372096a007c0810242004400783db0846116c536813501721d041fc84c900fe40d46fa85dd0bc218f431c82e305c20c9c19480db012a158c02f407f80fe19c4536860303e60334115809f0f321e2456b872b088d033614886130599031e6cc8010817304d47a98828814b380421d401188aa0042040c00708c500465368011159229640408ad90172031c50f4081801e00fe3078718802300fc04080b9002213242d28671045606a43318ac714ae2b5c3c5878709e21bcc03f835314de02a46ea4081807e003c05484c90b4a19c45638a5713be180c046899b0b7602040d480a5129a13c483e827b00fe0a8c8238eb307260f82040c60f05b61eaa01fc081017200fc5648a59143e2b64063c28f15be2adc6ef901b0ef6024201fc08101720b4c32380a90ce22b1c52b8ad713be389c2d281a9019a2ad42f88423007e1e2437a83b5018e41cc1f840cd95ae28744cd80cd040206e403d86f70e86153205cc00f0c260b6c73140b588463c0a040c60f001e02042ba8063012607ac2af85f50c71024e0c8809502bd021e73e834e810b209c6bc40818102175405480850456021c06e8ac6810f02a42ea81f30456046c06e8adf14ae277c55a84f70402108c2f882a6810b02a42ea80848103003c04082db0c1e18f432085dd0abe391c72b81ed032202e40be408185b6183c00780810c7a177418d8d6d02ca0cc2040c00f05b624bc307863d0c8217742af8d6d1cae05943f1833480c7183c2fa8f1a801f003c24340318fae03e2007c8bb000e0aec003800f1592018c2348adf156e377c2f684230102253c18880311cd102062348ab71bbe2b7c6c48a59084617b404880318ef61c7c21c80e113c1004630186011585003e0438f3d0022021c1cc800f0e26018c23484f10992362405a8307095219c41ed807f09ee2b1c4ef84230be210e4301871b0e4a) (ReplayFast.packedGroup 6 0xcd4198808905fa045c093801b04020bb437b86cf015a16cc7ec40ad881e10442728fc505b20cd41398ee3011e362c0664089873e16e4082407f82f61a0c08e4015804a003c008800300fe065400a814d09ca0e6c29a848d0ace3b7c00588130b8a3312005cf8b1dfe002a00ac4e50b7233a4056839f07de025c06d8f8b06c2026c0488015029a14d44018cf51ef6048c12180890669036e25f8f4d102a0f5c218407f801e065400780110006009403f8e3e811b2b9c2ad8ae480ff139406d8129011a139429984e501b612a4072811702fa3b7c7c5807f0227198407740e58ace12340938eff1eb6039403f867504a501fe3248ad315ce2b94560853700fe27aa072c2430036228417e8803091a0e7c13982850ff6168410082ed0dee1b3c6f08ee3036e023c7e0838107ed036e1cf80ad0b72187473d8ce907de03cc091809b06c20b240484025801e065401240938a563d6c5c340258006003c008811301b6053420583fb0c42009c01284e5025a14c425481510c821d9c2ac907b0662049c32482fd01ca269c4ca898d12d6267c0498423051e1bd475285f112b9039617e812704020bb437a86db0e3e1bdc39b87431c4e034c07286f115962b9441a8a831572278c30584230b4a038404c90970b9e06ac09e82eb15f60784088834681cb28845068a15135a14dc71480e482a30b3c0c987b70fb220dc3e383010369053670d824a827b2a0c2c585cc825b139429584850ada04b416582e10012057a096c52b094612146d8840b07aa0574272840f082207b409686f9027a081c18d412d8f6e1f6440388370fde12e4096413d8822121420781ed0a5615b42f184e50df206943ff413b82ca35b2098c1eb0199002e1fb800b02f1044e0078195022504a6272852d09463e740b388b307ed045e0be817b0d060f2c08e40938eb2024a089c011001e044c17084e50a6a120c0c780ad0199044e007801109ca14d40c7808b015a1f7404b80a081bb0c04182890c817f16e41ad855f202102860bf853902f9024641387ca80a3183c2b080be804f06542dc860f0aae0e7c0138411081e07ac06e80a0804f0e7c0ca85b90c1e155c27283f50a6a0fbc04b87dd09060d840f5856105963e040df8084803702544d34003801e004449486710036003c008802714a2000c18789ba8007291c2f68589097619343bd867b14c61b6c4fd89bb0f52000c80d82cf00a1009e1848027142e2abc25d80910eee3634724899720e63eec3608946804f0654272802720e63eec82885390157045418d833080f707fc3458fde804f044c0ca8027073601ea013c60b051e19ec013898f134a108c0558537134239642ae860f03cd009e25e83090b120c74013856913a101ee03d89828227283c25d80910ef619ec51386db0f5226bc80d85cf14460b3c27140ff8896058421983b0814316e43078557032a1394198833303260b8c31a815f0906028206ec31b0ff60cd200dc011001e006c06d86711add006e07f801b0cf619c45688abf15c6108c29b860701560a2c56d40c789ca06547e2809d0b8207046c5872d19d1006e07f800f0022139433881950c3a031c33d8abf0976006c06e41058ff60c6a06ec3090cf62b6c06e89a505161ddc6c6904a8037049c0bd80f31dea10ac2dc861d1f8a3bd40be85e3085a026c04b81c5003503fe00880db001d0396211809881b7139404540c78aea072a04fc67513cd0266324828b0be23bb204ac6751345024e74e896a80ff0a2c072407b94e2259c8358a008023003c0088f4709ce065470489b700f615fc2df8f050bbe123407f84a680f7139c0ca8e09136e14c429a857f0b7e3c142ef8017897e129c0998c3502fe3be429c4011801e004403d801715a619ec56884df159a14dc5698a510612162415b8a97103a2abc04f85ed0976285c3268609051e1df43bb80ab0e1e36342108e491b76265c53c905f0206251c1a2827b069e39542b1809303d5005e03d8011001e19c404a84df1596293c40b8a950c8e2ab40ca809f142a01fc6dd84bf011a10842988415071607ac16584fb13ae156400b899480ff29dc2c5831f0a6e16c43238a7707260ffc03f8995013225140ff8dd91b3902660ca8aad102e09ec72a89d705c60b8408d815f0126038402f8bfb18663e2c559838d0b8e202203fc31f040201fa03dc011001e01ec04c8ae51552181c1a984df018e2b9c2ad90710e8a1d0c397876f15820dbc21185e908de112c314819501d60b3c0bd817f02b20cd2063c07b013200440078ac109be29944298ae5032a027c5149055018e12a425c85310a662a2c2428483082a36ec20981eb0bbe23a2063ca65051e2b0421186490c0e14dc55480c70e9a17c44f540c7851e2b0421186490c0e14dc3a187730ab227ac2f8868f0dae1c6c56089eb15ee000c3d884388133003c008807b013235bc04c86ad0c0e14dc2c48a47013e12ec21189fb0d7e26ea04cc099018e14dc303867b157e108c055828b13d1031e33d8ae2815719142f684bb1d42024204cc09901560adc04f80c7097602443bd87a92035031e50786070a6e137c184858913a217bc025898f0bea036c32680c7043a1df206dc80d032a12a425e85330a6229c420a838b03d613ea063c5ef0612162432686bf0efa10843878dbb14e2417c081893d068a3d9a055c4df061216243228195013e)))) (q (q (ReplayFast.packedGroup 6 0xd8c7578d9280333e4400c8029000619e438080028053006400180290cf21a045684029803200a402e80030cf213c484880b90d02013a025c04b0ce619dc4f3405d85d2000a02bc30906bd014655f8b85095e3112027cee71512298c55f8955170a01e46bd81ff05160d8c2c9821f0e36069c6c685950bee1b2c2a282ef067a41da025c9eb0cfa27a2014c0290032000c27e8a6d0986196a014c019000619e400184fd14da3aec2ed8ef501a600a4243831906921c04340803d14c60c046164029805204d483f403b806603744dc403386160c04187892a8053082409a8f31062e178c17c40198032008e33c800280230044289830f121d00660198003000e0064010c67f15a5006600384f101720c6c00184fd004202742e084271d1a00ec1bf87d3095a00646c581c100bd0066010842709e2000c27e800701720c6c746837f0fa600a42e080c3073e008c069804b0b5a00647ce83bf2029012e74684270076107c1b08073213a209a011c09d09e20e7c2538fb90302176c2ef818d1e2d008600384f1017235fc18d800309fa012c30982db00e2014402b80d3004201743f5843f02ca0cca010c2db09fa00840c8818d02ca013c269402185b613f419981470042122416e8eef1a6e008c4e8405789e2014416d892f073e129c2ed85e307ca391c6b6807d00ae01743f58409066605ac41584b080fb184c3a584891b9207b42068fb080a30b6c49785b9017e01442568163114501c600384f1017235fc18d84fd012241fa025c00709e202e46bf831b000613f40388089009601dc04284fd05c20b8c20f816300f9022627e85b9017e183c2ab84ad03d60216042804f02c63c24197408589fa0cdc2e8802109120f6203ec4890e2d01de2fa807680e7183c2dc8557017e15b4039815c80ef158c1a640738bbe176c02781630ac218fa038c4f10172001c038804b000613f483f8fb3063601cc26386ef01a6015c02e87eb0ac6176c2ef815d100220ac31c4071800613f4003907f0b7202fc307855700e500ce0038d9907ba00cc1558002806713c41cf8d9920e6000c27e8033026601dc03e861305b624bc04280710bba0a541498e410c7a073c6ca8fa3058639742f18e5f00bd01c616d892f09fa395c6b6813b02e203340388409091d021616d892f000613f4263856d00e6158c165407d9b3201dc2789073009606cc0e980890006366483984f100fa01dc0d985f5009600cc097839f092e0214046829b104e0d2c1cb8f5d1ece0d5c266842902c60cdc24783e7044502166cc8033092e01dc839800309e201f427e8ddf0366074c2fa804b0116021425985e104aa108c33f8a6513d6269c12580a481170e7c1a583971eba08a411b83e707a101f68398077009600cc03e856d00e6177c2cc8d7c80fb000c27e84c680ef00cc2dc80bf0c1e155c03b807389e2000c27e837b098e034c3778073054236544368eff00fa2e72039c5db0322013c25b403389e20e7c839800309fa41fc25385db0bbe10ac0458073012a0b6c72083e5006618f204ac4a70bc6012c3e581b303a612ca039c09b00e501665608ae50846181c02c409185b6184c09984f109fa131c3778f9d0bc60f9424d813b02e201c4131404b8fd2214c3e687bd0fbe012c41e408d840e06c4692408b8b3e13c41cf85b91b7e155c1058207012102262b686f90bc612ca03bc59f026604bc278839f0b7236fc10386f9104e125c1b0824907760fba02cca6513d62b04324828b0be207f2029c053184a32c40a58b7880a741340a781531641010e089811c803706e419185ab0a6e0a24301801b0ebe360c37184450579009e1a98576804b1dfc10c401b8b660c8c1448ea50ccd000e001800f002b137c05c401193d60c2c4ab400b9dfe014c050400380063ca40074003801e00444948003002a00440078a6500163f44519809d149e180c272819520e63eec4959051024e01e407584271d1a0094522835107f6103c06384230972028402c8115057236dc19882731f560bf40fd8fdf0d861b1c39586ab0e2203fa005c003002a003c008800b032a0e6a005ca6501f2293c5328979148a006c35681950846180c32387e509ca022c4fc81b900161044207812d03d619042ac80270d0d002e5278a4509ca022c4fc839f00361ab40dc81950846180c32387e50a6a009c7de86f106a215647d8800b0fba3b6c6cf8f7703de2282013c5370e7e42644dc401b804e03e200ac00f002a24a400840158022003c00a801b032a0274272907320a202ac0504025884e0d8401d8fbb104e08340e3401b80220054063800e802b003c0088003004a005400d840b06de0bec2c58a7d012a05341fd84e5032a01dc25183d50cea14c45678843107e289476f828f02ba22b4021407786de025420582fb0b1629f40a683fb0a5619d45678843107e2894305828f115a010c2118095013e048418080e101322c1c57a844301a22bfa021c28f0846182c25c82fd1c92027c37b86f501c217c404c870f0e3e1b6c75882a908720ab42b8853b06ee0b4408881ad07661ae403b80428037003c0ca800f00220094272801b091615b200dc00f0022009400a840f082213947e282d9066a0cc40448b41081621c400183d30a5602b400d832115a62b9c5458ac1011a11bc6908b9b1a46335426b80770e6a1abc08640ad881e10442728fc505b2) (q (ReplayFast.packedGroup 6 0x419c05384c701061f043ca85e706e204240c586af0e6a13dc26a4053863e1b92024c3330112089a023c611014900be0108011021a00bc143848f0daa0f0404d805a8087199441240418a421cc402086b4807b38b43db40238236008601e80230656369401040318cea2a62010c03d00460cac0c8818d032a00448148a6d021a116c01881e90cb200840b280b9015208ac01cc09f053e317c15a8cf2804300440118195205229b4308803d031a0644086845b006207dc31d85dd03d21964320827d050200e406a81190c420cac03682f5015200840678f6301f63d92018c05f006100e60868023002206548148a6d007a06440c68039190e025201cc281018600c613787c10c81008e01e80112052043401180f9008600c4023847908fa014c198831506323f1402487ed00e6019c23e84790192024c01c865902b501ce03f8ff102b5014e0118011008e11f401e810d01f200c46d283191f8a0124039852b0fe6031c0294073821a008c0188067898214ca024c89d1fc1011e0088023106200c2021c47b039202bc3208125006e1fca018c031002200f4086802306623f14069847908fa202c0664031802200f4086802301f240a4023847b08f211f47e28ff102fa1f8c34987810cca036c039803100fe010c1588625144d011e81481250a6a14c403380790062189c7e28ff102fa01fc02187f30c82289c1588073039a0984109815a8047004408a8111000e004401e810d01f209cc81481250046049c19882fd062a0c647e280470182237c32886530cf21a042478a2714c625543f9807b0a7a0eec5444023800e40a4011831902fa199446f80ad01dd008e0928007205204140a281410bb2176c024864f0046237c22e808901d104460088111022b0004198411388b21f8a088c011205229b43088e6281ff01b40a140d3832a3f1440580d3024a06547e285350fe60c6c0668233045a0e142a0408984f602243f14025804a123a07cc68301a605ea01ec01120520cd40c1819501f203fc003832f05fa0c5418c810d11be19e4340803d0e3a298c4f48abf03fe12bc84883a51512101436c828d0ca2194c0c286a8821b13b400841058cae15ec6f140a987ba19e405440ff866a0cbc0088195205229b430880011cc503e608c833480af3dac02b407980f22d6a074c48f1c5e0a1a073c3710eaa0eb2072c1db049a078c0dd86bd0da5037633d867506dd019e0338f7481b71f843ae40d188360042063c62506e5030e22c805e815f11ec3214021832a00448148033035e1754057815b00c2035401040c18a6202fe14388de815b14442848b5a8157123c46f40a5892e1182011c0c10045027e14f82b30562315a011c0231fa50136308804c813b12946f1409b81fa05da04acf33074902466488c9903b2324a02cc6110c4231242bf8583208213b4399903d084a1104822846108ba09ac0b880a704da06f47c785d51a8e3534660837700b1023674f8f731b9e09da045cc1902962dc2044c35906ba170a039c073169d02162ec85db08c100865bf80211909015e10280570481009605e8171004a117a03ec0fd02fd0156110854f00a901e603c8b2b02722fa203cc14b026e2d1a039c073163a04e45ee4073829604dc59d40579d66372c133403b81da1ad2019c03b0066015a023c61f008d00961f4802480bb2c5402e8bba809f013c65b405f890211fc02f40718aba0d0202ec14b1751011e07e8ee50d090116023804505c90166087873080a30c94603829d1841013e616814b16f9013607480e71dbe0132011c0c11e8a0ee2010c13f185d006630c82c3058e068c2b7401180061a0400c8011000e27540108dfd20ca13cc8158e3d149a0c648488a1313260a2c4a188ad14e90086001868100320044003867915a100660108003009e004400384010046132c27e8019090e014433c89e88047004400180210032008c02784cb080222ec028c00709fa419427988bd063219ac84885df0afe105c2538d5d1f6611ac49d8b9280470044003800309fa121c01084cb0032013c20086791bf60ce455f8a63095e0d8c18087210e3e1c3c39d852503060164261802300a1016600384fd082e2a2438b8dc106322552027c6810005008600880211c1e37f400380030032013c34089c4809f1a045468a3b153e1924145804e80533114668814b172d008e06980e7085a3602010c0190022000c0038679071100460018021002219fc4eb40118042004400c80030052383c4e389e306a6132c2798ead13ce22ec239855b1aae3c1c6b340218022000c010802910a21a045674021802200840148e0f10a2000c265868115c201c455e40218022006400180291c1e2a8429b8607073a28f4324828b004100460088029004627aa008c05d00460042010c199151d00460018021005200440018a6515820d8c39286e10b9e0b3c2718ae50a6e0162027c5370c0e0662014c67f000500460118010804b0dfc20e40118006008400880190006013c0128ae51552181c1a98029158101c6303835300510046001802100320094554800310a6013c6cc83f90022255c09a840109fa377c56083a306c61c8438f870f0d8a1cec1fe85251516060c76a839900e620641078f610b7616141dc80e700e101ce10d81a70bea15747d04025800612d412a83630e460092038c3bf0e9d013e26480b88053) (ReplayFast.packedGroup 6 0x16c42118fe509a21e2c3c487150e560f7c1a9844711e10096000802311f208ec294800510161ed40c988b7114e19043b385591af2049c012806311e1009618f873d10fe41cc213886906a201941784023897e00040028023000208ec29484a90aca0dfc012802914a63912014c0231f5212a411d85290002009407b856506fe184420882df001219040f682c4804b15941bf8589004a10640c48a53017a202c014802b8ce222a444a802b117100a602b831b1e8100962b2837f1f521094208839f1af207ac06c8e651ebe0332011c4bf0ce2000c11d85290952236c47288c51016001445c84230bda19143da802311520de4754877b1d4a00fc479402385162252010c67b1195007618f87f880230d5442d830310ad002e7c5800b02f900160028adc801317743df40058ce219d447a400389fa000a000c011021a001430880210002047c8148007032a064419682e101aa002400e8425207a0594230401d88fe017c3e2803504a2099c01e400980da05940618046800b0014000802106523692002c0110002065420d400180420074091810d002200a4012853300020b5c004807c800300040148005005a004400e810d0042001c01182351e321a52016c10d00421a0c071817a800b000400e810d00420014008402980021304012c01d00220084000800701190016003802306660c64332804300fa0eda000c00500420b6c170801120520434026801d08f6000423f86350c22048c05c8459004a21d43f6811304f2090c01985d10ba90096008801d000a11ec0008332800b008400e810d0022008c068811b004a0014299812b0e520084086801d01a2009433280050a663e2c0918009025607c40144005804a00d4008801d0042043401780fd1f9200146e7877900aa0b02002c0110042043400e8023000a00b4068402f800a00740088021021a00ba002c01d00220084086802301a214ac012811b08f213f409184410bf219947c581f903e2085c1d383c50752179c1b881710212039c352869f0d3a1aec38186af031602c40598669000a3372012c021003a00440868023023601f478c80250e520094010801d0022043403e802f8046034478c802d823614ac4504025804200740918011021a01f417281f101a23c64012853302fa3f1c1ea8029877a402a012c01d0042034429580250246374c78c82e5033e0f5c0f8900a804b008400e8011021a008c08d809b1e320ea2011c12303ea09dc07e817f017616746e7401d821a008400880250a6a00a430882e305c23ea401b819308260074529837f1e710076008810d004a14d4014802105c6001c1708fa9006e064c209802f02e203ec16d86110c4213f407180230882028c199804f0c660e347938425017215947fa8e4b06363da414d8f8906ce085c0cd8547008a00740168109021e01740728c0e805b03b401d804103b6077c66d401d803a028c01680910092016423b810b174203945f9405980ba039464e4049993603945db4045805e004408680250a6a14c4014802105c6001c1708fa9066600dc20980e30326013c05c831b00460b6c07d86110c663fd4065858702e2015c7c48f69071a3c9c00e85590146188425483fb09fa40a4220842f008a01243a485cd0ea61c2c02c82471c721984034810301e101660168ca3012211da027c011004a00a42fa8e428093042c0878bf4805300a40178025021a05c4008853508be0fa41bf80bd1e5e1062014c025005220c40084029821a02e40144045811632a2014c02100923c3c0178011021a411407a82e503ea099c6e98045004a14d408380e32052008c06e815b00c100960178011021a00a40b88ef10022043401780292052009446f4029804200bc07180112052008c08682cf0882411402c8621000e013c17e83270146016c1438b9d170e08d43308ddf156e287c4f08adf042a00a40708289049e3004337810f0b22010202dc02f026a016400384c70042013c19380590046001c18d802f00220434071817f208a015c07d90290b3e109406584cd00b61754030ccc50b8e10ba02dc02f00220084086802301c60164822804f064e001c18d8057205201843d9805a80c3206433f86791b0a08aa02dc06b1872052c661404f805e0044010810d0046038c02c817f006e0b8c82281272052090c19980df017209cc330800707ba013c2848a1f0baa296413d87ed129e01ec03b8a8080b300440868021005e038c814802300b20a1c5ce8b870cc2295202cc0210022411401780e30046012407a82e503f207d4450805b0042008c008802f01c6411402480f505ca07e40fa88a103e20eec1df8540809304340bf402f8022008c0868021005e00d40248535017a11d40a283270f3a05ec07a81070b8e036a024c02300220434024804d000e03fa024c023021a0084008804901de01e4056801302f6188c07e80f51046036a024c10d08e9008e08680230a6a14c436a83c11f1605f2011c10d004200440118035016e01240b8808500b21ce40f54059a05202fc81486d50155012601180b7013a0042011c011021a00848228023005e0f5c6438dd3000e02e4703402f821a05f2011c10d0022008c0be86d50e660f52011c02f000e0044814810d004605f4399805905063bfa011c02f000e0434247802105c20b8c00886112052008c2208061008e00dc24c8f390092))) (q (ReplayFast.packedGroup 6 0x5b40ca800d003a0024010832d00310086022837c801300740068195065a001c7568009004235b400082970075008600e816d1d5900760ca801d000e013200ec1950002007a00cc5b70031003608c8195003a05a40008047032a00040068dfb0ec90076000801d032a008c010800d004f21440128848801b065401182af004e001c006867701ad00360ca800d0045009e0ca876480430cac19682f300820bdc17a8d891e9615f42ee8009004e195c025401d832a0cac19680010046008401880411bea0bd400e80091bf6097447c4031865a0cac0ca8023006e00c40b680250072004413d802f063a3c8a010c1950002008c157832b03420bdc0188e0f004a00846d54031806200f201bc195006e00f4023c0251d5a2122020cdd702d23b1201ec02f003a00f2004c0090bba178402c863a807b0c7445c4037832a008c71e8031806e00c40334037800e36a43b2402780a21e42011c081006e0aea010cda91091004e03c8013000a004c03c83a7004223e43b284df00b606540018531004e14ca010c6710046011c0098079004201dc1d3803d0082238c276805b082e131c03784cf1abd016e276819500c6010a020c60309a23f943b284df002a22dc2a4831f005e229c16d805d00b500f625484ab01aa01bc26f85310a6611ec013c483090a294c2a98e450141008e0238079004201dc1d3878b0f0e1c3c3a186f30ce2008c2768027095212ac6249041207a01bc2c1857f116e049c2b28fa90ed2389c227817102ca00bc020826d06fe294a013c4250c22162c1d78345004e3ce401e83510ab215743a888f0804f11ec33c806e80471e2c323801300f200841c9858b074e1d9433888e30c061344013802311e1011e03c867111b1008e2ae8064802f0654021400f89ce003a009c07900260e9c00b84c68027011c33f802300fa004c036d02900d901f6023867f1e8e00ec7564047804601e446c88f51e8e01e403b83a7082e01bc25590291176011c471402380f2188442483a72052008a03cce73098201e4003807b8c9601bc012800c80f3192c794868100dd00860108073919a01e40398021004a2332010c02100f619c475688ce80f719c433f88cf09ce231a03bc3a70ec60ffc03d88cf09ce0ffc03d88cf00ee3ab4010407b8ce201de1ff88cd00ee01e600388ca80ef0ffc4668675004a233a039c675119d01c60db836480df0204475406b80e2238c037806b11ca01b645d806c80e301ac01288e480df19fc46e406d89ce065400b853080d701ac003867111c501ae33a88e080d30004002404188f60102033c68111ed01962fa860f1c8239e42718e431cb239fc1708f8f0339005e0ca90291176005a031c47b00c6185c002406380ca37ac032847b0a5a018a032cf2900ca138423d800480cb0194794847b11ea19c481488f680cb19ec03288f1004a19d447940658cf6019433a84c500d101962d185370cf6019433a806700d2162c01284d9084a13046b4849f112a37e432d812707220a2c17e865510d501a630b88f880cf230c01288c480cb22dc012825e80c72b5418a88ab066501360008764808301340204043809a010a014c04d0051000e0268002802f013400b4061809a0b6202fc04d10e50176026810080b701343da4059809a031202bc04d0df1015602687fe80a701343f1404f83d60136000804d0f3e00940038148809b013433887a4809b013433d879a809b3d1c33f8796809317c480c404788d6356a019c001112100460198010808b00040124043802e14c201ac0130bfa00d2020c0170a5d00f616685f50a863d9c2c7900e807713e40074037a052003a01ac00111a5008e27381951e0a22ec01140259c1e001c01288ef1bd21a044734025804a001c01b4025807600d401285370c92001c4528ec11d7222442de802f05160bfc465902911c2181c46b85f1084600fc3b085590d8623543654035800e00d401e403f8a6e181c05a8772806b009401d8007006a3aec2ec8681136e213a01ac64910b23c1476088570b7a17ac145885d006a13ac43040358bf614dc838873f0ebe108c42f40258076001c0128035005e369c2ec8ebb10ce0b9c42f4035804a00ec0038035007b37744334035837216bc304900d0e7e1d1c37986890dd20752012c03b004a00bc13a88410675009601d81ff004a421c003803511ad009671e84c91b4e176470182af0c9237f400382e7004a38ac46081e509de232a01dcdfd000e22d401bcde9006b1a04427402f9e7621e40178f3b107221e2017c681000e21f2016c4e520c50046008843c805733a41fb85b91165000e0018017090a120c3258e451b421f8c405831a80531fb419a40039016000a005c00b11020da445c400b803a225c190886e8007005c242848308f6149c3258003014202ec0984003897e005c241847b0a56149c7a3800309521624005833503d609fc015402389ce40a484385351252008a00bc4c1002d008e77c80a1005230d42b5817a802f08ec0118989210e14a44db90291c1224a42ef857f002d00a60378c34804b238444f88d105ce22ba011c23b0a52008c00084bf004a001447c88cd118623641fd880b0f6a22dc453831f0052238c2b28f8f07f6230c46688b7114e0c7c01488e30aca0dfc7d48a53005a378c3b6857b00e100b6075812706660cd417e82cf00a500a645386050726) (q (ReplayFast.packedGroup 5 0x84001800b001a002401388a90c1600ec1478013118a233c2d380210022110432488db009a108c2f686f5001e014483e88f3004a00fc6c18559036e007c00d400d801a137c021400d89061214022400b804e002401080030022002c2fa81b3213e0154016400b804e002401d804d0dea002401388db0022002c45480210076003c02380510ad217046dc80568013004401384410076180c00480050096008c018800b0ce200f40ca907309ca00bc0218483090a00cc0298423001e005c2f882e1009e003402a8fb1012e00e41b0802a802f005c00e83368063009c0028009002200ec007867105161104324803d00e60c7c7f287890062021c01c4031809200ca004c027000a180c00880270076192416d804b0046003c14586710066108c2f880170ec21bd40ca80091c8a0bf413d86c9005d005e29b84e30071004601380190022009c0ca8005006e3682008c0270022035c008802710d6101c0148027115200ec0ff8021032a000c46d804d0062005c37a872707323ffa014c027003100460138019005200d4338803b008201cc0ff805d007a004402c405d85b600dc0044059863e01d46ea4035804e0012014c1950ce20104014802f0b6600ec19084db03fe180c0138441000a010c13a8483090a011401e828f00b20b3c1708637009e18bc31a86e700aa00d40388fb080b300f42428041032a0c8426d81ff0142002404782fd04ae366c7244045832a0b6c7228045001100a626d8441084e3a340ca8fbb20a20dfc20880430ffa03cc0308028804f01b4013403b8076008c02c806d117100ee33f803a80b319c401d400ba0e6002a02bc01711b500c601085ed009a00c2028c02f004222e40058e98809b22a414788db00421b6c026901b11e6157472c85f5034e18ec16787a3001d0136010860f0c2623cc454828f2035006e26f8056802f006c00b404b80361722008c01b0021011e00d8e0a800b006c00240458036017a020c01b10d100f600d88a68077006c45b4039803623c201bc01b063500d62158e4a8067006c46c40318ef61e32012c8cf11e60d4c4724021803623e200fc1b10966177478840078042001c036858c800f007c003800111e9007e00f8021803601a200fc06d0d0200d200ec2fd0131006e0008078800f001c0008e73098201ea00cc023003e001c2e44017a03e23e2007c00f112a19d401980071126003c3388894801f003c7c88886801f006445d801b0046003c00b401b803640ac441401ba07e00bc00c888b0996182c707888f06a61d6c3a2872f1b26222200cc6170046009444c4009865e0024198400d8c8e006a004c00d032a007400480211e0a) (ReplayFast.packedGroup 1 0x2001c0018005002a0062003c00500b60062002c851000d000e0358027000a00a40ca80270012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21567 : (runProg 6 (evenMask 217) (s21567,get4 s21567 0) p21567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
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
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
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
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h56 h64 h78 h79 h90 h95 h96 h106 h109 h114 h120
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s21567 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4577 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),Z5453,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u56 Z2038 56),Z7078,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u57 Z3010 57)⟩,⟨⟨Z264,(R Z4783 u78 78),Z264,Z264⟩,⟨(R u96 Z1219 96),Z5692,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2278,Z7341,Z2278,Z2278⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨Z546,Z5064,Z546,Z546⟩,⟨Z1506,Z6403,Z1506,Z1506⟩,⟨Z2456,(R Z7654 u95 95),Z2456,Z2456⟩,Z3620⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5253,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u68 Z1853 68),Z6845,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2745 117),Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4656,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1102,Z5501,Z1102,Z1102⟩,⟨Z2083,(R Z7119 u95 95),Z2083,Z2083⟩,Z3052⟩,⟨⟨Z334,(R Z4806 u78 78),Z334,Z334⟩,⟨Z1302,Z5745,Z1302,Z1302⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7425 u95 95),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3425⟩,⟨⟨(R u68 Z590 68),Z5104,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1568,Z6737,Z1568,Z1568⟩,⟨(R u64 Z2473 64),Z7724,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3712⟩,⟨⟨(R u65 Z849 65),Z5306,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1913 117),Z6886,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2806,(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4722,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1125,(R Z5544 u106 106),Z1125,Z1125⟩,⟨Z2189,Z7160,Z2189,Z2189⟩,(R Z3103 u128 128)⟩,⟨⟨(R u68 Z372 68),(R Z4846 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1377,(R Z5788 u106 106),Z1377,Z1377⟩,⟨(R u109 Z2377 109),(R Z7457 u95 95),(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3528⟩,⟨⟨Z658,Z5160,Z658,Z658⟩,⟨(R u65 Z1700 65),Z6769,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7763,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3787⟩,⟨⟨Z948,(R Z5362 u90 90),Z948,Z948⟩,⟨Z1965,Z6961,Z1965,Z1965⟩,(R u117 Z2848 117),(R Z4302 u90 90)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4759 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,Z5584,Z1161,Z1161⟩,⟨Z2238,Z7253,Z2238,Z2238⟩,(R u64 Z3221 64)⟩,⟨⟨Z459,(R Z4873 u78 78),Z459,Z459⟩,⟨(R u96 Z1438 96),Z5866,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2433,(R Z7513 u95 95),Z2433,Z2433⟩,Z3570⟩,⟨⟨Z677,Z5208,Z677,Z677⟩,⟨Z1803,Z6791,Z1803,Z1803⟩,⟨Z2701,Z7838,Z2701,Z2701⟩,Z3837⟩,⟨⟨(R u4 Z984 4),(R Z5402 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2001,Z7057,Z2001,Z2001⟩,(R u121 Z2938 121),Z4413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4585 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),Z5463,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2057,Z7089,Z2057,Z2057⟩,(R u57 Z3014 57)⟩,⟨⟨Z277,(R (R (R Z4789 u78 78) u90 90) u106 106),Z277,Z277⟩,⟨(R u57 Z1239 57),Z5706,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2290 u106 106),(R Z7366 u95 95),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3339⟩,⟨⟨(R u4 Z557 4),(R Z5081 u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1510,(R Z6581 u95 95),Z1510,Z1510⟩,⟨(R u64 Z2460 64),Z7667,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3647⟩,⟨⟨(R Z780 u15 15),Z5267,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1860 68),(R Z6853 u95 95),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u56 (R u53 Z2755 53) 56),Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4668,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1107,Z5508,Z1107,Z1107⟩,⟨(R u121 Z2125 121),Z7130,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3076⟩,⟨⟨(R u4 Z341 4),(R Z4812 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1311,Z5752,Z1311,Z1311⟩,⟨Z2348,Z7429,Z2348,Z2348⟩,Z3455⟩,⟨⟨Z605,Z5110,Z605,Z605⟩,⟨(R u96 Z1644 96),Z6742,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2482,(R Z7735 u95 95),Z2482,Z2482⟩,Z3718⟩,⟨⟨Z869,(R Z5313 u90 90),Z869,Z869⟩,⟨Z1925,Z6896,Z1925,Z1925⟩,(R u56 (R u53 Z2810 53) 56),Z4181⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4726,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,Z5552,Z1129,Z1129⟩,⟨Z2212,Z7167,Z2212,Z2212⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z379 68),(R Z4854 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1391,Z5801,Z1391,Z1391⟩,⟨Z2401,Z7474,Z2401,Z2401⟩,Z3534⟩,⟨⟨Z662,Z5173,Z662,Z662⟩,⟨(R Z1735 u50 50),Z6775,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2634,(R Z7779 u95 95),Z2634,Z2634⟩,Z3801⟩,⟨⟨Z958,(R Z5372 u90 90),Z958,Z958⟩,⟨Z1971,Z6976,Z1971,Z1971⟩,(R u56 Z2878 56),(R Z4309 u90 90)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4766 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1177 u95 95),Z5662,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2242,Z7295,Z2242,Z2242⟩,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4886 u78 78),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1469,Z5981,Z1469,Z1469⟩,⟨(R u109 Z2438 109),Z7568,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3579⟩,⟨⟨(R u79 Z735 79),Z5219,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1815,(R Z6820 u95 95),Z1815,Z1815⟩,(R u53 Z2722 53),Z3854⟩,⟨⟨(R u68 Z1002 68),(R Z5416 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2010,Z7063,Z2010,Z2010⟩,(R u57 Z2949 57),Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4609,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),Z5474,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2065,Z7103,Z2065,Z2065⟩,(R u121 Z3028 121)⟩,⟨⟨(R Z302 u15 15),(R (R Z4796 u78 78) u90 90),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1274 121),(R Z5716 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u109 Z2322 109),Z7398,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3353⟩,⟨⟨(R u4 Z566 4),Z5088,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1520,(R Z6722 u95 95),Z1520,Z1520⟩,⟨(R u64 Z2464 64),Z7676,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3677⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5278,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1871,Z6870,Z1871,Z1871⟩,(R u53 Z2762 53),Z3966⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4701,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1116,Z5527,Z1116,Z1116⟩,⟨Z2149,Z7134,Z2149,Z2149⟩,Z3092⟩,⟨⟨(R u4 Z351 4),(R Z4819 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1346,(R Z5769 u106 106),Z1346,Z1346⟩,⟨Z2362,Z7440,Z2362,Z2362⟩,Z3470⟩,⟨⟨(R u79 Z639 79),Z5137,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6746,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R Z2503 u128 128),Z7748,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3727⟩,⟨⟨(R u114 Z897 114),(R Z5329 u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1946,(R Z6923 u95 95),Z1946,Z1946⟩,(R u53 Z2820 53),Z4241⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4730,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1146,Z5558,Z1146,Z1146⟩,⟨Z2220,Z7190,Z2220,Z2220⟩,Z3203⟩,⟨⟨(R u65 Z415 65),(R (R Z4859 u78 78) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1396,Z5815,Z1396,Z1396⟩,⟨Z2418,Z7479,Z2418,Z2418⟩,Z3543⟩,⟨⟨Z666,Z5186,Z666,Z666⟩,⟨Z1765,Z6781,Z1765,Z1765⟩,⟨(R Z2660 u113 113),Z7806,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3823⟩,⟨⟨Z967,(R (R Z5381 u90 90) u106 106),Z967,Z967⟩,⟨Z1976,Z7025,Z1976,Z1976⟩,(R u57 Z2918 57),Z4351⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4770 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1181 u95 95),(R Z5671 u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2246,Z7301,Z2246,Z2246⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z523,(R Z4896 u78 78),Z523,Z523⟩,⟨Z1473,Z6121,Z1473,Z1473⟩,⟨(R u109 (R u79 Z2442 79) 109),Z7578,(R u109 (R u79 Z2442 79) 109),(R u109 (R u79 Z2442 79) 109)⟩,Z3589⟩,⟨⟨(R u79 Z742 79),(R Z5225 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1825 4),Z6824,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2731 53),Z3863⟩,⟨⟨(R u68 Z1010 68),(R Z5421 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2025,Z7068,Z2025,Z2025⟩,(R u57 Z2956 57),Z4509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4617,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1097,Z5489,Z1097,Z1097⟩,⟨(R Z2079 u120 120),Z7113,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z3038 121)⟩,⟨⟨Z317,(R Z4801 u78 78),Z317,Z317⟩,⟨(R u121 Z1280 121),Z5735,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z2330 109),Z7411,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3385⟩,⟨⟨(R u68 Z583 68),Z5095,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1541 96),Z6732,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2469,Z7691,Z2469,Z2469⟩,Z3691⟩,⟨⟨(R u96 Z804 96),Z5295,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6875,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u117 (R u114 Z2786 114) 117),(R Z4037 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4705,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1120,Z5535,Z1120,Z1120⟩,⟨Z2159,(R Z7142 u95 95),Z2159,Z2159⟩,(R Z3099 u128 128)⟩,⟨⟨(R u68 Z365 68),(R Z4825 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1363,(R Z5781 u106 106),Z1363,Z1363⟩,⟨Z2366,Z7449,Z2366,Z2366⟩,Z3489⟩,⟨⟨Z654,(R Z5152 u106 106),Z654,Z654⟩,⟨(R u1 Z1663 1),Z6764,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7755,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3757⟩,⟨⟨Z935,(R Z5338 u90 90),Z935,Z935⟩,⟨Z1959,Z6940,Z1959,Z1959⟩,(R u117 Z2844 117),Z4249⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4753 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1154,Z5571,Z1154,Z1154⟩,⟨Z2228,Z7232,Z2228,Z2228⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u65 Z424 65),(R (R Z4866 u78 78) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1426 96),Z5846,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u109 Z2428 109),Z7484,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3564⟩,⟨⟨Z670,(R Z5194 u90 90),Z670,Z670⟩,⟨Z1796,Z6787,Z1796,Z1796⟩,⟨Z2666,Z7827,Z2666,Z2666⟩,Z3831⟩,⟨⟨(R u4 Z973 4),(R Z5389 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1986,Z7051,Z1986,Z1986⟩,(R u121 Z2930 121),Z4364⟩⟩,⟨⟨⟨Z248,(R Z4777 u78 78),Z248,Z248⟩,⟨(R Z1203 u32 32),Z5679,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2273,Z7305,Z2273,Z2273⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R u79 Z531 79),(R Z4903 u78 78),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R Z1498 u125 125),(R Z6133 u95 95),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u79 Z2446 79),Z7637,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3595⟩,⟨⟨(R u79 Z753 79),Z5233,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1834 4),Z6835,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2737 117),Z3875⟩,⟨⟨(R u68 Z1016 68),Z5429,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2029,Z7072,Z2029,Z2029⟩,Z2999,Z4541⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4581 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1043 53),Z5455,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u56 Z2040 56),Z7079,(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u57 Z3011 57)⟩,⟨⟨Z270,(R (R Z4784 u78 78) u90 90),Z270,Z270⟩,⟨(R u96 Z1222 96),Z5700,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2285,(R Z7353 u95 95),Z2285,Z2285⟩,Z3317⟩,⟨⟨(R u4 Z548 4),Z5068,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1507,Z6453,Z1507,Z1507⟩,⟨(R u64 Z2457 64),(R Z7656 u95 95),(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3633⟩,⟨⟨Z758,Z5257,Z758,Z758⟩,⟨(R u68 Z1854 68),(R Z6850 u95 95),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2751 117),Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4662,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1103,Z5502,Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z7122,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u4 Z335 4),(R Z4808 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,Z5746,Z1305,Z1305⟩,⟨(R (R u109 Z2345 109) u125 125),Z7426,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3427⟩,⟨⟨(R u68 Z592 68),(R Z5105 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1571,Z6738,Z1571,Z1571⟩,⟨(R u64 Z2474 64),Z7725,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3713⟩,⟨⟨(R u65 Z851 65),Z5310,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6888,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u56 (R u53 Z2807 53) 56),(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4723,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1126,(R Z5546 u106 106),Z1126,Z1126⟩,⟨Z2196,Z7161,Z2196,Z2196⟩,(R Z3104 u128 128)⟩,⟨⟨(R u68 Z373 68),(R Z4847 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1388 u95 95),Z5797,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u109 Z2382 109),(R Z7458 u95 95),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3530⟩,⟨⟨Z659,Z5162,Z659,Z659⟩,⟨(R Z1706 u113 113),(R Z6770 u95 95),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7764,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3789⟩,⟨⟨Z952,(R Z5366 u90 90),Z952,Z952⟩,⟨Z1966,Z6967,Z1966,Z1966⟩,(R Z2857 u120 120),(R Z4305 u90 90)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4761 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1162,Z5585,Z1162,Z1162⟩,⟨Z2239,Z7254,Z2239,Z2239⟩,Z3237⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4874 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1439 96),Z5867,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u79 Z2434 79),Z7516,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3574⟩,⟨⟨Z678,Z5210,Z678,Z678⟩,⟨Z1805,(R Z6809 u95 95),Z1805,Z1805⟩,⟨(R u114 Z2706 114),Z7840,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3839⟩,⟨⟨(R u4 Z986 4),(R Z5410 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2007,Z7058,Z2007,Z2007⟩,(R u121 Z2944 121),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4586 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1059 117),(R Z5466 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2058,Z7095,Z2058,Z2058⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z279 u78 78),(R (R Z4790 u78 78) u90 90),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1242 57),Z5707,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2291 u106 106),Z7380,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3341⟩,⟨⟨(R u4 Z561 4),(R Z5083 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1517,Z6716,Z1517,Z1517⟩,⟨Z2461,Z7671,Z2461,Z2461⟩,Z3672⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5270 u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1862 68),(R Z6854 u95 95),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u56 (R u53 Z2756 53) 56),Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4670,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1110,Z5521,Z1110,Z1110⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7131,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3086⟩,⟨⟨(R u4 Z345 4),(R Z4814 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1312,(R Z5754 u106 106),Z1312,Z1312⟩,⟨Z2359,Z7430,Z2359,Z2359⟩,Z3456⟩,⟨⟨Z607,Z5113,Z607,Z607⟩,⟨(R u96 Z1646 96),Z6743,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2491,(R Z7737 u95 95),Z2491,Z2491⟩,Z3719⟩,⟨⟨Z875,(R Z5320 u90 90),Z875,Z875⟩,⟨Z1931,Z6897,Z1931,Z1931⟩,(R u53 Z2817 53),Z4182⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4727,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1134,Z5554,Z1134,Z1134⟩,⟨Z2213,Z7168,Z2213,Z2213⟩,Z3158⟩,⟨⟨Z384,(R Z4856 u78 78),Z384,Z384⟩,⟨(R Z1392 u95 95),Z5809,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2406,Z7475,Z2406,Z2406⟩,Z3538⟩,⟨⟨Z663,Z5175,Z663,Z663⟩,⟨(R u114 Z1744 114),Z6776,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2635,(R Z7785 u95 95),Z2635,Z2635⟩,Z3803⟩,⟨⟨Z961,(R (R Z5375 u90 90) u106 106),Z961,Z961⟩,⟨Z1972,Z6978,Z1972,Z1972⟩,(R u64 (R u56 Z2879 56) 64),(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4767 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1178,(R Z5665 u106 106),Z1178,Z1178⟩,⟨Z2243,Z7296,Z2243,Z2243⟩,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨⟨Z493,(R Z4887 u78 78),Z493,Z493⟩,⟨Z1470,Z6101,Z1470,Z1470⟩,⟨(R u109 Z2439 109),Z7571,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3581⟩,⟨⟨(R u79 Z736 79),Z5220,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1816,Z6821,Z1816,Z1816⟩,(R u53 Z2724 53),Z3858⟩,⟨⟨(R u68 Z1004 68),(R Z5417 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2013,Z7064,Z2013,Z2013⟩,(R u57 Z2950 57),Z4505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),Z5478,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2067,(R Z7109 u95 95),Z2067,Z2067⟩,(R u121 Z3029 121)⟩,⟨⟨(R Z303 u15 15),(R (R Z4797 u78 78) u90 90),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1276 121),Z5718,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u109 Z2323 109),Z7399,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3355⟩,⟨⟨(R u68 Z574 68),Z5090,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1528 96),Z6725,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2465,Z7683,Z2465,Z2465⟩,Z3682⟩,⟨⟨(R u79 Z793 79),Z5282,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u53 Z1874 53),Z6871,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2763 53),Z3970⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4702,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1117,Z5530,Z1117,Z1117⟩,⟨Z2151,(R Z7139 u95 95),Z2151,Z2151⟩,Z3093⟩,⟨⟨(R u4 Z352 4),(R Z4821 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1347,(R Z5771 u106 106),Z1347,Z1347⟩,⟨Z2363,(R Z7444 u95 95),Z2363,Z2363⟩,Z3471⟩,⟨⟨(R u109 (R u79 Z640 79) 109),Z5141,(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6752,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R Z2504 u128 128),Z7750,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3729⟩,⟨⟨(R u114 Z903 114),(R Z5331 u90 90),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1948,Z6933,Z1948,Z1948⟩,(R u53 Z2821 53),Z4245⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4732,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1151,Z5567,Z1151,Z1151⟩,⟨Z2222,Z7198,Z2222,Z2222⟩,Z3204⟩,⟨⟨(R u65 Z418 65),(R (R Z4861 u78 78) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1398,Z5816,Z1398,Z1398⟩,⟨(R (R Z2423 u15 15) u45 45),Z7480,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,Z3547⟩,⟨⟨Z667,Z5190,Z667,Z667⟩,⟨Z1782,Z6782,Z1782,Z1782⟩,⟨(R Z2661 u113 113),Z7818,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3827⟩,⟨⟨Z968,(R Z5383 u90 90),Z968,Z968⟩,⟨Z1977,Z7028,Z1977,Z1977⟩,(R u57 Z2927 57),Z4357⟩⟩,⟨⟨⟨Z225,(R Z4773 u78 78),Z225,Z225⟩,⟨Z1182,Z5673,Z1182,Z1182⟩,⟨Z2248,Z7302,Z2248,Z2248⟩,(R u64 Z3267 64)⟩,⟨⟨(R u79 Z525 79),(R Z4897 u78 78),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1495 u95 95) u125 125),Z6125,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u109 (R u79 Z2443 79) 109),(R Z7588 u95 95),(R u109 (R u79 Z2443 79) 109),(R u109 (R u79 Z2443 79) 109)⟩,Z3591⟩,⟨⟨(R u79 Z744 79),Z5226,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1828 4),Z6825,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2732 53),Z3866⟩,⟨⟨(R u68 Z1012 68),Z5422,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2026,Z7069,Z2026,Z2026⟩,(R u121 Z2973 121),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4618,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,Z5491,Z1098,Z1098⟩,⟨(R Z2080 u120 120),Z7114,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u79 Z322 79),(R Z4802 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R Z1282 u90 90),Z5736,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u109 Z2334 109),Z7415,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3386⟩,⟨⟨(R u68 Z586 68),Z5097,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1551 u78 78) u90 90),Z6733,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u64 Z2470 64),Z7693,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3707⟩,⟨⟨Z811,Z5296,Z811,Z811⟩,⟨(R u117 Z1907 117),Z6876,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2787 117),(R Z4040 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4706,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1121,Z5539,Z1121,Z1121⟩,⟨Z2160,(R Z7143 u95 95),Z2160,Z2160⟩,(R Z3100 u128 128)⟩,⟨⟨(R u68 Z366 68),(R Z4838 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1364,(R Z5782 u106 106),Z1364,Z1364⟩,⟨Z2367,Z7450,Z2367,Z2367⟩,Z3495⟩,⟨⟨Z655,(R Z5154 u106 106),Z655,Z655⟩,⟨(R u65 Z1689 65),Z6766,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7756,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3760⟩,⟨⟨Z940,(R Z5339 u90 90),Z940,Z940⟩,⟨Z1961,Z6941,Z1961,Z1961⟩,(R u117 Z2845 117),Z4250⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4754 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1155,Z5578,Z1155,Z1155⟩,⟨Z2233,Z7236,Z2233,Z2233⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z4867 u78 78) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1427 96),Z5850,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u109 Z2429 109),Z7496,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3566⟩,⟨⟨Z671,(R Z5201 u90 90),Z671,Z671⟩,⟨Z1797,Z6788,Z1797,Z1797⟩,⟨(R u56 Z2671 56),Z7833,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3832⟩,⟨⟨(R u4 Z976 4),(R Z5398 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1988,Z7053,Z1988,Z1988⟩,(R u121 Z2933 121),Z4365⟩⟩,⟨⟨⟨Z249,(R Z4779 u78 78),Z249,Z249⟩,⟨(R u96 Z1210 96),Z5688,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2274,(R Z7323 u95 95),Z2274,Z2274⟩,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R u79 Z532 79),(R Z5057 u90 90),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1499 u95 95) u125 125),Z6149,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u79 Z2447 79),Z7644,(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3596⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z5248 u106 106),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u4 Z1837 4),(R Z6839 u95 95),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2740 117),Z3876⟩,⟨⟨Z1023,Z5430,Z1023,Z1023⟩,⟨Z2030,(R Z7073 u95 95),Z2030,Z2030⟩,(R u57 Z3001 57),Z4545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4582 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1053 117),Z5457,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u56 Z2044 56),Z7080,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z275 u78 78),(R (R Z4785 u78 78) u90 90),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1231 u120 120),Z5701,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2287,Z7358,Z2287,Z2287⟩,Z3331⟩,⟨⟨(R u4 Z551 4),(R Z5073 u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1508,(R Z6457 u95 95),Z1508,Z1508⟩,⟨Z2458,Z7661,Z2458,Z2458⟩,Z3642⟩,⟨⟨Z773,(R Z5258 u106 106),Z773,Z773⟩,⟨(R u68 Z1857 68),(R Z6851 u95 95),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4664,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1104,Z5506,Z1104,Z1104⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7124,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u4 Z339 4),(R Z4810 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1309,Z5750,Z1309,Z1309⟩,⟨(R (R u109 Z2346 109) u125 125),Z7427,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3428⟩,⟨⟨Z595,Z5106,Z595,Z595⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z6739 u95 95),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2476,Z7730,Z2476,Z2476⟩,Z3715⟩,⟨⟨(R Z859 u113 113),Z5311,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6889,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u56 (R u53 Z2808 53) 56),(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4724,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1127,(R Z5549 u106 106),Z1127,Z1127⟩,⟨Z2207,Z7163,Z2207,Z2207⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z377 68),(R Z4848 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1389 u95 95),Z5799,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2388,(R Z7459 u95 95),Z2388,Z2388⟩,Z3531⟩,⟨⟨Z660,Z5163,Z660,Z660⟩,⟨Z1712,Z6773,Z1712,Z1712⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7766,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3791⟩,⟨⟨Z954,(R Z5370 u90 90),Z954,Z954⟩,⟨Z1968,Z6972,Z1968,Z1968⟩,(R u64 (R u56 Z2876 56) 64),(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4763 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1165,Z5586,Z1165,Z1165⟩,⟨Z2240,Z7281,Z2240,Z2240⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4875 u78 78),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1444 u90 90),Z5868,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u79 Z2436 79),(R Z7522 u95 95),(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3575⟩,⟨⟨(R u79 Z732 79),Z5213,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1813,Z6814,Z1813,Z1813⟩,⟨(R u114 Z2707 114),Z7843,(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3840⟩,⟨⟨(R u4 Z990 4),(R Z5411 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2008,(R Z7059 u95 95),Z2008,Z2008⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4588 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1062 117),(R Z5471 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2060,(R Z7098 u95 95),Z2060,Z2060⟩,(R u121 Z3026 121)⟩,⟨⟨(R Z280 u78 78),(R (R Z4792 u78 78) u90 90),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1244 57),(R Z5714 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2292 u106 106),Z7384,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3351⟩,⟨⟨(R u4 Z563 4),(R Z5086 u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1518,Z6718,Z1518,Z1518⟩,⟨(R u64 Z2462 64),Z7674,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3674⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5275 u106 106),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1863 68),Z6856,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u56 (R u53 Z2757 53) 56),Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4672,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1113,(R Z5522 u106 106),Z1113,Z1113⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7132,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3087⟩,⟨⟨(R u4 Z346 4),(R Z4815 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1313,(R Z5759 u106 106),Z1313,Z1313⟩,⟨Z2360,Z7432,Z2360,Z2360⟩,Z3458⟩,⟨⟨(R u79 Z637 79),Z5114,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1649 96),Z6744,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2493,(R Z7738 u95 95),Z2493,Z2493⟩,Z3721⟩,⟨⟨(R Z887 u50 50),(R Z5325 u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1942,Z6898,Z1942,Z1942⟩,(R u53 Z2818 53),Z4186⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4728,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1135,Z5556,Z1135,Z1135⟩,⟨Z2215,Z7176,Z2215,Z2215⟩,Z3183⟩,⟨⟨(R u1 Z389 1),(R Z4857 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1393 u95 95),Z5810,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2407,Z7476,Z2407,Z2407⟩,Z3539⟩,⟨⟨Z664,Z5176,Z664,Z664⟩,⟨(R u114 Z1750 114),Z6777,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2639,(R Z7787 u95 95),Z2639,Z2639⟩,Z3805⟩,⟨⟨Z964,(R (R Z5379 u90 90) u106 106),Z964,Z964⟩,⟨Z1973,Z6980,Z1973,Z1973⟩,(R u56 Z2882 56),(R Z4312 u90 90)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4768 u78 78) u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1179 u95 95),(R Z5669 u106 106),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2244,Z7297,Z2244,Z2244⟩,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨(R Z514 u15 15),(R Z4888 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1471,Z6109,Z1471,Z1471⟩,⟨(R u109 (R u79 Z2440 79) 109),Z7572,(R u109 (R u79 Z2440 79) 109),(R u109 (R u79 Z2440 79) 109)⟩,Z3585⟩,⟨⟨(R u79 Z738 79),Z5223,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1817,Z6822,Z1817,Z1817⟩,(R u53 Z2725 53),Z3861⟩,⟨⟨(R u68 Z1006 68),Z5419,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2014,Z7065,Z2014,Z2014⟩,(R u57 Z2952 57),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),Z5479,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2071,Z7111,Z2071,Z2071⟩,(R u121 Z3036 121)⟩,⟨⟨(R u79 Z315 79),(R (R Z4798 u78 78) u90 90),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1277 121),Z5723,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u109 Z2325 109),Z7400,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3373⟩,⟨⟨(R u68 Z580 68),(R Z5092 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1530 96),Z6726,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u64 Z2466 64),Z7685,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3684⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5283,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u117 Z1900 117),Z6872,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 (R u114 Z2784 114) 117),(R Z3992 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4703,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1118,Z5531,Z1118,Z1118⟩,⟨Z2157,(R Z7140 u95 95),Z2157,Z2157⟩,Z3094⟩,⟨⟨(R u4 Z353 4),(R Z4823 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1349,(R Z5772 u106 106),Z1349,Z1349⟩,⟨Z2364,Z7447,Z2364,Z2364⟩,Z3472⟩,⟨⟨(R u109 (R u79 Z641 79) 109),Z5146,(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z6760,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R Z2505 u128 128),Z7751,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3750⟩,⟨⟨(R Z911 u90 90),(R Z5333 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1950,Z6934,Z1950,Z1950⟩,(R u53 Z2822 53),Z4246⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4751 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1152,Z5569,Z1152,Z1152⟩,⟨Z2224,Z7200,Z2224,Z2224⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R Z4863 u78 78) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1419 u32 32),Z5844,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2424 u15 15) u45 45),Z7481,(R (R Z2424 u15 15) u45 45),(R (R Z2424 u15 15) u45 45)⟩,Z3548⟩,⟨⟨Z668,Z5191,Z668,Z668⟩,⟨Z1787,Z6783,Z1787,Z1787⟩,⟨(R Z2663 u113 113),Z7821,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3829⟩,⟨⟨Z969,(R Z5387 u90 90),Z969,Z969⟩,⟨Z1982,Z7041,Z1982,Z1982⟩,(R u57 Z2928 57),Z4361⟩⟩,⟨⟨⟨Z228,(R (R Z4774 u78 78) u106 106),Z228,Z228⟩,⟨(R u56 Z1186 56),Z5677,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2254,Z7303,Z2254,Z2254⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨(R u79 Z526 79),(R Z4901 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1496 u95 95) u125 125),Z6129,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2444,Z7594,Z2444,Z2444⟩,Z3593⟩,⟨⟨(R u79 Z746 79),Z5228,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1831 4),Z6826,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2735 53),Z3868⟩,⟨⟨(R u68 Z1013 68),Z5424,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2027,Z7070,Z2027,Z2027⟩,(R u121 (R u114 Z2974 114) 121),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4620,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,Z5492,Z1100,Z1100⟩,⟨(R Z2081 u120 120),Z7115,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u79 Z327 79),(R (R Z4803 u78 78) u106 106),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1299,Z5737,Z1299,Z1299⟩,⟨(R u109 Z2336 109),Z7418,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3422⟩,⟨⟨(R u68 Z587 68),Z5101,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1564,Z6735,Z1564,Z1564⟩,⟨(R u64 Z2471 64),Z7694,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3708⟩,⟨⟨(R u65 Z840 65),Z5297,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1909 117),Z6878,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2788 117),(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4708,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1122,Z5540,Z1122,Z1122⟩,⟨Z2161,Z7155,Z2161,Z2161⟩,(R Z3101 u128 128)⟩,⟨⟨(R u68 Z367 68),(R (R Z4839 u78 78) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1367,(R Z5786 u106 106),Z1367,Z1367⟩,⟨Z2368,(R Z7455 u95 95),Z2368,Z2368⟩,Z3501⟩,⟨⟨Z656,(R Z5156 u106 106),Z656,Z656⟩,⟨(R u65 Z1694 65),Z6767,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7759,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3763⟩,⟨⟨Z945,(R (R Z5353 u90 90) u106 106),Z945,Z945⟩,⟨Z1963,Z6942,Z1963,Z1963⟩,(R u117 Z2846 117),Z4252⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4757 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1156,Z5579,Z1156,Z1156⟩,⟨Z2236,Z7238,Z2236,Z2236⟩,(R Z3209 u125 125)⟩,⟨⟨(R u65 Z428 65),(R Z4869 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1429,Z5851,Z1429,Z1429⟩,⟨(R u109 Z2430 109),Z7506,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3568⟩,⟨⟨Z672,(R Z5206 u90 90),Z672,Z672⟩,⟨Z1799,Z6789,Z1799,Z1799⟩,⟨(R u114 Z2694 114),Z7834,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3833⟩,⟨⟨(R u4 Z980 4),(R Z5400 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1995,Z7055,Z1995,Z1995⟩,(R u121 Z2934 121),Z4366⟩⟩,⟨⟨⟨Z250,(R Z4781 u78 78),Z250,Z250⟩,⟨(R u96 Z1213 96),Z5690,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2275,(R Z7334 u95 95),Z2275,Z2275⟩,(R u64 Z3276 64)⟩,⟨⟨(R u79 Z538 79),Z5061,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1500,Z6161,Z1500,Z1500⟩,⟨Z2454,Z7645,Z2454,Z2454⟩,Z3606⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z5249,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u68 Z1848 68),Z6843,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2741 117),Z3877⟩,⟨⟨(R u53 Z1027 53),Z5445,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2032,Z7076,Z2032,Z2032⟩,(R u57 Z3002 57),Z4549⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4584 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),Z5462,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2052,(R Z7086 u95 95),Z2052,Z2052⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z276 u78 78),(R (R Z4788 u78 78) u90 90),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1235,Z5705,Z1235,Z1235⟩,⟨(R Z2289 u106 106),(R Z7365 u95 95),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3337⟩,⟨⟨(R u4 Z554 4),(R Z5074 u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1509,Z6549,Z1509,Z1509⟩,⟨Z2459,Z7665,Z2459,Z2459⟩,Z3645⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5266,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u68 Z1859 68),(R Z6852 u95 95),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2753,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4666,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1105,Z5507,Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R Z7128 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 Z3071 64)⟩,⟨⟨(R u4 Z340 4),(R Z4811 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1310,Z5751,Z1310,Z1310⟩,⟨(R (R u109 Z2347 109) u125 125),Z7428,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3430⟩,⟨⟨Z599,Z5108,Z599,Z599⟩,⟨(R u96 Z1643 96),Z6740,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2481,(R Z7734 u95 95),Z2481,Z2481⟩,Z3716⟩,⟨⟨Z864,Z5312,Z864,Z864⟩,⟨Z1924,(R Z6892 u95 95),Z1924,Z1924⟩,(R u56 (R u53 Z2809 53) 56),Z4162⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4725,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1128,(R Z5550 u106 106),Z1128,Z1128⟩,⟨Z2210,Z7164,Z2210,Z2210⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z378 68),(R Z4852 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1390 u95 95),Z5800,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7471,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3533⟩,⟨⟨Z661,Z5164,Z661,Z661⟩,⟨Z1723,Z6774,Z1723,Z1723⟩,⟨Z2613,(R Z7772 u95 95),Z2613,Z2613⟩,Z3792⟩,⟨⟨Z956,(R Z5371 u90 90),Z956,Z956⟩,⟨Z1970,(R Z6973 u95 95),Z1970,Z1970⟩,(R u64 (R u56 Z2877 56) 64),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4765 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1176 u95 95),Z5656,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2241,Z7294,Z2241,Z2241⟩,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4884 u78 78),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1447,Z5872,Z1447,Z1447⟩,⟨(R u79 Z2437 79),Z7525,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3577⟩,⟨⟨(R u79 Z733 79),Z5215,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1814,Z6819,Z1814,Z1814⟩,⟨(R Z2717 u120 120),Z7846,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3841⟩,⟨⟨(R u68 Z999 68),(R Z5415 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2009,Z7062,Z2009,Z2009⟩,(R u57 Z2947 57),Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R Z5472 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2061,Z7102,Z2061,Z2061⟩,(R u121 Z3027 121)⟩,⟨⟨Z281,(R (R Z4794 u78 78) u90 90),Z281,Z281⟩,⟨(R u57 Z1248 57),(R Z5715 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2294 u106 106),Z7386,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3352⟩,⟨⟨(R u4 Z564 4),(R Z5087 u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1519,Z6719,Z1519,Z1519⟩,⟨Z2463,Z7675,Z2463,Z2463⟩,Z3675⟩,⟨⟨(R u79 Z791 79),(R Z5276 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u68 Z1864 68),Z6866,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2761 53),Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4697,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1115,Z5525,Z1115,Z1115⟩,⟨Z2148,Z7133,Z2148,Z2148⟩,Z3088⟩,⟨⟨(R u4 Z347 4),(R Z4817 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1341,(R Z5760 u106 106),Z1341,Z1341⟩,⟨Z2361,Z7434,Z2361,Z2361⟩,Z3469⟩,⟨⟨(R u109 (R u79 Z638 79) 109),Z5131,(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z6745,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2502,(R Z7739 u95 95),Z2502,Z2502⟩,Z3722⟩,⟨⟨Z891,(R Z5326 u90 90),Z891,Z891⟩,⟨Z1945,Z6919,Z1945,Z1945⟩,(R u53 Z2819 53),Z4228⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4729,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1137,Z5557,Z1137,Z1137⟩,⟨Z2219,Z7186,Z2219,Z2219⟩,Z3201⟩,⟨⟨(R u1 Z398 1),(R Z4858 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,Z5814,Z1394,Z1394⟩,⟨Z2409,Z7477,Z2409,Z2409⟩,Z3540⟩,⟨⟨Z665,Z5177,Z665,Z665⟩,⟨(R Z1760 u106 106),Z6780,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2649,(R Z7788 u95 95),Z2649,Z2649⟩,Z3806⟩,⟨⟨Z966,(R (R Z5380 u90 90) u106 106),Z966,Z966⟩,⟨Z1974,(R Z7005 u95 95),Z1974,Z1974⟩,(R u57 Z2917 57),Z4344⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4769 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1180 u95 95),(R Z5670 u106 106),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2245,(R Z7298 u95 95),Z2245,Z2245⟩,(R u64 Z3265 64)⟩,⟨⟨(R Z515 u15 15),(R Z4895 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1472,Z6119,Z1472,Z1472⟩,⟨(R u109 Z2441 109),Z7574,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3586⟩,⟨⟨(R u79 Z740 79),Z5224,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u4 Z1822 4),Z6823,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2729 53),Z3862⟩,⟨⟨(R u68 Z1008 68),Z5420,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2024,Z7066,Z2024,Z2024⟩,(R u57 Z2953 57),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5480,Z1076,Z1076⟩,⟨(R Z2077 u120 120),Z7112,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u79 Z316 79),(R Z4799 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 Z1279 121),Z5724,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z2328 109),Z7401,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3382⟩,⟨⟨(R u68 Z581 68),Z5093,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1535,Z6727,Z1535,Z1535⟩,⟨Z2467,(R Z7688 u95 95),Z2467,Z2467⟩,Z3686⟩,⟨⟨(R u96 Z803 96),Z5284,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 Z1903 117),Z6874,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 (R u114 Z2785 114) 117),(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4704,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1119,(R Z5532 u106 106),Z1119,Z1119⟩,⟨Z2158,(R Z7141 u95 95),Z2158,Z2158⟩,Z3098⟩,⟨⟨(R u68 Z361 68),(R Z4824 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1358,(R Z5773 u106 106),Z1358,Z1358⟩,⟨Z2365,Z7448,Z2365,Z2365⟩,Z3475⟩,⟨⟨Z653,(R Z5150 u106 106),Z653,Z653⟩,⟨(R (R u96 Z1658 96) u128 128),Z6762,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7754,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3756⟩,⟨⟨Z917,(R Z5335 u90 90),Z917,Z917⟩,⟨Z1954,Z6938,Z1954,Z1954⟩,(R u117 Z2843 117),Z4248⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4752 u78 78) u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1153,Z5570,Z1153,Z1153⟩,⟨Z2225,Z7217,Z2225,Z2225⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R Z4865 u78 78) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1425 96),Z5845,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R Z2425 u15 15) u45 45),Z7483,(R (R Z2425 u15 15) u45 45),(R (R Z2425 u15 15) u45 45)⟩,Z3563⟩,⟨⟨Z669,Z5192,Z669,Z669⟩,⟨Z1792,(R Z6784 u95 95),Z1792,Z1792⟩,⟨(R Z2665 u113 113),Z7824,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3830⟩,⟨⟨Z970,(R Z5388 u90 90),Z970,Z970⟩,⟨Z1984,Z7049,Z1984,Z1984⟩,(R u57 Z2929 57),Z4362⟩⟩,⟨⟨⟨Z243,(R Z4775 u78 78),Z243,Z243⟩,⟨(R u56 Z1195 56),Z5678,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2267,Z7304,Z2267,Z2267⟩,(R u64 Z3270 64)⟩,⟨⟨Z529,(R Z4902 u78 78),Z529,Z529⟩,⟨(R (R Z1497 u95 95) u125 125),Z6131,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u79 Z2445 79),(R Z7601 u95 95),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3594⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z5232,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u4 Z1833 4),Z6827,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2736 53),Z3873⟩,⟨⟨(R u68 Z1015 68),Z5428,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2028,Z7071,Z2028,Z2028⟩,(R u121 (R u114 Z2977 114) 121),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4653,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1101,Z5493,Z1101,Z1101⟩,⟨(R Z2082 u120 120),Z7116,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 Z3041 121)⟩,⟨⟨Z330,(R Z4804 u78 78),Z330,Z330⟩,⟨Z1300,Z5744,Z1300,Z1300⟩,⟨(R (R u109 Z2342 109) u125 125),Z7419,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3424⟩,⟨⟨(R u68 Z589 68),Z5103,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1566,Z6736,Z1566,Z1566⟩,⟨Z2472,Z7721,Z2472,Z2472⟩,Z3710⟩,⟨⟨(R u65 Z845 65),Z5305,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6879,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u117 Z2789 117),(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4721,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1123,(R Z5542 u106 106),Z1123,Z1123⟩,⟨Z2162,Z7159,Z2162,Z2162⟩,Z3102⟩,⟨⟨(R u68 Z371 68),(R Z4842 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1375,(R Z5787 u106 106),Z1375,Z1375⟩,⟨(R u109 Z2376 109),(R Z7456 u95 95),(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3527⟩,⟨⟨Z657,Z5158,Z657,Z657⟩,⟨(R u65 Z1698 65),Z6768,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7760,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3786⟩,⟨⟨Z947,(R Z5356 u90 90),Z947,Z947⟩,⟨Z1964,Z6944,Z1964,Z1964⟩,(R u117 Z2847 117),(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4758 u78 78) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1158,Z5580,Z1158,Z1158⟩,⟨Z2237,(R Z7248 u95 95),Z2237,Z2237⟩,Z3211⟩,⟨⟨Z436,(R Z4871 u78 78),Z436,Z436⟩,⟨Z1430,Z5852,Z1430,Z1430⟩,⟨(R u109 (R u79 Z2431 79) 109),Z7510,(R u109 (R u79 Z2431 79) 109),(R u109 (R u79 Z2431 79) 109)⟩,Z3569⟩,⟨⟨Z675,(R Z5207 u90 90),Z675,Z675⟩,⟨Z1802,Z6790,Z1802,Z1802⟩,⟨Z2700,Z7837,Z2700,Z2700⟩,Z3835⟩,⟨⟨(R u4 Z982 4),(R Z5401 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1998,Z7056,Z1998,Z1998⟩,(R u121 Z2937 121),Z4368⟩⟩,⟨⟨⟨Z251,(R Z4782 u78 78),Z251,Z251⟩,⟨(R u96 Z1216 96),Z5691,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2276,Z7337,Z2276,Z2276⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z543,(R Z5063 u106 106),Z543,Z543⟩,⟨Z1505,Z6193,Z1505,Z1505⟩,⟨Z2455,Z7649,Z2455,Z2455⟩,Z3613⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z5251,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u68 Z1851 68),Z6844,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2744 117),Z3878⟩,⟨⟨(R u53 Z1032 53),Z5447,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u56 Z2033 56),Z7077,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u57 Z3003 57),Z4550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21567 ok21567)
