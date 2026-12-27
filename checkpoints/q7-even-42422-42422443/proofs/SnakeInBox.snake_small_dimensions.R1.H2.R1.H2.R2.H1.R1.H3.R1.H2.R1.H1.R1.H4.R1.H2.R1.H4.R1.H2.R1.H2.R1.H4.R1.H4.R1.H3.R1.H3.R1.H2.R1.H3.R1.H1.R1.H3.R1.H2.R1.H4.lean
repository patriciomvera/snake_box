import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s27653 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035927978913873974) (lf 90117) (lf 90117)) (node (lf 1384615) (lf 1135030263614505014) (lf 1384615) (lf 1384615)) (node (lf 52232238784527) (lf 1022435873809694758) (lf 52232238784527) (lf 52232238784527)) (node (lf 132506789224625) (lf 108864402407486) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1384601) (lf 1080981567373705302) (lf 1384601) (lf 1384601)) (node (lf 11215841098488869093392) (lf 139653010145358) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900403601495359512) (lf 666609712812425228) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3326211)) (node (node (lf 14161207443) (lf 1008918478260371500) (lf 14161207443) (lf 14161207443)) (node (lf 172627486801946) (lf 9298276025712291807322) (lf 172627486801946) (lf 172627486801946)) (node (lf 1013431976714764496) (lf 82473304375316) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227973)) (node (node (lf 14966841495) (lf 918833285667848244) (lf 14966841495) (lf 14966841495)) (node (lf 98530627489893313900199942) (lf 1022420479438716948) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 13153894432) (lf 1958125) (lf 1958125)) (lf 95666571689989))) (node (node (node (lf 1138823) (lf 1035940073541779532) (lf 1138823) (lf 1138823)) (node (lf 11745452195) (lf 963882476215369804) (lf 11745452195) (lf 11745452195)) (node (lf 123709085556881) (lf 1022424880169648188) (lf 123709085556881) (lf 123709085556881)) (node (lf 1126035161941164210) (lf 8560226107782356140102) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7453250302387237781643) (lf 125359359041636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170915) (lf 1080983764853276756) (lf 12148170915) (lf 12148170915)) (node (lf 52233044189211) (lf 103363488743436) (lf 52233044189211) (lf 52233044189211)) (lf 3162383)) (node (node (lf 12282159251) (lf 1026943871886327852) (lf 12282159251) (lf 12282159251)) (node (lf 16980091061) (lf 9371981942711529554020) (lf 16980091061) (lf 16980091061)) (node (lf 1044961022799544484) (lf 120956211920916) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3260753)) (node (node (lf 11476967587) (lf 9150548929844295155764) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 1022431474689376278) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 7010609514903689986084) (lf 7584194661) (lf 7584194661)) (lf 1135001673158066220))) (node (node (node (lf 1220741) (lf 126452763508814) (lf 1220741) (lf 1220741)) (node (lf 6936768500368374268044) (lf 1026943874033811532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51133264076869) (lf 1044959921273897028) (lf 51133264076869) (lf 51133264076869)) (lf 17114783959)) (node (node (lf 9961593105863934074886) (lf 1144039658738401380) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1499191) (lf 1117019159478976596) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 84671925010446) (lf 68725718605909) (lf 68725718605909)) (lf 3277083)) (node (node (lf 1777817) (lf 9150404811357684154414) (lf 1777817) (lf 1777817)) (node (lf 1564861) (lf 1022399588180606988) (lf 1564861) (lf 1564861)) (node (lf 66527500755045) (lf 8117450180428713984022) (lf 66527500755045) (lf 66527500755045)) (lf 3162463)) (node (node (lf 125905692598437) (lf 9150620987438333214772) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107537483) (lf 1022439171539320858) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 107763280150566) (lf 16980484301) (lf 16980484301)) (lf 1080959577141149742))) (node (node (node (lf 598033) (lf 15033491540) (lf 598033) (lf 598033)) (node (lf 105015240155279) (lf 15033073742) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804250415255) (lf 1022438076188426328) (lf 135804250415255) (lf 135804250415255)) (lf 1139548160517701820)) (node (node (lf 11879456911) (lf 1144050653854679160) (lf 11879456911) (lf 11879456911)) (node (lf 1499305) (lf 9298185951520720978006) (lf 1499305) (lf 1499305)) (node (lf 69825364451407) (lf 96766553096206) (lf 69825364451407) (lf 69825364451407)) (lf 3375405)) (node (node (lf 14832279693) (lf 9298140893534214635566) (lf 14832279693) (lf 14832279693)) (node (lf 55531042086981) (lf 1022398488803180558) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789388457) (lf 114359544709146) (lf 132506789388457) (lf 132506789388457)) (lf 3457393)) (node (node (lf 127005875298467) (lf 1135007169977630774) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827885064449117683724) (lf 1022420480512458788) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194287) (lf 122057602613296) (lf 16175194287) (lf 16175194287)) (lf 1035926879402246196)))) (node (node (node (node (lf 155655) (lf 1135007170581987382) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 9298185933928534933558) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644899552838074382) (lf 15235072038) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1085498367919390896) (lf 122058542137406) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1138699) (lf 1144031962022789206) (lf 1138699) (lf 1138699)) (node (lf 132503030849709) (lf 1144040757645852750) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709622509721) (lf 82472767504396) (lf 123709622509721) (lf 123709622509721)) (lf 3178761)) (node (node (lf 1220629) (lf 123156845723692) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 1080989269927788644) (lf 4094074925) (lf 4094074925)) (node (lf 123709823844560) (lf 9932374036) (lf 123709823844560) (lf 123709823844560)) (lf 3162439)) (node (node (lf 122058542629014) (lf 98961684283444) (lf 122058542629014) (lf 122058542629014)) (node (lf 127008023044291) (lf 1022435872601735188) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941675) (lf 14496235552) (lf 1941675) (lf 1941675)) (lf 819749699107340332))) (node (node (node (lf 1204363) (lf 1135019265344110668) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 1035940071327039564) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898653896) (lf 1022438074309378108) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 991285) (lf 120959567364166) (lf 991285) (lf 991285))) (node (node (lf 9887797121270128132100) (lf 139653010202750) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 819754100241744018) (lf 125359358771284) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1558296054712582170) (lf 114358605185036) (lf 1558296054712582170) (lf 1558296054712582170)) (lf 3178773)) (node (node (lf 1253401) (lf 9298185928430976794668) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 9372063007504822370404) (lf 8523341879) (lf 8523341879)) (node (lf 1612349146718330950) (lf 10066591766) (lf 1612349146718330950) (lf 1612349146718330950)) (lf 3178841)) (node (node (lf 24741763391523) (lf 9298140896832749518900) (lf 24741763391523) (lf 24741763391523)) (node (lf 7047159881) (lf 1044959918186889238) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 104464611000356) (lf 8389501029) (lf 8389501029)) (lf 819750798753185838))) (node (node (node (lf 122887) (lf 136348368306254) (lf 122887) (lf 122887)) (node (lf 8707709974640019669132) (lf 8486529206778466173004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 1022435875957178438) (lf 1761367) (lf 1761367)) (lf 16577650871)) (node (node (lf 1187857) (lf 1117019160485757030) (lf 1187857) (lf 1187857)) (node (lf 12282388631) (lf 1135039055815114836) (lf 12282388631) (lf 12282388631)) (node (lf 123709890977997) (lf 7674584203072756809742) (lf 123709890977997) (lf 123709890977997)) (lf 3277089)) (node (node (lf 1269907) (lf 9298077843139431333934) (lf 1269907) (lf 1269907)) (node (lf 12752224432) (lf 1022408384273760268) (lf 12752224432) (lf 12752224432)) (node (lf 66528037642341) (lf 118757322850326) (lf 66528037642341) (lf 66528037642341)) (lf 3424615)) (node (node (lf 8412526037914533249156) (lf 9298239976024551850036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980235) (lf 124805710135328) (lf 13758980235) (lf 13758980235)) (node (lf 7584211047) (lf 120957419880486) (lf 7584211047) (lf 7584211047)) (lf 1135002772669693998))) (node (node (node (lf 79791760605869320014184452) (lf 131950455947348) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403384938639) (lf 139646433132622) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804653068439) (lf 16846094424) (lf 135804653068439) (lf 135804653068439)) (lf 210015244632126)) (node (node (lf 14027202705) (lf 9150368781461153497132) (lf 14027202705) (lf 14027202705)) (node (lf 16711606425) (lf 9372062999808240975958) (lf 16711606425) (lf 16711606425)) (node (lf 15101321435) (lf 103363622961166) (lf 15101321435) (lf 15101321435)) (lf 3309873)) (node (node (lf 120956615032972) (lf 8486529190285791756334) (lf 120956615032972) (lf 120956615032972)) (node (lf 97926681115943860034904068) (lf 1022420479036063758) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9150666052579048063176) (lf 936839987327189024) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3187075)) (node (node (lf 8486322021408760414342) (lf 1026920777310175286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306960662733) (lf 1022431475628900388) (lf 130306960662733) (lf 130306960662733)) (node (lf 1144046262788341934) (lf 8117423179721670639676) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 1135006071070359604)))) (node (node (node (node (lf 548875) (lf 112159246368844) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 9372026953419035902006) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 1022431476434206768) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023651) (lf 108864805060676) (lf 2023651) (lf 2023651))) (node (node (lf 2885804043) (lf 1026940570734198874) (lf 2885804043) (lf 2885804043)) (node (lf 11879686313) (lf 1144052852273938510) (lf 11879686313) (lf 11879686313)) (node (lf 136904298930329) (lf 936825693675978764) (lf 136904298930329) (lf 136904298930329)) (lf 3293449)) (node (node (lf 12147957909) (lf 1116987273641623596) (lf 12147957909) (lf 12147957909)) (node (lf 12685058221) (lf 1080990369439416422) (lf 12685058221) (lf 12685058221)) (node (lf 1859747) (lf 7674638249566820237332) (lf 1859747) (lf 1859747)) (lf 3457357)) (node (node (lf 158331889188880) (lf 981883680853753908) (lf 158331889188880) (lf 158331889188880)) (node (lf 1035945575462789254) (lf 15234924564) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958059) (lf 14898937888) (lf 1958059) (lf 1958059)) (lf 981879285692973100))) (node (node (node (lf 1597587) (lf 117656670355534) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 1144026463994544204) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898621072) (lf 16845865020) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 827477) (lf 120960238452816) (lf 827477) (lf 827477))) (node (node (lf 13758472331) (lf 1080989263820882020) (lf 13758472331) (lf 13758472331)) (node (lf 12148170917) (lf 138553498501204) (lf 12148170917) (lf 12148170917)) (node (lf 122610379350171) (lf 122055186694156) (lf 122610379350171) (lf 122610379350171)) (lf 3326229)) (node (node (lf 2214797333) (lf 9298276000423524368428) (lf 2214797333) (lf 2214797333)) (node (lf 1564855) (lf 9298276032309361573990) (lf 1564855) (lf 1564855)) (node (lf 135805189808295) (lf 7674593214670058078230) (lf 135805189808295) (lf 135805189808295)) (lf 3342681)) (node (node (lf 55528894341157) (lf 1135030263480287284) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 1022407285701640218) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 8560280132286187012132) (lf 7315497005) (lf 7315497005)) (lf 963865986829303854))) (node (node (node (lf 1171591) (lf 139646903238734) (lf 1171591) (lf 1171591)) (node (lf 26941189316623) (lf 9150621000632472748108) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232641372183) (lf 15235334214) (lf 52232641372183) (lf 52232641372183)) (lf 136905708339416)) (node (node (lf 5435957263) (lf 1144040758250029158) (lf 5435957263) (lf 5435957263)) (node (lf 16577388695) (lf 1144052852273938516) (lf 16577388695) (lf 16577388695)) (node (lf 139103322218701) (lf 7674593210272011567118) (lf 139103322218701) (lf 139103322218701)) (lf 3195173)) (node (node (lf 14698111115) (lf 1144009971320078382) (lf 14698111115) (lf 14698111115)) (node (lf 13624713411) (lf 1022425976460066828) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404901) (lf 127553416003606) (lf 132506789404901) (lf 132506789404901)) (lf 3359083)) (node (node (lf 30239321546787) (lf 9372080995515052818484) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921925) (lf 124807857881120) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735143) (lf 8117423173124600873008) (lf 8523735143) (lf 8523735143)) (lf 98964972617780))) (node (node (node (lf 1646727) (lf 138547525812308) (lf 1646727) (lf 1646727)) (node (lf 8781442908838841073806) (lf 1117010363385823310) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061571222) (lf 1044959923018727518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1148555360443678942)) (node (node (lf 1812111379) (lf 1008905284120641580) (lf 1812111379) (lf 1812111379)) (node (lf 16711590057) (lf 1135030266030424154) (lf 16711590057) (lf 16711590057)) (node (lf 14967070935) (lf 107761669537806) (lf 14967070935) (lf 14967070935)) (lf 3391803)) (node (node (lf 10403111055) (lf 9372026949020989390894) (lf 10403111055) (lf 10403111055)) (node (lf 918844288368394372) (lf 15234875406) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9150666052579047833768) (lf 936852081955274784) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3416479)) (node (node (lf 2751782949) (lf 1144014369366638646) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132676) (lf 1044959919126413348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992432) (lf 114361826410556) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 100064618463286)))) (node (node (node (node (lf 1138821) (lf 981896878013235276) (lf 1138821) (lf 1138821)) (node (lf 352267) (lf 112155823816780) (lf 352267) (lf 352267)) (node (lf 12396716465226405969936) (lf 1022439173015715888) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056403) (lf 120959433146436) (lf 2056403) (lf 2056403))) (node (node (lf 13624254603) (lf 1135026961791287386) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 1144031961552699476) (lf 16174686377) (lf 16174686377)) (node (lf 1117012018962432152) (lf 7674638245168773726220) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3244301)) (node (node (lf 10256777027746147745798) (lf 9298122878036193493036) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980091053) (lf 1135043460572610680) (lf 16980091053) (lf 16980091053)) (node (lf 128108474179749) (lf 107762072190996) (lf 128108474179749) (lf 128108474179749)) (lf 3490127)) (node (node (lf 158331889188880) (lf 1116991671688134708) (lf 158331889188880) (lf 158331889188880)) (node (lf 5436416071) (lf 1022407285433204758) (lf 5436416071) (lf 5436416071)) (node (lf 2056363) (lf 8560036937906308562980) (lf 2056363) (lf 2056363)) (lf 1035922481355735084))) (node (node (node (lf 172037) (lf 15033475150) (lf 172037) (lf 172037)) (node (lf 103915728511117) (lf 8412697194487219961932) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134419) (lf 1022438074443595838) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 127558113624156) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046280383705464964) (lf 1117018060974129252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685058213) (lf 1117018059967332436) (lf 12685058213) (lf 12685058213)) (node (lf 9224362949183415074970) (lf 81373390077966) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277079)) (node (node (lf 1253527) (lf 9297969756748374245422) (lf 1253527) (lf 1253527)) (node (lf 2089151) (lf 9372081028500401651824) (lf 2089151) (lf 2089151)) (node (lf 9076843046387410583718) (lf 8117414151631694954518) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473755)) (node (node (lf 99517413499043) (lf 9150611980239078457396) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335817) (lf 1022421579353014298) (lf 14564335817) (lf 14564335817)) (node (lf 16175177901) (lf 8117360117232259432486) (lf 16175177901) (lf 16175177901)) (lf 1026916381478387758))) (node (node (node (lf 139271) (lf 119855693643860) (lf 139271) (lf 139271)) (node (lf 91277957943850287122169894) (lf 9372062994310682837068) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610110881991) (lf 1044959922079203408) (lf 122610110881991) (lf 122610110881991)) (lf 1711436585126035516)) (node (node (lf 3288604689) (lf 1144046255808168048) (lf 3288604689) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 9298140915524447191126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520908) (lf 6936768483318561112078) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3162407)) (node (node (lf 12684845197) (lf 1135002771931168814) (lf 12684845197) (lf 12684845197)) (node (lf 14161633475) (lf 1022439170599796748) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404841) (lf 8117414153830718210074) (lf 132506789404841) (lf 132506789404841)) (lf 3285391)) (node (node (lf 88859811084653856798556166) (lf 100061195911222) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 127558583386144) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 108863462883376) (lf 8523735087) (lf 8523735087)) (lf 123157382996020))) (node (node (node (lf 1646725) (lf 981902375571374166) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 1117012562409111630) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 16846225512) (lf 1777753) (lf 1777753)) (lf 9408965512754617893054)) (node (node (lf 12013707411) (lf 9371756731943835041836) (lf 12013707411) (lf 12013707411)) (node (lf 1116992775226982552) (lf 9150621008329054142554) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 123710025212121) (lf 120955809267726) (lf 123710025212121) (lf 123710025212121)) (lf 3350935)) (node (node (lf 14966546575) (lf 819754093865517108) (lf 14966546575) (lf 14966546575)) (node (lf 1026932878649892996) (lf 124804502126612) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 909387) (lf 12751192096) (lf 909387) (lf 909387)) (lf 3441023)) (node (node (lf 7046766629) (lf 8486484158687564480566) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 1022420480646676518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192074417) (lf 120958896275516) (lf 132507192074417) (lf 132507192074417)) (lf 981884783385329718))))) (node (node (node (node (node (lf 155653) (lf 1080963975053443126) (lf 155653) (lf 155653)) (node (lf 15637749927) (lf 1144037462869262390) (lf 15637749927) (lf 15637749927)) (node (lf 43435743043599) (lf 1022438072832983078) (lf 43435743043599) (lf 43435743043599)) (node (lf 1085498367919587536) (lf 114361960628286) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1646745) (lf 1117010364258517078) (lf 1646745) (lf 1646745)) (node (lf 11216124826914795094032) (lf 1035953265466703950) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691900403601361141784) (lf 6493920523659648335884) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3416479)) (node (node (lf 12013756563) (lf 94563637772332) (lf 12013756563) (lf 12013756563)) (node (lf 172627352436762) (lf 9372063002007264231514) (lf 172627352436762) (lf 172627352436762)) (node (lf 123709958095064) (lf 84672327663636) (lf 123709958095064) (lf 123709958095064)) (lf 3260741)) (node (node (lf 14966841487) (lf 1008918478797242420) (lf 14966841487) (lf 14966841487)) (node (lf 98531217785703672605851654) (lf 1022421578950361108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 1044943972181000224) (lf 1941731) (lf 1941731)) (lf 783720902088310828))) (node (node (node (lf 1204359) (lf 1080976069815566412) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 981896874993287244) (lf 11745452171) (lf 11745452171)) (node (lf 132505178579089) (lf 1022425979681292348) (lf 132505178579089) (lf 132505178579089)) (node (lf 1024121) (lf 114362497499206) (lf 1024121) (lf 1024121))) (node (node (lf 1155085) (lf 125359359058020) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 1117012562409111636) (lf 12148170899) (lf 12148170899)) (node (lf 51133398212635) (lf 104463000387596) (lf 51133398212635) (lf 51133398212635)) (lf 3211535)) (node (node (lf 14429642899) (lf 1080987067414872108) (lf 14429642899) (lf 14429642899)) (node (lf 16980091053) (lf 9298240002412830916708) (lf 16980091053) (lf 16980091053)) (node (lf 1062975421309026468) (lf 127553281785876) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342673)) (node (node (lf 12013838499) (lf 9298122882434240004148) (lf 12013838499) (lf 12013838499)) (node (lf 7047028805) (lf 1022435872735952918) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 8191201135623248773156) (lf 8389533805) (lf 8389533805)) (lf 1144008872278605868))) (node (node (node (lf 1351813) (lf 126452897726542) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486564) (lf 1080987069562355788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51133264076821) (lf 15235317828) (lf 51133264076821) (lf 51133264076821)) (lf 17114783927)) (node (node (lf 11745239183) (lf 1080990363332509798) (lf 11745239183) (lf 11745239183)) (node (lf 34638307581975) (lf 1135033558256894036) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725718605901) (lf 792711602964267022) (lf 68725718605901) (lf 68725718605901)) (lf 3178785)) (node (node (lf 1269787) (lf 9297978763947629002798) (lf 1269787) (lf 1269787)) (node (lf 12819341489) (lf 1022401787203895308) (lf 12819341489) (lf 12819341489)) (node (lf 66528037642343) (lf 107762206408726) (lf 66528037642343) (lf 66528037642343)) (lf 3318163)) (node (node (lf 125906229502117) (lf 9298194940028278063156) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107553867) (lf 1044959918455324698) (lf 6107553867) (lf 6107553867)) (node (lf 16980484269) (lf 108862791794726) (lf 16980484269) (lf 16980484269)) (lf 1116988374025961518))) (node (node (node (lf 335897) (lf 125353251864660) (lf 335897) (lf 335897)) (node (lf 131403519221903) (lf 131948912214094) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609976631447) (lf 1022439175700070488) (lf 122609976631447) (lf 122609976631447)) (lf 1139548160517701820)) (node (node (lf 14026940559) (lf 1144052852743716988) (lf 14026940559) (lf 14026940559)) (node (lf 1499289) (lf 9371981935014948159574) (lf 1499289) (lf 1499289)) (node (lf 69825364418639) (lf 7674692289463813898254) (lf 69825364418639) (lf 69825364418639)) (lf 3457325)) (node (node (lf 14832607381) (lf 1080987067549089838) (lf 14832607381) (lf 14832607381)) (node (lf 97926090784102505085681668) (lf 124804099473422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835899593) (lf 127553684439066) (lf 136904835899593) (lf 136904835899593)) (lf 3482023)) (node (node (lf 127005875364007) (lf 963870381587464246) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 1022421580024102948) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 127555160834096) (lf 17114718439) (lf 17114718439)) (lf 1080962875541815348)))) (node (node (node (node (lf 548871) (lf 1135007170716205110) (lf 548871) (lf 548871)) (node (lf 1450153) (lf 9371972910223507357750) (lf 1450153) (lf 1450153)) (node (lf 1712209) (lf 16845684774) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 127556100358206) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1006739467) (lf 1144031962157006934) (lf 1006739467) (lf 1006739467)) (node (lf 11879702697) (lf 1135039055815114830) (lf 11879702697) (lf 11879702697)) (node (lf 136903762043081) (lf 84671790792716) (lf 136903762043081) (lf 136903762043081)) (lf 3211529)) (node (node (lf 10182836929063844724740) (lf 1026915279752036396) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8389107765) (lf 1117018066946818148) (lf 8389107765) (lf 8389107765)) (node (lf 1876195) (lf 6936714443421567451156) (lf 1876195) (lf 1876195)) (lf 3227975)) (node (node (lf 122058542629006) (lf 123157382545460) (lf 122058542629006) (lf 122058542629006)) (node (lf 963880284776317062) (lf 1022438071625023508) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958115) (lf 999920069864292384) (lf 1958115) (lf 1958115)) (lf 918828890909671468))) (node (node (node (lf 1335435) (lf 1144026464464650316) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 1080976068271833164) (lf 33538393350157) (lf 33538393350157)) (node (lf 1008921229187940496) (lf 1022439173821022268) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1024101) (lf 122059079008326) (lf 1024101) (lf 1024101))) (node (node (lf 9887797121270329483268) (lf 139653010219134) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1482805) (lf 126458870415444) (lf 1482805) (lf 1482805)) (node (lf 1558297154224209946) (lf 118756651761676) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195157)) (node (node (lf 1677910037) (lf 9371972904725949218860) (lf 1677910037) (lf 1677910037)) (node (lf 8523341871) (lf 9372081021903331885156) (lf 8523341871) (lf 8523341871)) (node (lf 1612349146718330918) (lf 6936714444521079078934) (lf 1612349146718330918) (lf 1612349146718330918)) (lf 3211609)) (node (node (lf 29140078370853) (lf 1026943872423198772) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512069) (lf 15234940950) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 107763145932836) (lf 7315693645) (lf 7315693645)) (lf 918829990421299246))) (node (node (node (lf 188423) (lf 136348502523982) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 8855464088253328293964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775721031) (lf 1022438074980466758) (lf 52232775721031) (lf 52232775721031)) (lf 2039929)) (node (node (lf 1140973581) (lf 1135033558861054054) (lf 1140973581) (lf 1140973581)) (node (lf 12819292327) (lf 1144046255204073556) (lf 12819292327) (lf 12819292327)) (node (lf 15101305051) (lf 8560027918612425900046) (lf 15101305051) (lf 15101305051)) (lf 3326241)) (node (node (lf 1269899) (lf 95663149400110) (lf 1269899) (lf 1269899)) (node (lf 1597507) (lf 1022413881831981068) (lf 1597507) (lf 1597507)) (node (lf 62129454227529) (lf 8560280124589605617686) (lf 62129454227529) (lf 62129454227529)) (lf 3457383)) (node (node (lf 8412526040113556504708) (lf 9372026952319524274228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698504387) (lf 124806381305888) (lf 14698504387) (lf 14698504387)) (node (lf 8523751535) (lf 122056931524646) (lf 8523751535) (lf 8523751535)) (lf 1144009971790233646))) (node (node (node (lf 1187975) (lf 136348368306260) (lf 1187975) (lf 1187975)) (node (lf 131404458745999) (lf 123159664312398) (lf 131404458745999) (lf 131404458745999)) (node (lf 135804116066455) (lf 1044959922884509788) (lf 135804116066455) (lf 135804116066455)) (lf 210015244501054)) (node (node (lf 936845489248256140) (lf 810742496564248620) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1482921) (lf 9372081014206750490710) (lf 1482921) (lf 1482921)) (node (lf 140202833862871) (lf 8117423154432903200782) (lf 140202833862871) (lf 140202833862871)) (lf 3424567)) (node (node (lf 120958896783508) (lf 9371972905825460846638) (lf 120958896783508) (lf 120958896783508)) (node (lf 125907571876035) (lf 1022425976594284558) (lf 125907571876035) (lf 125907571876035)) (node (lf 9150666052579048063144) (lf 936845484885409824) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3219847)) (node (node (lf 8486322024707362447494) (lf 1080963973643927606) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 121510062301325) (lf 1022435873675477028) (lf 121510062301325) (lf 121510062301325)) (node (lf 1974385) (lf 104466221613116) (lf 1974385) (lf 1974385)) (lf 1144013270325116980)))) (node (node (node (node (lf 286739) (lf 112159246417996) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 9298276005921082507318) (lf 3154485291) (lf 3154485291)) (node (lf 12396576851988690042896) (lf 1130517867491098672) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 8560226106682844512324) (lf 2023635) (lf 2023635))) (node (node (lf 9597722763) (lf 1026940570868416602) (lf 9597722763) (lf 9597722763)) (node (lf 132503030833321) (lf 1080981565829988436) (lf 132503030833321) (lf 132503030833321)) (node (lf 1117015867454570696) (lf 9395503116) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3326217)) (node (node (lf 810731505810817156) (lf 1135001672419541036) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548469) (lf 1135033564967960678) (lf 1548469) (lf 1548469)) (node (lf 1876069) (lf 96766955749396) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 19327623192) (lf 123157382594612) (lf 19327623192) (lf 19327623192)) (node (lf 1035945575395639430) (lf 16845537300) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859787) (lf 15570108448) (lf 1859787) (lf 1859787)) (lf 123156846125100))) (node (node (node (lf 1597603) (lf 117656804573262) (lf 1597603) (lf 1597603)) (node (lf 103915460059277) (lf 1008923977966075980) (lf 103915460059277) (lf 103915460059277)) (node (lf 8855446076609772716176) (lf 1022425979815510078) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 827445) (lf 122059750096976) (lf 827445) (lf 827445))) (node (node (lf 11611021453) (lf 1080989262411497479) (lf 11611021453) (lf 11611021453)) (node (lf 12148170901) (lf 139653010145364) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029675210) (lf 127552744914956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162391)) (node (node (lf 5972893717) (lf 9372062976718496792620) (lf 5972893717) (lf 5972893717)) (node (lf 17114325175) (lf 9372063008604333998182) (lf 17114325175) (lf 17114325175)) (node (lf 9076870068535266394310) (lf 91269531746326) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359067)) (node (node (lf 88253503491431971867082756) (lf 1144037462735044660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 1022408385213284378) (lf 14027399365) (lf 14027399365)) (node (lf 16175177957) (lf 120957285662756) (lf 16175177957) (lf 16175177957)) (lf 981880385338818606))) (node (node (node (lf 1237127) (lf 139647037456462) (lf 1237127) (lf 1237127)) (node (lf 34637904994319) (lf 9150666036628746534988) (lf 34637904994319) (lf 34637904994319)) (node (lf 1540282755513507910) (lf 16845946950) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 2072827)) (node (node (lf 2214731789) (lf 1135039056419192944) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 1008926177660452950) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305037) (lf 8117315068041846112270) (lf 15101305037) (lf 15101305037)) (lf 3227941)) (node (node (lf 10403094669) (lf 123156979941422) (lf 10403094669) (lf 10403094669)) (node (lf 14161584323) (lf 1022431474018287628) (lf 14161584323) (lf 14161584323)) (node (lf 136904835916005) (lf 792718200034033690) (lf 136904835916005) (lf 136904835916005)) (lf 3391851)) (node (node (lf 56628540153895) (lf 918834385179476022) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 124808529051680) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927759) (lf 104465416306736) (lf 7449927759) (lf 7449927759)) (lf 98965106835508))) (node (node (node (lf 1187973) (lf 139646903238740) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651726) (lf 1135024762163740750) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076770979996205891734) (lf 15235530846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1148555360443678910)) (node (node (lf 1812127763) (lf 8412526040109193527340) (lf 1812127763) (lf 1812127763)) (node (lf 16711590041) (lf 1144037465285181530) (lf 16711590041) (lf 16711590041)) (node (lf 17114587355) (lf 108861181181966) (lf 17114587355) (lf 17114587355)) (lf 3473723)) (node (node (lf 12819062935) (lf 9298276001523035996206) (lf 12819062935) (lf 12819062935)) (node (lf 8412634141899923931268) (lf 16845488142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052578913616040) (lf 990895278289027104) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359103)) (node (node (lf 3288670247) (lf 8855401025763917086774) (lf 3288670247) (lf 3288670247)) (node (lf 8117504253868195217548) (lf 15235055652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510795824) (lf 8117540273311982485564) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 100064484294710)))) (node (node (node (node (lf 1204357) (lf 123158993625164) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 123158993158220) (lf 11745468587) (lf 11745468587)) (node (lf 123709085556937) (lf 1044959919931719728) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 122058944790596) (lf 1859795) (lf 1859795))) (node (node (lf 10403045515) (lf 1135026961925505114) (lf 10403045515) (lf 10403045515)) (node (lf 16174686353) (lf 123159932780628) (lf 16174686353) (lf 16174686353)) (node (lf 9150593986187843141784) (lf 96766418878476) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3260685)) (node (node (lf 10256777044238889312262) (lf 1008926174841880620) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 2072765) (lf 1144052858850623612) (lf 2072765) (lf 2072765)) (node (lf 1062977070778040516) (lf 8560181044298291658772) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3178833)) (node (node (lf 2617548835) (lf 1135006070466052148) (lf 2617548835) (lf 2617548835)) (node (lf 5973286983) (lf 1022408384944848918) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 91270471270436) (lf 1663147) (lf 1663147)) (lf 1080958477495304236))) (node (node (node (lf 303109) (lf 15033491534) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 8855419052257054507084) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 15235268670) (lf 14698569923) (lf 14698569923)) (node (lf 16712130775) (lf 127558247841886) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 1135032459349426276) (lf 1171471) (lf 1171471)) (node (lf 12685058197) (lf 1135032458745249876) (lf 12685058197) (lf 12685058197)) (node (lf 9224371956382669815962) (lf 7305586271203111387150) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326231)) (node (node (lf 14563877015) (lf 819750795330633774) (lf 14563877015) (lf 14563877015)) (node (lf 12819292335) (lf 9372081032898448162936) (lf 12819292335) (lf 12819292335)) (node (lf 9076870067985174806694) (lf 103364159832086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490139)) (node (node (lf 125905692565667) (lf 9298185932829023305780) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 1022425977399590938) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 96768163708966) (lf 16980484325) (lf 16980484325)) (lf 1026916381612605486))) (node (node (node (lf 204807) (lf 119855827861588) (lf 204807) (lf 204807)) (node (lf 91277957943850287122169870) (lf 9372081008709192351820) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610110881943) (lf 1130531063778312272) (lf 122610110881943) (lf 122610110881943)) (lf 139105000063196)) (node (node (lf 5436088337) (lf 1135043454465704056) (lf 5436088337) (lf 5436088337)) (node (lf 1499317) (lf 1080987070233444438) (lf 1499317) (lf 1499317)) (node (lf 1826911) (lf 7674638246268285353998) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 14832328845) (lf 1144009971320127534) (lf 14832328845) (lf 14832328845)) (node (lf 1613893) (lf 1044959917515800588) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 103364428267546) (lf 136904835915977) (lf 136904835915977)) (lf 3375473)) (node (node (lf 127005338443943) (lf 981884780365332534) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132727140365) (lf 1859616) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 114361021104176) (lf 7449731119) (lf 7449731119)) (lf 1026919680013271092))) (node (node (node (lf 1253521) (lf 123159664713814) (lf 1253521) (lf 1253521)) (node (lf 62125695688749) (lf 1135026961187029070) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106603593) (lf 639588115048153100) (lf 48934106603593) (lf 48934106603593)) (lf 3162371)) (node (node (lf 14161191059) (lf 819749695819005996) (lf 14161191059) (lf 14161191059)) (node (lf 4228358171) (lf 9298194960918998990938) (lf 4228358171) (lf 4228358171)) (node (lf 123710025212113) (lf 122055320911886) (lf 123710025212113) (lf 123710025212113)) (lf 3547567)) (node (node (lf 14966841499) (lf 1008906384169156660) (lf 14966841499) (lf 14966841499)) (node (lf 1630279) (lf 1022407285298987028) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 891820483057057824) (lf 909355) (lf 909355)) (lf 3473791)) (node (node (lf 7046832169) (lf 9150566945342316298294) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898083468) (lf 1022424878693253158) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507191877809) (lf 122058407919676) (lf 132507191877809) (lf 132507191877809)) (lf 123157517213750))))) (node (node (node (node (node (lf 548869) (lf 1116992772072472630) (lf 548869) (lf 548869)) (node (lf 11879653541) (lf 8486529194683838267446) (lf 11879653541) (lf 11879653541)) (node (lf 52232104501263) (lf 1022439172344627238) (lf 52232104501263) (lf 52232104501263)) (node (lf 1085498367919587504) (lf 118760007204926) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1646761) (lf 1135024762768031830) (lf 1646761) (lf 1646761)) (node (lf 11216124826914660876304) (lf 1135032458745249870) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709622509769) (lf 7231790286609372577804) (lf 123709622509769) (lf 123709622509769)) (lf 3514795)) (node (node (lf 14161240211) (lf 1116987273641574444) (lf 14161240211) (lf 14161240211)) (node (lf 172627486654490) (lf 9372081016405773746266) (lf 172627486654490) (lf 172627486654490)) (node (lf 123709958095056) (lf 792714901499150356) (lf 123709958095056) (lf 123709958095056)) (lf 3293509)) (node (node (lf 104463940632718) (lf 9150503893848021368884) (lf 104463940632718) (lf 104463940632718)) (node (lf 98531217821732469624815622) (lf 1022425976996937748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056429) (lf 13288128544) (lf 2056429) (lf 2056429)) (lf 783720902222528556))) (node (node (node (lf 1335431) (lf 1117004866834595916) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 123158993207372) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 1022431477239513148) (lf 132506252353737) (lf 132506252353737)) (node (lf 991333) (lf 118760544075846) (lf 991333) (lf 991333))) (node (node (lf 9887652990688889487364) (lf 126458870685798) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388643) (lf 1135026961187029076) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154291458122) (lf 107761535320076) (lf 1558297154291458122) (lf 1558297154291458122)) (lf 3244303)) (node (node (lf 14429905047) (lf 1135030262943416364) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 9372026978707803340900) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 84672461881366) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 12013854883) (lf 1008926175378751540) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 1022438071759241238) (lf 5973352521) (lf 5973352521)) (node (lf 7584194637) (lf 103365099356196) (lf 7584194637) (lf 7584194637)) (lf 810743599364210734))) (node (node (node (lf 1613957) (lf 131950321729614) (lf 1613957) (lf 1613957)) (node (lf 8707655931444491223180) (lf 1135030265090900044) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972254741) (lf 16845930564) (lf 48933972254741) (lf 48933972254741)) (lf 16577781975)) (node (node (lf 11745222795) (lf 1080990363466727526) (lf 11745222795) (lf 11745222795)) (node (lf 170428463505446) (lf 1144040757645852756) (lf 170428463505446) (lf 170428463505446)) (node (lf 68725718556749) (lf 936826793187606542) (lf 68725718556749) (lf 68725718556749)) (lf 3211553)) (node (node (lf 6107127819) (lf 918829987132964910) (lf 6107127819) (lf 6107127819)) (node (lf 1564849) (lf 124803965255692) (lf 1564849) (lf 1564849)) (node (lf 62129454243913) (lf 108861718052886) (lf 62129454243913) (lf 62129454243913)) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 9371981916323250487348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980291) (lf 15234973722) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 114360350015526) (lf 15906480301) (lf 15906480301)) (lf 1116988374160179246))) (node (node (node (lf 598041) (lf 125353386082388) (lf 598041) (lf 598041)) (node (lf 96218744414351) (lf 136347495596110) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 1044959922616074328) (lf 118211661586583) (lf 118211661586583)) (lf 2089087)) (node (node (lf 11879456909) (lf 1144052852877934716) (lf 11879456909) (lf 11879456909)) (node (lf 2039991) (lf 9298239994716249522262) (lf 2039991) (lf 2039991)) (node (lf 1576312102422495310) (lf 8117414147233648443406) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3457327)) (node (node (lf 14832607373) (lf 1135030263077634094) (lf 14832607373) (lf 14832607373)) (node (lf 97926681079912863791333380) (lf 1022407284896333838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803273) (lf 936838887815544864) (lf 136905372803273) (lf 136905372803273)) (lf 3252619)) (node (node (lf 6715398561535624495238) (lf 981884780365381686) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 121510062301381) (lf 1022424878559035428) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 7674701321951836094524) (lf 16040911023) (lf 16040911023)) (lf 1080962875676033076)))) (node (node (node (node (lf 155659) (lf 1144014369970962486) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 9298194941127789690934) (lf 15637815465) (lf 15637815465)) (node (lf 62127843434573) (lf 1022420481317765168) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085497268139327664) (lf 7674737355146901635140) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1812045835) (lf 123159933132890) (lf 1812045835) (lf 1812045835)) (node (lf 11879702673) (lf 1135043453861691470) (lf 11879702673) (lf 11879702673)) (node (lf 136903762043033) (lf 738667307118886924) (lf 136903762043033) (lf 136903762043033)) (lf 3227913)) (node (node (lf 10182981044251920580612) (lf 1035922479140995116) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8389107757) (lf 1135032465456332900) (lf 8389107757) (lf 8389107757)) (node (lf 1892579) (lf 7231862348601457147924) (lf 1892579) (lf 1892579)) (lf 3260743)) (node (node (lf 122058542596238) (lf 1116991671688085556) (lf 122058542596238) (lf 122058542596238)) (node (lf 1035937878814244998) (lf 1022439171136667668) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056431) (lf 1044956066809085984) (lf 2056431) (lf 2056431)) (lf 94566926106668))) (node (node (node (lf 1597579) (lf 8926167118) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 1117004865827668044) (lf 33538124849165) (lf 33538124849165)) (node (lf 1080978823225868432) (lf 1044959920737026108) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1024085) (lf 127556637229126) (lf 1024085) (lf 1024085))) (node (node (lf 9731940491) (lf 1035953267547095140) (lf 9731940491) (lf 9731940491)) (node (lf 33538661720085) (lf 131956428636244) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610379350227) (lf 8191345237617185357836) (lf 122610379350227) (lf 122610379350227)) (lf 3227925)) (node (node (lf 2214797335) (lf 9371981911925203976236) (lf 2214797335) (lf 2214797335)) (node (lf 69823216672815) (lf 9298240003512342544486) (lf 69823216672815) (lf 69823216672815)) (node (lf 1612349146650951718) (lf 7674584207470803320854) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3227993)) (node (node (lf 55528357437477) (lf 1080987067951743028) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399367) (lf 16845553686) (lf 14027399367) (lf 14027399367)) (node (lf 8389501005) (lf 108862657576996) (lf 8389501005) (lf 8389501005)) (lf 918829990555516974))) (node (node (node (lf 319495) (lf 138547391594574) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 9150611993433217990732) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 1022439174492110918) (lf 52232775720983) (lf 52232775720983)) (lf 16712130777)) (node (node (lf 2214731791) (lf 1135033558995271782) (lf 2214731791) (lf 2214731791)) (node (lf 12819292311) (lf 1135043453861691476) (lf 12819292311) (lf 12819292311)) (node (lf 14832853197) (lf 90169483231246) (lf 14832853197) (lf 14832853197)) (lf 3506467)) (node (node (lf 1794203) (lf 123156979892270) (lf 1794203) (lf 1794203)) (node (lf 4765294659) (lf 1022420478901846028) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227497) (lf 120956346138646) (lf 62129454227497) (lf 62129454227497)) (lf 3506535)) (node (node (lf 8412526040113757855876) (lf 9298276004821570879540) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14698504331) (lf 124807186710560) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 127554489745446) (lf 7584211023) (lf 7584211023)) (lf 1144009971924451374))) (node (node (node (lf 1253511) (lf 136348502523988) (lf 1253511) (lf 1253511)) (node (lf 7010555477762724118670) (lf 1026938369496236110) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571270) (lf 15235514460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1720444884026638398)) (node (node (lf 1204243) (lf 7896017206044386557996) (lf 1204243) (lf 1204243)) (node (lf 1482905) (lf 1026943874973335642) (lf 1482905) (lf 1482905)) (node (lf 15101321431) (lf 8560145012202737745934) (lf 15101321431) (lf 15101321431)) (lf 3473719)) (node (node (lf 120958896783500) (lf 9371981913024715604014) (lf 120958896783500) (lf 120958896783500)) (node (lf 125907840311491) (lf 1022431474152505358) (lf 125907840311491) (lf 125907840311491)) (node (lf 8855486620552901755048) (lf 11811553312) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375485)) (node (node (lf 8486322024707295297670) (lf 1116992771199762486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323533) (lf 1022438072698765348) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 107764756545596) (lf 62129454063665) (lf 62129454063665)) (lf 1144013270459334708)))) (node (node (node (node (lf 548883) (lf 963882479369502796) (lf 548883) (lf 548883)) (node (lf 368683) (lf 9372062982216054931510) (lf 368683) (lf 368683)) (node (lf 101553901283135817486237712) (lf 1022435874480783408) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 114362363281476) (lf 2023603) (lf 2023603))) (node (node (lf 10403029131) (lf 1035947770123173978) (lf 10403029131) (lf 10403029131)) (node (lf 11879686289) (lf 1117010363385823316) (lf 11879686289) (lf 11879686289)) (node (lf 1008925627905540248) (lf 7231862344203410636812) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3178765)) (node (node (lf 1237015) (lf 1144008871808499756) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 1144040764222718054) (lf 16980091061) (lf 16980091061)) (node (lf 57731139018789) (lf 103364025614356) (lf 57731139018789) (lf 57731139018789)) (lf 3408207)) (node (node (lf 19327623184) (lf 1026919677798547508) (lf 19327623184) (lf 19327623184)) (node (lf 1646665) (lf 1022401787874983958) (lf 1646665) (lf 1646665)) (node (lf 1859755) (lf 7231871364596804927524) (lf 1859755) (lf 1859755)) (lf 1026915281966759980))) (node (node (node (lf 7158066364012550996100) (lf 119855693643854) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 9298122895628379537484) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698602707) (lf 1022431477373730878) (lf 14698602707) (lf 14698602707)) (node (lf 696373) (lf 127557308317776) (lf 696373) (lf 696373))) (node (node (lf 13758505101) (lf 1080989263955099748) (lf 13758505101) (lf 13758505101)) (node (lf 103915996995749) (lf 1035953265466703956) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224371956933029675162) (lf 7674512145478718750734) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211543)) (node (node (lf 5972959257) (lf 9372080991117006307372) (lf 5972959257) (lf 5972959257)) (node (lf 1564847) (lf 9372081023002843512934) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266394278) (lf 7010555464011580047382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391835)) (node (node (lf 88255274378863047984037892) (lf 8486529193584326639668) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 1022413882771505178) (lf 14564270277) (lf 14564270277)) (node (lf 16980517101) (lf 127554355527716) (lf 16980517101) (lf 16980517101)) (lf 123156980342830))) (node (node (node (lf 1368199) (lf 117656670355540) (lf 1368199) (lf 1368199)) (node (lf 34637770743823) (lf 9298239989218691383372) (lf 34637770743823) (lf 34637770743823)) (node (lf 122610110882003) (lf 1022435876628267088) (lf 122610110882003) (lf 122610110882003)) (lf 2089211)) (node (node (lf 3288473613) (lf 1135039056553410672) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 8855419057754612645974) (lf 135802505322647) (lf 135802505322647)) (node (lf 16980386013) (lf 8560036925811680657422) (lf 16980386013) (lf 16980386013)) (lf 3260709)) (node (node (lf 12684845205) (lf 1080959575597416494) (lf 12684845205) (lf 12684845205)) (node (lf 13624729795) (lf 1022435872064864268) (lf 13624729795) (lf 13624729795)) (node (lf 128108608659625) (lf 10335027226) (lf 128108608659625) (lf 128108608659625)) (lf 3457387)) (node (node (lf 56628540203047) (lf 8412634131997808754742) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 124809065988128) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 107763951239216) (lf 7449927727) (lf 7449927727)) (lf 98964972666932))) (node (node (node (lf 1253509) (lf 139647037456468) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715618958) (lf 123159932780622) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061472918) (lf 16846143582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1148555360443547838)) (node (node (lf 10134659219) (lf 9150395803058917769260) (lf 10134659219) (lf 10134659219)) (node (lf 2039977) (lf 8486529214475047567450) (lf 2039977) (lf 2039977)) (node (lf 17114587351) (lf 114358739402766) (lf 17114587351) (lf 17114587351)) (lf 3506491)) (node (node (lf 14966546583) (lf 9372062977818008420398) (lf 14966546583) (lf 14966546583)) (node (lf 1026930679425286276) (lf 1022399588717477908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909421) (lf 999902477677985824) (lf 909421) (lf 909421)) (lf 3383707)) (node (node (lf 7046766631) (lf 9298122883533751631926) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 16845668388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488242360368) (lf 118759872987196) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 100064618512438)))) (node (node (node (node (lf 1335429) (lf 1026932874152804428) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 1135019264605536332) (lf 11611234467) (lf 11611234467)) (node (lf 132505178579145) (lf 15235153968) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859763) (lf 127556503011396) (lf 1859763) (lf 1859763))) (node (node (lf 11476787339) (lf 1144034161046044762) (lf 11476787339) (lf 11476787339)) (node (lf 8855234388183685070992) (lf 1026940568519524436) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117015867454455960) (lf 8117414146134136815628) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3293453)) (node (node (lf 12282175639) (lf 9150566939844758159404) (lf 12282175639) (lf 12282175639)) (node (lf 12685058221) (lf 8855473108646722584676) (lf 12685058221) (lf 12685058221)) (node (lf 1062977070778040484) (lf 108861583835156) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3211601)) (node (node (lf 1306066984232058915) (lf 1144013269855010868) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 7047028807) (lf 1022420479572934678) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023323630321834) (lf 7674638258362913259556) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 1116987274514333740))) (node (node (node (lf 565253) (lf 125353251864654) (lf 565253) (lf 565253)) (node (lf 130303739076749) (lf 9150566957436944203852) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 16845881406) (lf 14698569875) (lf 14698569875)) (lf 16712130743)) (node (node (lf 9961448974183116652550) (lf 1135032459483644004) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148056213) (lf 1144039658134208596) (lf 12148056213) (lf 12148056213)) (node (lf 1810525) (lf 7674521152677973508110) (lf 1810525) (lf 1810525)) (lf 3162395)) (node (node (lf 1253525) (lf 1008906383766503470) (lf 1253525) (lf 1253525)) (node (lf 140200551833775) (lf 1022395190134030348) (lf 140200551833775) (lf 140200551833775)) (node (lf 1908841) (lf 7674701301061115166742) (lf 1908841) (lf 1908841)) (lf 3539291)) (node (node (lf 125906229436579) (lf 9371972909123995729972) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638143177) (lf 1022431474957811738) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 103365233573926) (lf 15906676941) (lf 15906676941)) (lf 1035923580867362862))) (node (node (node (lf 204817) (lf 15033475156) (lf 204817) (lf 204817)) (node (lf 97318524510351) (lf 117653516222542) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804250415303) (lf 15235416144) (lf 135804250415303) (lf 135804250415303)) (lf 139105000063164)) (node (node (lf 5436219409) (lf 1135043454599921784) (lf 5436219409) (lf 5436219409)) (node (lf 12282405033) (lf 1135030265761988694) (lf 12282405033) (lf 12282405033)) (node (lf 52232909938767) (lf 8117360104038119899150) (lf 52232909938767) (lf 52232909938767)) (lf 3227943)) (node (node (lf 14832607387) (lf 9298122879135705120814) (lf 14832607387) (lf 14832607387)) (node (lf 46734412128323) (lf 15234859020) (lf 46734412128323) (lf 46734412128323)) (node (lf 136905372803301) (lf 104463939911706) (lf 136905372803301) (lf 136905372803301)) (lf 3408241)) (node (node (lf 127005875314855) (lf 1080963973643878454) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132458639373) (lf 1022408385884373028) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 118759067680816) (lf 16175194343) (lf 16175194343)) (lf 1026919680147488820))) (node (node (node (lf 1384593) (lf 1026938371845161046) (lf 1384593) (lf 1384593)) (node (lf 62125695688745) (lf 125359358771278) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426882133) (lf 6493893502061884063756) (lf 66526426882133) (lf 66526426882133)) (lf 3195139)) (node (node (lf 10403111059) (lf 9297978762848117375020) (lf 10403111059) (lf 10403111059)) (node (lf 4093992987) (lf 9371981937213971415130) (lf 4093992987) (lf 4093992987)) (node (lf 123710025179345) (lf 127552879132686) (lf 123710025179345) (lf 123710025179345)) (lf 3178821)) (node (node (lf 12819030159) (lf 8855256909476329340980) (lf 12819030159) (lf 12819030159)) (node (lf 47834058006599) (lf 1022408384810631188) (lf 47834058006599) (lf 47834058006599)) (node (lf 614443) (lf 990899676335603744) (lf 614443) (lf 614443)) (lf 3506559)) (node (node (lf 11342766245) (lf 9298140897932261146678) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784583) (lf 1022425978204897318) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507057856689) (lf 127555966140476) (lf 132507057856689) (lf 132507057856689)) (lf 123157517230134))))) (node (node (node (node (node (lf 90119) (lf 1116992772206690358) (lf 90119) (lf 90119)) (node (lf 1384613) (lf 8855464076158700388406) (lf 1384613) (lf 1384613)) (node (lf 100949364644900102929465414) (lf 1044959919260631078) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8892402629997261095088) (lf 120959030493246) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7379454317793767374980) (lf 1135024762902249558) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702701) (lf 1080990361923141710) (lf 11879702701) (lf 11879702701)) (node (lf 136904298930391) (lf 81373255860236) (lf 136904298930391) (lf 136904298930391)) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 981879282807242796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 1035953273654001764) (lf 1548349) (lf 1548349)) (node (lf 123709958062288) (lf 936830091722489876) (lf 123709958062288) (lf 123709958062288)) (lf 3342661)) (node (node (lf 122056126677134) (lf 9298077846437966217268) (lf 122056126677134) (lf 122056126677134)) (node (lf 98531217821735768226848774) (lf 1022431474555158548) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941707) (lf 13959299104) (lf 1941707) (lf 1941707)) (lf 810742499852582956))) (node (node (node (lf 1597575) (lf 1135019265209892940) (lf 1597575) (lf 1597575)) (node (lf 33538393350181) (lf 1026932871938080844) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353681) (lf 1022435875286089788) (lf 132506252353681) (lf 132506252353681)) (node (lf 991317) (lf 8560280150977884684358) (lf 991317) (lf 991317))) (node (node (lf 9887797105876965343236) (lf 138553498591356) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388627) (lf 1144034160575987796) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154291458074) (lf 108861046964236) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3260687)) (node (node (lf 7896026202252887867526) (lf 1144037462198173740) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309039) (lf 9298276031209849946212) (lf 4228309039) (lf 4228309039)) (node (lf 57731273252903) (lf 936831191234117654) (lf 57731273252903) (lf 57731273252903)) (lf 3473751)) (node (node (lf 8338730055520019054755) (lf 9150566944242804670516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 1022439171270885398) (lf 7047094345) (lf 7047094345)) (node (lf 7584194605) (lf 7674701308757696561188) (lf 7584194605) (lf 7584194605)) (lf 819750798618968110))) (node (node (node (lf 1105927) (lf 131950455947342) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486540) (lf 1144037464345657420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132995510293) (lf 1022431477910601798) (lf 51132995510293) (lf 51132995510293)) (lf 16577781943)) (node (node (lf 783705509597364358) (lf 1117019160351539302) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282388647) (lf 1117024657037197396) (lf 12282388647) (lf 12282388647)) (node (lf 1567303803656110156) (lf 9529720846) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3244321)) (node (node (lf 1270064574753816586) (lf 1008918478394589230) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1548465) (lf 1022407284762116108) (lf 1548465) (lf 1548465)) (node (lf 62129454243881) (lf 114359276273686) (lf 62129454243881) (lf 62129454243881)) (lf 3408231)) (node (node (lf 8412490009117514285188) (lf 9150666023434607001652) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698520779) (lf 124805575901216) (lf 14698520779) (lf 14698520779)) (node (lf 1957999) (lf 118758396592166) (lf 1957999) (lf 1957999)) (lf 1135002772535476270))) (node (node (node (lf 598057) (lf 126452897726548) (lf 598057) (lf 598057)) (node (lf 105015105904783) (lf 138546787287118) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609976533143) (lf 15235481688) (lf 122609976533143) (lf 122609976533143)) (lf 210015244632158)) (node (node (lf 14026940557) (lf 6641611587432091074604) (lf 14026940557) (lf 14026940557)) (node (lf 16711606441) (lf 9298276023513268551766) (lf 16711606441) (lf 16711606441)) (node (lf 123710025195735) (lf 8560136005003482988558) (lf 123710025195735) (lf 123710025195735)) (lf 3211569)) (node (node (lf 103364428988556) (lf 1144037462332391470) (lf 103364428988556) (lf 103364428988556)) (node (lf 97926681115941660810297348) (lf 1022408384407977998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803241) (lf 990882084149297184) (lf 136905372803241) (lf 136905372803241)) (lf 3449251)) (node (node (lf 8486285992611741450374) (lf 123157516812342) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724033677) (lf 1022425978070679588) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 7969849227131725791292) (lf 17114718383) (lf 17114718383)) (lf 1116991672560844852)))) (node (node (node (node (lf 286731) (lf 112159112151116) (lf 286731) (lf 286731)) (node (lf 1908905) (lf 9298239977124063477814) (lf 1908905) (lf 1908905)) (node (lf 62127843434513) (lf 1022424879364341808) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056439) (lf 8560181070686570725444) (lf 2056439) (lf 2056439))) (node (node (lf 1812062219) (lf 123159933149274) (lf 1812062219) (lf 1812062219)) (node (lf 16174686383) (lf 1144050653250650190) (lf 16174686383) (lf 16174686383)) (node (lf 136904298930377) (lf 792710503452639244) (lf 136904298930377) (lf 136904298930377)) (lf 3260681)) (node (node (lf 12147925139) (lf 1080958476085788716) (lf 12147925139) (lf 12147925139)) (node (lf 68723570810925) (lf 1144039664711090276) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859779) (lf 90169885884436) (lf 1859779) (lf 1859779)) (lf 3342663)) (node (node (lf 158331889188880) (lf 1135006070466002996) (lf 158331889188880) (lf 158331889188880)) (node (lf 8486466154191170060422) (lf 1044959918052671508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958091) (lf 14764703776) (lf 1958091) (lf 1958091)) (lf 94566926155820))) (node (node (node (lf 1335443) (lf 9060384846) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 1135019264605585484) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1080987069898653840) (lf 15235252284) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1024053) (lf 8560280156475442823248) (lf 1024053) (lf 1024053))) (node (node (lf 11610988683) (lf 1035953267681312868) (lf 11610988683) (lf 11610988683)) (node (lf 3557072917) (lf 136354475212884) (lf 3557072917) (lf 3557072917)) (node (lf 122610379350219) (lf 120955675049996) (lf 122610379350219) (lf 122610379350219)) (lf 3277077)) (node (node (lf 5972893719) (lf 9372026947921477763116) (lf 5972893719) (lf 5972893719)) (node (lf 12819292335) (lf 9372026979807314968678) (lf 12819292335) (lf 12819292335)) (node (lf 128108608413863) (lf 8117306065240637866006) (lf 128108608413863) (lf 128108608413863)) (lf 3277145)) (node (node (lf 55528894308389) (lf 1117015864970772532) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270279) (lf 124804904779802) (lf 14564270279) (lf 14564270279)) (node (lf 8389500973) (lf 114360215797796) (lf 8389500973) (lf 8389500973)) (lf 95666571952174))) (node (node (node (lf 581639) (lf 138547525812302) (lf 581639) (lf 581639)) (node (lf 34637904994343) (lf 8855473095452583051340) (lf 34637904994343) (lf 34637904994343)) (node (lf 48934106488855) (lf 1044959921408114758) (lf 48934106488855) (lf 48934106488855)) (lf 16712016089)) (node (node (lf 3288473615) (lf 1144040758115811430) (lf 3288473615) (lf 3288473615)) (node (lf 12282290327) (lf 1144050653250650196) (lf 12282290327) (lf 12282290327)) (node (lf 16980353243) (lf 6936723447322287325198) (lf 16980353243) (lf 16980353243)) (lf 3178789)) (node (node (lf 14698111123) (lf 1135002771931119662) (lf 14698111123) (lf 14698111123)) (node (lf 13356277955) (lf 1022421578413490188) (lf 13356277955) (lf 13356277955)) (node (lf 108807456308923179341512744) (lf 122055857782806) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211625)) (node (node (lf 1368103) (lf 9372062981116543303732) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 124807723647008) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 103365904662576) (lf 7584210991) (lf 7584210991)) (lf 819754097153851444))) (node (node (node (lf 1384583) (lf 138547391594580) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651750) (lf 1080981565829988430) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8191327264458147414166) (lf 16846127196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1720444884026638398)) (node (node (lf 1543675923) (lf 8043591158634331406380) (lf 1543675923) (lf 1543675923)) (node (lf 2039989) (lf 1080987070501879898) (lf 2039989) (lf 2039989)) (node (lf 17114603743) (lf 104463134605326) (lf 17114603743) (lf 17114603743)) (lf 3359035)) (node (node (lf 120958896734348) (lf 9298239972726016966702) (lf 120958896734348) (lf 120958896734348)) (node (lf 125907840344261) (lf 1044959917650018318) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150634525732254580904) (lf 855787287454646304) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391869)) (node (node (lf 1384489) (lf 1135007169977679926) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 1022439172210409508) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992464) (lf 108864268189756) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 918834388602028086)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963882479503720524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 385067) (lf 9372080996614564446262) (lf 385067) (lf 385067)) (node (lf 12396716465226540187664) (lf 1022438073504071728) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056419) (lf 118760409858116) (lf 2056419) (lf 2056419))) (node (node (lf 11476770955) (lf 1117012563415990362) (lf 11476770955) (lf 11476770955)) (node (lf 16174686381) (lf 1135024762163740756) (lf 16174686381) (lf 16174686381)) (node (lf 1117015867454570648) (lf 90169349013516) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3195149)) (node (node (lf 10256632912558071889926) (lf 1008923975818592300) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548461) (lf 1135039062526099568) (lf 1548461) (lf 1548461)) (node (lf 7315693637) (lf 104463537258516) (lf 7315693637) (lf 7315693637)) (lf 3457359)) (node (node (lf 158331889188880) (lf 1080962874132299828) (lf 158331889188880) (lf 158331889188880)) (node (lf 4899528773) (lf 124804636344342) (lf 4899528773) (lf 4899528773)) (node (lf 2056395) (lf 7674593222366639472676) (lf 2056395) (lf 2056395)) (lf 1035922481221517356))) (node (node (node (lf 106501) (lf 119855827861582) (lf 106501) (lf 106501)) (node (lf 97318390243469) (lf 1008926176989364300) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 1022435875420307518) (lf 14430134467) (lf 14430134467)) (node (lf 17114800375) (lf 122060555403356) (lf 17114800375) (lf 17114800375))) (node (node (lf 13758734477) (lf 1117018060839911524) (lf 13758734477) (lf 13758734477)) (node (lf 99517816152213) (lf 1080989262411497556) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029609626) (lf 8559955861018387841038) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227927)) (node (node (lf 10268893333) (lf 8855247898978539700270) (lf 10268893333) (lf 10268893333)) (node (lf 17114325167) (lf 9298276037806919712880) (lf 17114325167) (lf 17114325167)) (node (lf 8781695141208057757862) (lf 96767089967126) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440987)) (node (node (lf 88255274414891845003001860) (lf 8855464075059188760628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 1022420479841370138) (lf 15638012101) (lf 15638012101)) (node (lf 16175177933) (lf 6936768496512700645414) (lf 16175177933) (lf 16175177933)) (lf 123156980359214))) (node (node (node (lf 1630343) (lf 117656804573268) (lf 1630343) (lf 1630343)) (node (lf 34637770711055) (lf 9298276018015710412876) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311441748119) (lf 1022438075651555408) (lf 119311441748119) (lf 119311441748119)) (lf 2056411)) (node (node (lf 5435957261) (lf 1144046255673950320) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 9150566962934502342742) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353229) (lf 91268994875406) (lf 16980353229) (lf 16980353229)) (lf 3309861)) (node (node (lf 14832328853) (lf 1116988373153251374) (lf 14832328853) (lf 14832328853)) (node (lf 14161600707) (lf 1022438071088152588) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803303) (lf 96767358402586) (lf 136905372803303) (lf 136905372803303)) (lf 3506539)) (node (node (lf 88858040197222780681601030) (lf 9298077847537477845046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132727140421) (lf 124809334456352) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735119) (lf 8560181059691454447664) (lf 8523735119) (lf 8523735119)) (lf 981883683739484212))) (node (node (node (lf 1384581) (lf 981902375437156438) (lf 1384581) (lf 1384581)) (node (lf 8781505959233624260750) (lf 1080983764853276750) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 15571116136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1148555359906676926)) (node (node (lf 10403094675) (lf 9297969755648862617644) (lf 10403094675) (lf 10403094675)) (node (lf 2039961) (lf 9298185953719744233562) (lf 2039961) (lf 2039961)) (node (lf 1144037465621479638) (lf 118756785979406) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3522875)) (node (node (lf 12819062927) (lf 9372080992216517935150) (lf 12819062927) (lf 12819062927)) (node (lf 1026932878448541828) (lf 1022401787740766228) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893003) (lf 12616957984) (lf 893003) (lf 893003)) (lf 3408255)) (node (node (lf 3288670245) (lf 8412697182392592056374) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 1022413883576811558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312604388730732592) (lf 8191345264005464424508) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 963870384875814966)))) (node (node (node (node (lf 1597573) (lf 1035940073407561804) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 1144026463994495052) (lf 11611234443) (lf 11611234443)) (node (lf 132506252353741) (lf 16845766704) (lf 132506252353741) (lf 132506252353741)) (node (lf 1728691) (lf 8117504250012521594950) (lf 1728691) (lf 1728691))) (node (node (lf 13624270987) (lf 1144034161180262490) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 1035947767908483156) (lf 12282405043) (lf 12282405043)) (node (lf 1794139) (lf 8191201122429109239820) (lf 1794139) (lf 1794139)) (lf 3326221)) (node (node (lf 14429659287) (lf 9298140892434703007788) (lf 14429659287) (lf 14429659287)) (node (lf 139100905971885) (lf 9298194966416557129828) (lf 139100905971885) (lf 139100905971885)) (node (lf 8707908163813707907236) (lf 114359142055956) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244369)) (node (node (lf 11208532131) (lf 1008923976355463220) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 1022425977131155478) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 96768029491236) (lf 1941613) (lf 1941613)) (lf 1135001673023848492))) (node (node (node (lf 1155205) (lf 125353386082382) (lf 1155205) (lf 1155205)) (node (lf 130304812884109) (lf 9298140910026889052236) (lf 130304812884109) (lf 130304812884109)) (node (lf 981902380672499858) (lf 1022431477776384068) (lf 981902380672499858) (lf 981902380672499858)) (lf 17114783975)) (node (node (lf 9961593089371192508422) (lf 1144039658604183652) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 846776247694688404) (lf 1080990361923141716) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 51133398294605) (lf 82472901722126) (lf 51133398294605) (lf 51133398294605)) (lf 3244315)) (node (node (lf 14563877013) (lf 8855256906177794457646) (lf 14563877013) (lf 14563877013)) (node (lf 17114325175) (lf 1022398488668962828) (lf 17114325175) (lf 17114325175)) (node (lf 62129454243941) (lf 104463671476246) (lf 62129454243941) (lf 62129454243941)) (lf 3195229)) (node (node (lf 99517413531813) (lf 8855473082258443518004) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302231115) (lf 1022438072027676698) (lf 5302231115) (lf 5302231115)) (node (lf 15906676909) (lf 8117423167627042734118) (lf 15906676909) (lf 15906676909)) (lf 1080959577006932014))) (node (node (node (lf 335889) (lf 15033073671) (lf 335889) (lf 335889)) (node (lf 97318524477583) (lf 119852807913550) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441649815) (lf 16846028880) (lf 119311441649815) (lf 119311441649815)) (lf 139104999932092)) (node (node (lf 9731956877) (lf 1144050653720461432) (lf 9731956877) (lf 9731956877)) (node (lf 16711606453) (lf 1144037465016746070) (lf 16711606453) (lf 16711606453)) (node (lf 69825364451415) (lf 8560081961807954444302) (lf 69825364451415) (lf 69825364451415)) (lf 3309863)) (node (node (lf 12684796045) (lf 1008926174976098350) (lf 12684796045) (lf 12684796045)) (node (lf 46734412161093) (lf 16845471756) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789388489) (lf 108861986488346) (lf 132506789388489) (lf 132506789388489)) (lf 3441009)) (node (node (lf 100617059360931) (lf 1116992771199713334) (lf 100617059360931) (lf 100617059360931)) (node (lf 100344827939109294114947140) (lf 1022413883442593828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114734831) (lf 120958090969136) (lf 17114734831) (lf 17114734831)) (lf 1035926879268028468))) (node (node (node (lf 1646737) (lf 1035945571099918422) (lf 1646737) (lf 1646737)) (node (lf 62125695672361) (lf 138553498501198) (lf 62125695672361) (lf 62125695672361)) (node (lf 12691760790363645214744) (lf 78074720927756) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3260675)) (node (node (lf 12013723795) (lf 918828887621337132) (lf 12013723795) (lf 12013723795)) (node (lf 172627486801962) (lf 9298239996915272777818) (lf 172627486801962) (lf 172627486801962)) (node (lf 123709890961617) (lf 7674521155976508391444) (lf 123709890961617) (lf 123709890961617)) (lf 3195205)) (node (node (lf 14966513807) (lf 9297978767246163886132) (lf 14966513807) (lf 14966513807)) (node (lf 56630687948871) (lf 1022413882368851988) (lf 56630687948871) (lf 56630687948871)) (node (lf 1630363545496010794) (lf 1044942872669356064) (lf 1630363545496010794) (lf 1630363545496010794)) (lf 3539327)) (node (node (lf 11879653543) (lf 1026943872557416502) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 1022431475763118118) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057660081) (lf 107764890763326) (lf 132507057660081) (lf 132507057660081)) (lf 1026920779524898870))))))
set_option maxRecDepth 524288 in
private def p27653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d7a637ceb50d153116363819895bf195c1bc84d9188a31bc22083dd144928de54d84c5146d2b4e26184c114492a06077811894d729ac54084dd15bd29ae26f84e114d529d65798a7509c62b4a785caf1148a12fc5584f0995e2137c56e4f07831e3a1674286969e0b109c04347678ba219ba375c7670dd51cb63b2872c9e071b0c780c7690d413bfe0c8872d1dfb1d943634efb8e961bca77ac2f713413a861938a168a53114c75085289dab13745484eb58ed61a5a4d3ceb509be269a75acad909c629ea63cc3290656250a3f0c7bb11e6185c307858d0c0a180c75a820b01d21f8463c80871cea015c29a8ef511991f863f08c798086011463c8bf50a2a31126d0c30d06161e1a3f0c0e90c1e082c75a86550c2e16340438e75004a015c29a82ef068e0b9414b83451daa3bd446887e110021e640d8830b0652368277acc791816149c62947bb91e6185c2c682f70f76157430286030a36147410580e9008a021c0128ed584160bbc14b81c48f7723cc2c687bb0416159c30248f38c1e16342b286030fbb0ee432847bb85ee1eec4798ed518620a6c3ee48f385ee1eec2cc858d0c123bd461882ef061623ca3eec2ef0fba398418587da8fbb0c2c3ee4ef5917622f4043842716193b5645d88bd134123ce3ee89bb0fb60c3404389a111e602cc1234eb58c1e05043284eb386fe20fa735c8931122021a536c4df09c229b261ec069036a26be368868a8f773b542ab8565041e3acc4d785990b1a0d041a382f705ca30f43048c1f1dea39ac3dd8c0b04de093c3dc47bb8caa0bdc4608e611d6a0cac3dd4ef58cae1954211842714fa2c3c5208ec515d91a3e347810d0eb21aba746c0691d1a1cba76cced90d193bce3968ed98eca1c7a76ac58d1d4d3ad62cc858d1cea021c02882768da71d9436948c1917e23040434eb38b1a1574753c3470c093a760718086935f0d0432a8b2b135e30f2721c141010d26be19482e51411269e2708a7293430a6c14c80868df710d41ab838a8def1bdc37d873c8e8b195431f85e30ce51c963b387248ddf1bbc4e685bb137218c44cc47158b9a10342bf8715080d1c663a287188e77172c26f873a931b0504105898581d2021a47ac6fb0ded1bbe37788f50b7e3aca3bac28706911d2e3b1874a8ee713bc72146ef8dde1dd43b68ef31d6a261426189af134e13a477a47518afe3a7437946ef861a1bbc3a889a71d4e273c3b98ed909e23b544c689a09db31d444d389af0b0e16140a68ed89def0ca417f4ea7842a13cc77b47518dde085418685850b021d444e78ea70cee0c9417f4ea789de26ba3a8c2151daa1d442cf8ea70afd3be638f8416931b1c444c64ef78b0e16142c0830305fe050c19284bb0c2619e277ac5870b0a12f40a684b69de7167c32c862b061a26e42df88f49de30dfc6284eef8ba2199a776c5930c3612e2775c37f0a513ba62da865c9dcf0edc0434ee58d861af63b486bc8ee31b243a9ce8d00d11c563a987710e293b8e08e80869dc317843044edf8eaa15fa76ec5df0ce13b6e2f0826e9db3132c25b476f8c5a2662341c6830edd3b5e20685f29d570f047554ed58bae263239ac7350ccd3b4e2e280b7048d1cce3ba87329da3175c3364ecf8bbe19da39ac7770d061cd425344978b96199a249c4930106125a23ac649024a0b62237c4750c2611ba766c5d9065a19a2765c5d10cd13b2610181fd0a393b1e286851103cd1cee72386668d0f1a1c3a8857e8d0b1a1439d4ec589863b0e27083c30bae199c760c42f09493afe3b887349d7b0f241e280349d77199c217c42f0e693ae63a487789d6f143c28880349d6b17042de89cd1d6718ac4dc4eb1886a13c425d471189c6199a331c7630e21134626886629d5f39043ad4ead897e1292755c7770d061cd426184a49d53172c3344ea787862632752c61f08ed1d263b387489d47084c13d82589c8b39142bf452d86fe14b2750c74b0ec61c9a74fc57f0e723a763b187549d370a5c1214e99816e092274bc21706093a5621a864909e2049423b46e58ec61b92749c1e50bca07a2748c0f502253a3e02a81e50bca39b2746c7590d1d3a2e1a7838c9d1304c4078810b03263a1e3558e858ed61b12741c43509693a06069818e9cff03ec07c86209c7f191c71f4e7d875a10b273dc041027a021a6c1c19f038d0d5602b835486030c341804d7f83fe07f41214d7b9af6360c1cb8d7e9af70e741d18d7a86ab0d541c54e3d9c7a0e4473cc3ab075a0fc273bc141077a39d211ec03f047a0fb405c4e7580aa08040434e738ed61b9a738c0570762021a737cd930bda361a368c76b0da139b60fe8055033e07a2735c055040207a400e8086800f0044003800100d20e0434487098ed21c22734c6550c6e399a20dc41b010d399e2f383370ce5399632985bb0cb9398e32984d50636197a730c2f505ee021a3abc3bb010d1c4e03d849482a31c4c2bf86850ead053e0a781510069397e1828e5d9c9a19a2217c6830eed10a6214807f085d396e09284709cb3142c28d4e578d6e1d943524e55824a0622729c5d70ccd394632986638b82198a727c36d00690c0618086f18de21a0c3bb866a9c9b1ddc725c7710de139262ec82130cd2391e2bf87771c8b1dc43a94e438caa0ce433b4e418eea1dca71fc50d0bca078c29d4e3d86aa0e4a2b5c6430cf115a62b480850ad5) (q (ReplayFast.packedGroup 6 0x3d2e0d181c49e93038c1394f478c72154c328847905ea114c1bd85330a7216047498f45833e14727a1c34f07153d066c38d8507fe331a79fc20303c93cf61b18f3b8df201a279cc5bb0cb53cde1d783b10ca136266c48d85089e34a279ac5bd06de3962799c20f0ad908861398275044207a2374c4530e4a1cda345c1f50d190a0e34586e905053c6e3bb8ebf15013b7e26985089d5b135432f44d18636197a146c31b09a10a2e146828b010d19de19b85e70ced394626b8e509d47170426b865a9d33130c72fc3c10949396e26484b29ca70f0c2524295852a0a440434e3d863619726bece450e8d2a061e08eac8f2f2fd43cb4791806e1e4238ac3bf0e291dae0368d7c8ed3015c71e476589c2394a3b1c3291cbd1d863248e5a8eb3012c54047438b723c6a3a0c5cf1d451cfe2e28e98821700e408541b5807606d20dbc03b036d06ce01d81b286cb00f41b24363807a0d8a1b3c03d06cd02a601b80a8814b00dc05240a7806e029a055c0370155046602581188237012c08d41178096045a05ec049017902fe02480be8183012406041d9809a07620ebc04d03ad0da601e8368821b00e40864383809e0e0a1c2c04f07090e060278380870f013c1c3467f8eb219fa381c7590e051b563ac86d48d371d6434d46a78eb21a9a390c7590e411c363ac870c8e031d9438046dd8eca1b7235bc7650d6d1ab63b286ac8e171d9438547318ec63b7a383c7630ec11be637c87068e471be4398470f8df21c8a37fc6f90e1d1ba63a186e88dbf1d0c36f46d78e861b5a33ec76b0cf91b663b5873e8d9b1dac37f467b8ed219ea349c7690e811a463b486d8833b1b340ce40698d2601a2345c69100d11a2634580688d031a2403440178d02005a33fc67f002d19f633e80169e2f195478b478d8caa1e323aac50d0ea915fe329857e8df7015c37d4ecf8caa3b3a774c6531dd13b7632a8edc9d1f07f47474e9380aa3a4a764c50b1d913a460208e909d17015c74544d18ca61342388c5d70e213ac632b8eb09d07195c7414d8383fa360a11ec0e70479399e32a8e6683cb01540f241e780aa079a0f4c05503d107b602a81ec871f015c1c7439380ae0e4a1c6c05707190e2e02b838a8723015c1c846758caa19d2339c6550ce519de32a86768ce3195433846798caa19e22b5c6550ad507ae02a81ea838f010c0e344b78cae12da25ac657096912ee32b84ba8967195c25944b98cae12e232fc6530cbd069e28881a6818f0144063453b8a1a14ea093c053024d02e601f80b882270104089451d8a161472290c50b0a4114e628685388a6f143429b45358a1a14d2299c50d0a65071602181c4839b010c0e641c9808607220e5c04303950dce022837286e301141b84377808a0dda1bac04506e90de602283788a3f142c28f45238a16148a330c6530cc11976329865c8cb7194c32d4f1980863c6228dc5b30a353bb632b8eec9d8f01547634f318456089c64b4f2f86fe38b233dc67b002d027e04f859c9e5b07542a18dcc9e57188408380a0887310dc21c8034814316540504adf826600f456f40a18b26028475b4f2982de05ac04a80b89e4f1844328427180a201541384f258aba1942791c05708dd3c760c185069cb713b472d42e985d23c726e0cdc11c3935f608f848d1e45359e6be85151acd3c8e31d846f08e20eb41ab838c9e4329fc2708af09e3f142430cc48f0c313c7617380869e3301bc01281c898df0bbc6374bf58f120c9c3c1452b8baa14aa3cbc7970f121e0c2ea81d5042e2fd2637cf1918dd14ae0ea852a9e370a5c1254f19808a146c317862b0fb53c4e2868f129e2f18dc3c646e38ec61b8a78ac21705fd3c4e2ab86390ea93c462ab8f0f8bba1812253c4df094d1c5e3b187169e1b137c3334adf888a2b7a6e0cdc10a4e384277dc2a90c413bd610b832705fd31be6378ed985de1fa2637c0450a3618cc45d4bf58a563bec17f4b5f8b22182244cc51518ed1f860f88c068f7731bc034479180d231bc055478d8bbe19ca3aac5dd0a69183e31d84870ca116662f0828f0c09146e285851a8b1b1ddc72582fe8a37157428d457f8c1e00fc02180450fc21eec32a85990b2e163430082450afe0fe425e875516be1e8a3aac65716be1e3476187908aff155c32b86551db216ac315889911c6232c3cf83c1042a17442bf87550ec61ce4426886f09c23ab25afc03f0086307c5fa822916bd3b6631588268b1b183c01f80450fc2155c3dd86570caa165c2c6860907ea18ac44c88e31196209c2e88297051e16ac1e0879f0f8e0854195857f0eaa1d8c3bd866f09c22132350c0490ed21a8405f4c698d92065a629c6cb082d1a363b2868d00d11b2e39181910df21b2a523c4171db201a24d7c069135e06ca479c139010d183e3f08a470c1e163430488f31de9302e22c845f03192eb639486b38ed21aca30cc491010d183e02880570c9e2eb43078c5f18a60ffc5b9460f8c32014c02b860f08e620cc634844f18a52eb60298bac948f1f844798a470c9e18046058e608d1f1a3c0344efd832239ce77e86b6981731a460f86190c1e16642c6805300a2015402b8bad16e6302c1388c5308e6094422787b095bf120c086872b0d571dac3554a4791e61eec3f0864f01ce109c2118ade8d2f130c52342858d2e39cc14248f9861623e2241c3a109052b7e2898c6915be) (ReplayFast.packedGroup 6 0x3132844c05301fa421e0a58eb6a10b03345b6508384923ec4123508196f204cc5ea507f8a862ad283ec3d901ae02aa839c12b20c703bc08b4a538a1a41cc831836114a6294629f8a50a0e715242a08a4f06c22afa620c50b0a1a26d64da89b90a8626da61fcc3f18820e7c62c47e1a0e61f845f8507b855a06ca83cc13502622e226bfc59520ee186c30e850d0a2201546bf81e91d6e0b3c0835077808600fc124507581a602340524fb18a1614447d849c7827e12724e0c9c7138141ce0fc81f517b941c601e803b17c930fe1d383a3187d26be0cd89aea0df034c06d8b528daf1aac36b506d87de0dda543ca87171941ae15e8c4c96cf01340248b66980f024c0634bf797ee306c0f98c0697ef07ec0fa8bf6a0d31ae408c4a878a1a2e3c5c38b7f16fa17b45c283fd0a4e2a1a833c6011e6541960788adea017168480550638a1614345639061957214fc560505f945a28a42a08a26a0bb04645d6847e938f14fc4e3505b81a6023478380a4989b142c2888c4c96132c24583854916212c262a0854316112f3e28a8bcea0b304b408c5057809e012c5cf50558c22186c286850f071a11ca2bec57d0951414e285851104120722828cc43088a319a827cbcf088a2f52826c50b0a1e0dd2825ceb5014941261f283b306e50a4e149820f0c0941060209040a08f142c286807100de15b27edc0e71fb54116073842a8fbb18441dd87dc9e6f184479b4c63875e1942626c20703912e9e6268c63089e2e9a821c2890c09410607b80951d6d40fe285850d010602042b640098096002465f4e8d9d1a11fa139c5810b1209ca81ec1a5055140ee2df8e58a07304ec22f8126a06b04ec22f8b73875e1262298c34f06e903fe381872e8013013466b804f19e62dcc5b880090276117c1d782cf024e00c407f8531071d00260048cc685a70d5c1c5405b88ca11ac3104009809a335c0278cf316e62dc481c846508d6188416981a5206e013c6798b7116e611ac2328621009a335c004805900b640d47fa82ab056632e40cbc1970d8a1aac0855039809a335c0278cf3207214c481a82cf16e22dcc0268cd702723fd409382a30202188281cc04d19ae0b3c09c8127005e40de10081e8a06b14bc29886509d2304dc7485033833e07126dbc2571b6d3cfe29d8f3f0a6540c629182091cb140be2de836d0a4540b62e28248a057039407483f4a0530f1c26484b6a04f050c2555025852e1812811c02f039140862ee85570c0518364d0860b8c1a1604305501f8b6e107c301501d805e07922a2c1f90a89396e205853d0bdd139e2738e828dcf139c72d428181aa0a040528eb50dcd406e2a885dd0c0540662448506a02f3d541b8834f08d9405610481cca0271dec38b8406a0230a7c310500f842a0bfa806c53d04f217c2805c5cb0a92401c3344eaf9d5e1dea804c1c30b7e090a757c7070be1199e75786669ef716fc7bd50079d5e17ba802c56718de021a801c90912361304492500184ae075a7ffc0cd031d3ff609380ff820203fc3104ffb8bca09ba1fdc5810b1e0fd21f9c3fb0b0e0fca365c0db0d96104a7e9c397069a04347e983629ff3149c0ec4ff781b631127fac13904020b3c17c4ff38d66045a7f8c0d3006e012c077868e9fdf16242cd83f69fdb3bfc23f4feb857a044a7f4c64f077a15bc291864f1f9a3f9e2d9856e9fcb13fc304454b8dfe1aea2a2c04d0076066c2a281d90d221b3c340854b03693f8e1b18fe18df21a7a7efcdd9080a33827eec0e908653f6e1f584329fb3039c2184fd7822e004c0eb4f5f899a3d7a7eac3b107213f4e37c86b0987b17b471d45458076151429f8c3c9fa3021403e84309f9f14fc1b24fcd8c9e15c27e5c39d0d193a9632481251d4a11d27e4c6470bca078c29a4fc787c60fb42ce4859905a138442c4fad81be3eb27e2c51906e9040e08186209f8703bc0864fc1834607227dfc4ff09291b5e085800d01490b4622f8f4285930b4416486208d3b1b5c34e4fbd81e204327ddc6b50d5604327dcc00d014d3ede077810d0d521acc3ac4fb58d221b3a7d9c08b1f651a8e75a86a29f6702fc7d986a28d7f03cc0a381190d6e1afa7d9ceb5014d1a5604680a5028e1af434a4e419c8219a22c6c58d0cd13ec610281c89dcf01147734a47874a036c5234faf8a320de27d6c09301713eae31886330c4a26627d4c0f3022d3e9e06780cd1ad53e9604780be9f47036c0688cc29a1b00e401e803b1a193e861d28c589f3f3124600852718c93e76221810c84b7085c12d41b3833606ca7cdc237038d3e6608586ab0d693e5e0fc87529f2b078c16c4f938b860c6432e4f918c6a265c31889b69f1f15f4182466d8bb219b27c6c3150cb93e2e10d82469f13034c0554f8783860afa7c2c5bd1cb13e0e29e852a9f0318dc33a4f7f812600d27b3c5e71ecd3df631689969ef7070c28e4f799d7214aa7bbc53d0a693dd605b85c51ee7086c14382469ee3188c3168ac69edf1dc40c74f6d810a020424e4f6b8b36091a7b4c20103d53d9e19b86789ecb070c7b1c5bf0a453d8603d849c9ebf0f1c7a84f5d8b860c8c3304f5b878e133425c4e5b878e396a764c6391d913d662a986509eaf18847aac35306e13d4e31f85e30ce13d462e280b707ed3d3e385871e9e8b390425285790ccd3b262a985330a7216042f28ec91e8a07927a6c5e50a65))) (q (q (ReplayFast.packedGroup 6 0x1504596519f8a922cc2254c3c1095146762c0919b8b1e0fc28ccc3b506e9465e2e785f0a32b154c31c8534a32705bc0728f28837b16f472c81bd0a39462e818918b06e10d461a88370a323154c764851d0a420eac1a785bd06e1463e09f8112a31b015c1c480349ff708040f34f958a7e2cd2590c1e31ff52bf63238f9495d3150c590443f80a601440c6435986b210fa571cb03151e13745744a8995fa2b8c26e8a88a31740c404283b7038a1472727c3f307ee011475e41bd837a393a818c52320620712760cf0d09be3b028c4c2970b7218228c3c21703aa1bb616282590dca1bb28c2cda9045a328a8c1c53d0be1460605b816ca2ff132c25bc43b029e12d425b843d079a00d221dc43b079612ca8bec3c7016e17141fc41a78372069a210c50d10ce3ada20dc421083545ee312862b159945e610785729d5f172c2d08ea90a923aba8bbc21b0b721672874ce3f21d23f22373c4350dcd3c162128f04a2eb0cd41a4500f8612403a83fc54920fd40162b29004a27f04c489f40ff874203fa85bc0d7216d3cf61cb8f3c815307c40544fbd827a3ef2002c04f000935fe2c18d7e9d0f04c47434a47826a291a38ac5a50e291cfe18e873ea1b703cc86d50c381a6430a8b9c12d03213fc60968ff09fd3083c7f44e8980723a22897c5e3225d454e09d9152a29b0e6c8a64d838086360a89cc3b322713c2e0688f0aa15303448544ad387462b4a852c12f214941ee0f8907aa2e304b482d509781c2425a149c5b9052545be098810c9f67032c7d94ff983ea3fe27e6c20f1f9940662769018a2db0ed424c51558276455287bc20921ed42be10390aea15b13f485650f5841e43d2855c3b7215506ce0f881b2a107160c8414feb827a3faa775c5d31dd5406e2d9901a9f3708147cd4fa781a23e9a7d1c0dd1f453dd618b8f748eb304ac3ac400980920022298c3ab0a61301e06f8c06a2d70ed4826457f8b0a15fa747c19f1d1d3a2e1d58e8a9cbb0ca472e8ef6a2d3085477b512f8c7e3cfa817c2a3225d3e2e1448f8a9e6b18dc76e455f8abe3cd239fc1c30e7e40bc10f821d006a0a8c08782bea2cf0f1c26684b6863f0c7c32e46f78dee0c0a8b2c31b1dd1458e3bc86eb05894586323853aa2bf0ef424e515d8a562aaa721c20b1c85456e2f28536a2b308140e25157877618041068572a2ab11840935153859e115c093511586e244541ba5151877212623a7c6cd0e9d453e1d68390a1ef0edc87b514d88960ff41c0514b8c8a14e28a4c085010607940178126836b39640e3409f83ea14540cd81b4813b0384063809d013d3f86033805f01563f841b24faf890e11ba7cec3b71f5d04ce07881331f39360e79a8d82800300040018146a28f3a1474046a18d86003435051459d6a445a8a1c33504d945061289090a27f111c743513d804e0dd289dc5810b22090a89cc04501ce0f9c043802706e544de31d8476a26b038c063410581ce04123abc20d0ead44ce1e790e6a2630f9c873512f854200d2896c0e3085503fe07f8362a2570efc1ef51298a1e143430d861108da449e1d6838ca24b3c0435980bf04eb003408b426d84ea164413651238aa63f22890c5bb0cc1447e2db820d0c023b9c1f8511d842e1d8a863c4f30ce9418e0779062a17b0e7c1a683fd218d3f0e0958fc2a16f42dc1fe90bca2373ad486f410587ce02e2081c105020544661ed91178116032c05351158b7a1472889c34d21b944461fe90dca21f066c0eb510d807a0e7c3a9401b8046006c09f83b9010d3c1e78380a6a2170ebc0434f0b811e3c2a884c03701b642ce09690b2a20f193473f5105879e437a881c04f1edd44063848386a1f700c487d50ff811a438287ec3cf06e1092e04680d70f764382120c2410b12092a87dc45f071543e62a58384a1ef14642b740ff81fe11fa87ac1410c9e0be2879c3b1071943c61db8374a1df0eb41c550ed838a40ec0e450eb8282193c1de8498a1d30ec41c550e7869e0eac1b850e587ce10aa871c3b50929438606b83d9014d437e04680a6a19304c486450bd8e3e1c743858eb5217a43761cc8380a1b704b486ccefd0231435e1078086a0c704ac7dd9062a1ab032c1ec84011f65434e04580cb017d43462ae85b30c09433e35590caa19b0ebc1c550cb8d8a0662864c0ef1d0d431e2288380a18b082473850c39d6a1b3485f50c18c8619d285fc3dd06c642f600880a69f97013c7e550bb83460aa285cc0190042021a85bc39907fa104a36bceb50dad42d61ee80a6a167012c7b750b186a20dca79ec04f069a3cf2857c2b103913ef608982b30c4102660988fbc812f025c04c859ca15b0ee409d845b092942ae28c8372a153100405f4fc5876e3f12853c257017940ce0fe90329e170ffc05f468f80721a3a569c34d0a4e0e0a51bc35306ed098e1318a371e15098e5698f0a84bb0974131859ca14b113c08c469d81ce0f8c04c80b8815302a434e81b2a14700ec097804b07523e5a850c12d01e63bf408b509f87220e4c03f802d018d1c4e03f8712a13b07c40cd81b69f6f04ac7db40058e1a1d4c0028380a13703647b75099886210ac2db83f8813b027412e80c69d0f0644743810c9e870eac7a1475781d21d5a84bc25f03ce00ac0635095807a0e843a9509387660f941b85091811e02f2847c44f1751423604d8eb6a1071654841508b85be) (ReplayFast.packedGroup 6 0x14d615e816683b7076c29a511f8b6e180c88f8608a4d7050c0b34293852e0a4a92ec3091269410e0419042a4a7177c3b952458a8615044db51d9867219ca756c3211d59475619c8744a31b13540ca4f5b829a3d6a76fc41f1dbd417618a865e8b7716ec8f54f6180fe3d820a8c3bf02a1410e03d842c89530854254500d8c820ce48c6500b8c8213ac19c8674a013135432d4f8f89da140a786c14d030d2cb62d28b2c86e70d3c1b946699c963afc3344e5b8b7217848214e4989ee061a1f0c3b306e10b160698f6e854318bc55841bda4d606f43139272837b0a840de862706520b14754877b0b9649ac311891324ce0f0c53342a1837a189c19482c51d521dec38385cb24d64974311862907c216941e082a08dd704bc82e43e18c46189c935927110e221bc4cd873f145d0a86398821124e20a844cd436f8bde47641f041bd8c4606f2150cf7b201a40220ded26b24ba189c19482c51d521dec38385cb154a06f4489862913360dbc0a19181145e299c2d2840d201617bc1508aba86df49ac4cd891324ba44744ac922124dd06f6935925d0c4e2a94265886f10e20ca41628ea90ef61c1c2e58215242a169c312876313362aec0a1816d02d6299c0878f0d145e0dbc0588e5b037919a67c784aa8abf16b48ea42c5a4d6192c31392750c4e49c42af926b24ba188c19489130cd20a5c3bc85510dd62b0c16281d524d9157e313927124d64974194864b042a188c55886690eee392c80783051336050c92189591c9228bc269841f248a157c0b5850909da044424c4e49a4a60ca41e085b11c9119a619486692486253a93acf71159149ce3118ab0a4e349ac311862724df189455d501f883e134c282850909da407c0a08498a4db490c4ac52538c4649ac3138ab1154a4974929526ba4ba399492e8ead233549a62c783f8a4cf08542d38730a337189c3128aa8a03f16dc20f83bd076a466c80f4f1b9e3619ba545ca8b23f3496427091f8a4cb49642708f1aa4c7014c92fc051030d0c7e2e1831ea4bb4974311831b0c52497a92ec3070c460c6c313925ca4c30ea4346525f86260c5c47b457991ea1dfc37a868509be19bc2bc84aaa4bb085472e85d714cd496e2da8598a4b3175c270866ea4af175c271866e929f17644a75255866a0622929d23b0c96132c274814d249a140c09f816aa4a349340a08502a49f161c2c786048a6b19142f28534a49b140c8a88504929f175c4a7524b81ee463a924c41f0c15491e1439174a03313b480c8507090a2682922c4d3083e1412921c28f22e949060c38189066a301a1b7c3c70b7a02d41f882eb06de39ea88ec5d9223948e60a580c503150f2605883c907ed3af62de8ebd247200d291fc14d02d548f609b8126a477132c4d6520b89960534274920aa4730db41f85233804648ca91bc6c3032548d62dc86048aa317742a85181899a4602919c06d022548c61058e7aa45f014c0288184a4570c6c9155221850e4882916c633136548ae267865ea42b48547545229842a3972149c20722760a4a913c215061239720cac31b242d064e0c9805d0329489609c81268aa316cc2a85223899a26b2910c21b2011487e320918c8afb15f418251a3842a3c361df91a2894f080c0f5442f894e10bc786521d8b963c3290dc50d0ad231da770c28f1dc1486619585d9042e163290bc5b50cc1088e1118276a42b1ddc725900e8aa3154430246878bb60efc3435213862e0a5c1a45211851e09b2907ce73023548362c88246a41705b4603818a9c0b11f470252098b72091a903c62f136548167488166a2fb13348be520384360a1c59052018b421cc284bc1ff212d47fe32183330f19262e5228a7f081a2c5a153c98b13050a9615282a6935b0534741498b935a10344c54e8389e23a0a259c4b302ba12ea8fec04300820afa75dcebb150147ee2708e528eab191c3aa51f9885e394a8fbc18d031247d604d80c6a3e737d46f684451a2945de2f09176a3e30ec423751ef88e211bc21b838ca31b13d433a5167829a459a1bcc3b306f13e66077812b1f313cfe8c68f3ea3db46a41fc512b876a0de20a8c151225547ae02280430a4547a60358034a3cf04f408951e58ba60f0c3984771832201343b851e381b207ec7b751e18b2618828efc4d3063a46028eed02f0c41416e09a905aa3b714541b251d98a7a0d6c72c51d78c7214ca8eac3bf0e6114ee02a80570a751d060ea8740a3a7067c0f351d18b7e147a8e7c0bf239b3c0c0c84f07811a034c7834f999f32045a8e5c0f10215472607891c78262065a8e2c71f0e020d9277dc03100663bea8e1c33b15f9470606180ea9fdf02dc7f78ed29dc7062c0c480c31dc546fe0a684e9096946f62e987309cab13b472a42a7854e00d28ddc6470a7140a62e69028a3730dd41f951b781b6436a814c40d0bdd1bde274814d205112a637b84a89eef3eb40b442598dca1c1c12c85f1039e3dda8dac4d323010a8629e8f7a834f0a840d351b38bc618fc29a51b181ee044a8d7c3b506e112a625f84a89fef1a347fb51ad815e05b28d5c31d02223b5a74fc4bf07823a7a0d3c21d034d46a62c3859b049115ae021803f04810cf62f3833d0ad50f4e1e985f2a34f0edc1b851a581ca02e274fce9f0951468e2d88730837306e412451a182a60af41204ed789a602dc0b74b2d8b9a3b5a591cb371646)) (q (ReplayFast.packedGroup 6 0x24ae4de83b705de414c2ca85830cba090c4958c2e925f2c9449789ca9257142c49549bd876e0bbc1a385830cba142c50b8b2b0c5e26f250bc5830cba18cc31589d091172c9431989ca84e30edc327858304e22c5444582f705364c7450b488b8c22186c286805300ae234423988531de2222a138c3b70aca193c286830f0a22083c0f490f304e24014187850d00a6203446887cd20aa07544458c011736113c5fe5005876e0bdc49a858b0b0618242138e3d200909c649a858b0b060edc30484270a1a0c3c288820f03d21654138826f05ee0d0450b4b158a1614341dd906694b3093c60e4a178cba401249ac3b70a160bbc499d22d161d24ae9808bf28ddb24cc3138914876f14342858569041e4bcc187856f01064c7417c927d077a0edc28881e90b1618742c191890c123b842e98279057e1bb428484d302c224ac52c8c2116d224d41168b35142e25dc0ea8b4894b328c43138a58926b0c34610492b8a1624d4315892a8ddb249c58a8967140608542ea81d5064e1bb2187d2f922ca0c3a3f6c6330fd941c61de8be49d37083c9794be5841a4b12496c50b0a1a24b449542058a1614441024b6997d22d1c1ec8be4948f2f2c1138bcc861f0c3c10792f90bd618442c5861d0a16160c28682e505b615bc97983b7189a0ec41de9071263a3a6c98688f917c230946138c23009e3b843049305068a2fe416c8bcd03e2291c1ff83fd16d205fc615531d8b16160c1a38608a61b0b6c4e88c4d25f2142c74d930c861f4be41878ea78b16160c753430f861e4be42858c2d05b631345f88e9b260323e498089d091f30c3447c4e9b8b2a160c74d43b78a16143410783b6a637162c2c1860898432d3461083d918490ede1db856ea5f7142c287904d06ee134c97d53198b26160c1fa8c5d16ba310c98c9051a0a22e4234bc69716354c661ec8a30a3d31444287807323d14c5e0e382b9048d4c561288bc8a627080c0f34c17982e2fb41148b56a61f14342888299051e079a5fdc50d0a1e117c1c749cf97ba14545fd492d92661504496430f861e14f42c192f90b161812187d30f25f2142c28682e505b60d1c14b89cf0c6624ac1878c2ea62323442a088e0958b2b142a08acea61f142c595850d166a15041728b3a979f2f3c5e34f959f2a2caa986d301126a0c245f0530b8b061972980cb2b036224d24e2c50b0a1a271297cd2f905ca4c0234bc69715e54b1e2c98583258d2cce288850f166527164de853f13894c2618881c6981f2dfc2228c0ea60f2fcc60e822916b94c161018ec6a607142c286807f00fa15b2879c50d0a1e43ca980d21b15d314345744b33829e3bb2574cae90a9214fc5994ae98a1614345748b28a5ff17b460e4a99953229a426e8aa6a5fb142c2888235040b08140e3492f836224ba97dc5930a16160c28783b307ee0dda97cc50b164a0b94312857aa11b03f484652f7877a15b27b0cf6125eb0ee421852bba5762aba979c3bb2589273e4e789bd0a822712978c5890b221812977c4eb0ce94bb606992eb8262063a74ec3b91d394ba63138aae83c300cc0f0838ca5cf16fc2a9851ca5cb15942b38086a5c710b427f8194a5c301440298f0ca5bf33d42028e2299f738cc71583ff19f54b7631d849ca5b701b40388494a5b301b40388498a5af178c31f853aa54b155c8eb50fb8b5e4a92862c04321892bbe1d790fb20712b6e56d84df15dd4b56029805708ed4b4e423884500694b460a68eb0a59f0f6c885c4011f652cde02b910a8af72abc731857a8cd3082c14e457b9ee22cda2bcc4df0af219a418287770af619ba8eec3ad071d0f3632b8593079a47728f0c65723c212ea966d00f2597393492b52c9866a1dd2963c0b107f14b16286850b0add2c66186916896170ca47544aaf96320c6c7328aaf0c622c2a58ccaaf0c5a2c622e9c209038d0db61b683f88a5b174c29652c3812a00d24d7c04d135d47b62e291ec9f1716e47c552bfa57e0fc2960c5b7083e0f1c26483f0a57f05941fa50258b72409295ec6030c0a03a421552bb8c4e2aca95ccdd50a2a367a95bc3330e89276e0de89daa56b06f44f34eaf86563aba959c1bd13c128360de8a0c9e8b06f44fe47338e663d12958c1bd141d4abe0de89ee98a704d406d8c52a55b0d1430552ab8b9617644aa52a982b60fc2953c32912814a961098e44a54713042618a2c9dbb13bc76e52a182ea059a94fc56f0c150bfe2eb83bf0e621bcc17f529d8996141294bc339252d17f62fe859ca537179c339529988b6124a946c3c325194a5e2778674a0ff13bc19f49518b9a173c4a84ac7956e2b1c2a08abea0c341fc83052958a8614fc59352938aba182a948c3af071d3b4e18b82971da5482614b9208a51f0ffc6a350d78776435a946c5d71d814a2e2e58ec0a1830ce478b4fd786723e0219fc33f218126be0f889ae8d6f1adc36e8fd6a513022c05e5287a20e044a942c1911ce641ca941c4570c414a066ee8d13088a37526becd7d0a5549fe26e8e52a4430f04398521b8a16486a8edc3a323b545060679140a4070c4491051bf899646fa8bdc32f2405454e318917a820304048a94fcd877a3f3293ec5b51f1942be0d190aea4f716dc30252798a822c9293bd1f701c2063293ac2170ea23bd2938c4ef0ced1dd618b8774947713042628a3aa4df049c01480fd018e062a936c3b90855) (ReplayFast.packedGroup 6 0x19f40a28af48037024c064801b018d09861a683808037310c0498051007e3adc30d861d022a041c130923701da310c916805100ba032482c81170892477400d82c318664294105813d1d3a30da00dc0ed17fa4294600820b0035310e06c8c1c981f2c2404c4b6583de07ec0fc8b6497cf0e647fb4bc381e23a1a5d8c3990ea52e3e1ce875296f730d41308c0696131aac36bc6c50325001e621916b18864c946218b090a16143c836800680c7142c2888bf71f361f82003c007171e07d45d88bdb00c62ec40038b8f03f207bc0fd8b6500be4c9c36b4b658b2a142c2c1851117be4c5c62646d78a1a14440f3824d181e0b04621922d0dae2dec5a38b9916ca4a245ddce5720e51b5e2858511038e4bf48458f8b25f64c02031c06300be07bc285851116fa2d243f08c4d038e0aac11286d6971f2ec4003806300be07bc5ed850b0a222e3c5dd8c4d038e0aac112933d16b61b5e36b90ca9777018c02f8bdb0fc2303c16082cf250a2ea25d8c00718862c247788bdb0a1641ac29887e102ae303c1678bbb178641ac3f08c0f059e017c0f781f917ce2e6486d8bb0977731940fc8bea800f001c6334b6da2361a22003cc43000e0f3c9904377980e0a1c7d6400798862c247788bdb0a16143c99f8b0918863bc47ca931d000e415c5ed813506ee2db49948b5d0d123ad486f9335170a055c5dd53359de24cd40ab8bc4a66b2e1c5bb83ff07fa2d840bc8b8c96db4cec62143779612310c7788f95263a415c5ed813500724cd2003d05717b604d46218ef1008a142c287904d06ee01c41f7906f26521a240348eb50e1e104c6238b5321be2ef40539117000e2db4227908d17414ca601c803b006e4ca459f5057a6464c9c82b533fa0da41ba99ecc4316124cee285850f20d94c7698e8c42a67307ec0fb906b17e1075e00781d69e93162c2ca850d0a2208040f381e91cea0b2c0748f4897cf1434288906b0fc22f9c0f4844f059e2e62994d06b168d4bce285850d0a92150c45750f180a64bca23fc3a508263bcc23f4b099886142c28790f118864ca45844ba3826a04b45d15337889e3a3299acf6f17b54c8e027804d17f93c9e9918c4a9613162c2c185091e4e2abc3018b0918ed3b1e0f78ec70fc1421606d9084a36f2aac2a08aa8a11f2abc313899297872f0c62c8ba9236e3106632908f189d27062868c4113822ba42a489be8dd703cc375533385563a42998c20f1cf5270628689c118814cbe2c5850b0b0614342b48be50c114cb662c83ff189d4cae1948270a10f052484353298766413235fc4a108a21afa993c2cf181d4c96285850f21e14c8e630844f17494c86285850f06ed4c7e7808f0aa63b143474552ff98ee4bfc62e5319865609c25d3cba72632112c2268b9ea63331242288ba2a623014c07e925c8d471a8c0524bfb875e2fea91bc6b3246d4c3e06990daa61b184430d805300ae11ca982c5830cb54c065848aae9eff01447bf52f98772271a584c50b0a1a2c22979c0f51d6d4b0e0bf847292e301444b851dd8a1a143c8ee527988fe189c240525d8a22143c01f92c2a45b07fc12f8ec6a1e7023406a80a4a0cf142c28885d30622414a827c08b014941260f88f6ea08f0ab408550058b26160c11c816507e23eb27d0c20f0c9e4bca773c0cb25113a9e06d819098770e545f28c3e96f308b40d94b2f8b16160c9878b2f260a1812597cb290b061664770820384064bca594c2e5181d2ba62a0853f0af5296606c80391edd28462c58595139f014402a8276938b160c71e497180821444287809b01ee00d24b5c50d0a22080c0f4492f819a24b68e680bc91f303348e69090911723e492e89d08fdb2e6c5d48527173d0c3e3138ad084e309c463b896b061e303c138858b0b2a142c2c1850d138a222c3f686051f422cbc50882ef03aa31345ee8243125d1fb644589c5061e143413c89710fda2cbc50885d5064e461a3f6c20b125a050418782f912d6160c32e82710b16142c301829b18de0ee44d087ed118125c6105896b125a0504138858b0c3a142c2c1850d05de47f47d0860305360ee44d093111181222e4e2896b125a0504138858b0c3a160c4b8820b11160bbc8fe8fa10c06166414d83b90f9a021a445c20b125a0504187850b05f2222c2c1896b0cba24b4138858b0c06166414d8c6f07721f347304971938a160c4b5865d04e2162c2ca850b0a2218147d0897105ea0bbc0e489cb04860c2c4978be0938b2ba417789c50b0625ac32e8b79061630bc4b5c27118ee0c3c6078ac506820d1c1388ea712d6302452c8c3a92e32de459c496d83aa273a4b5c50b0a1a25b44b8853f12d524b613886110ca224b47734ac58b1616541a3834104dd24b6288850b04e2160c2c5860505320a5c0e38ea71dd2180c308865117e631dc4968ac5185e08b45ae8b2926020bb489c8a169dcf3e8463b4bd19dce2f427d0cae90a1614342bd9279165d3e567ca83a9074e31527cacfa118c93bc6285850f20913b9e5e4852717b12f3e5e78c76981f143428890369653189c5944ac58a1614345628abc979f30242938c5091a3203446881d50f992de6285850d1f292c968278b78942f31dc621851517e524d65e78bd89257303c60a43b7972241945e24271876e193c285850d04e23ccc1dd89351256411c981820f207e3b9c284816302ca4c624ded0651769)))) (q (q (q (ReplayFast.packedGroup 6 0x1d40398079053e0b04020803f00860c6c6d18d0b20c64a84695482b8c4e16ec31888b6902b010401f831b02dd203e2eb8eba8fdb236c313886e8faf0f042618ec08fa300fc02287a3996638741ec8e348dcf150c45646db8b461962367c4f90ce111c62388e690d9d134626884d511511b3e43986db0d9d1b0618b86c08db70bbc23845a99ace3632238c5a908e11b3e33c85bb0fad19e63f585bd8c5e238a2d4c5a924e221722d4c62724e22aba264c37f08a512a63ff85bb101111d62d485af0f2911c6439862711bd0cf604580cb0d464a2214fc29f0cf2021c19e885909b619e4043801f067611d42388043008a3a541c686cf0dce4b4223ac33d053e19e4043882d09c6215219ec29f0cf2021c26d833d10e50a7e33c8087003e136c19e84c90db611c414f849d0d9e0e3474a88a90b7a223214fc4db003e0cec092833d0fda3a9423a838d053e45ec0c4814d0286398c25486350fa112a6415889d0f46222c25447ed89b611c4243801f0086011419e81e3071a3a547f48043008a14843f647d78c6222fa3e8c7d109c21f5a373cfc90b0e166c2918b21051e15ca36dc679010e1be426d8679010e1324238833d0db61b9c24387ed8fda203c45f862511bd203e270883d0c4a21223f6c63111211b6e26d847105ca1272367c64f1f9116f6270883888e31924092847123de187c8e144c98cf2021c02284db067a1b6c3f684c90b7a1b3c407889d258222a2407c04509c620d49608838899319e404386db0fda136c19e84c90b7b20ac271880e899319e404386db0b7a1fb400f84db067a43a41c586cf0ada2054264883109c6210429f88449063235c29f88ce89930104022883110a2233c44e837f1152346c70784c9088e389a418c4db09c6459c41a48159182138c41e47ed89b60cf440a84db0d9e459c43b45bd8db619e404385bd0df220522dec679010e1b6c3f684e30086011429185bd101d1fb626d833d10561be62de91ea8db719e404386db0df21fb42dd862d11091fb600f838b21d216ec1e784db067a1fb44718851119e13141bf88a9106210b446b840d0996387a418c5b323d51fb62dd84e30c5a213237cc4db067a1b3c44e887709c620d2367c6f909be1b3a37cc88909c220c236dc679010e1b6c31382e511051b6e26d833d0cf2021c36d84e30c6220f236dc041007e2224367889d1152132c0a681688d9f137442846c1850e15aa358c3210cfd19f6191867c8cff0a7c8fe467d8436170c83b467980a2014c26d833b031911ce042808306ca144c81181128757038c73e437381c610b21b4c3ab06e5076e74581db1e850516068910c82472664311899a80bb001c1ad905080b300fc288850f1efd005e308861b002e11ca00dc00f17b5005e1d69054801f018400380d3019a310c007906f167a2c549168b5b1692017c5a8834d0a4e005c5a0805d168603cc00d8059070a152c82c405980be2d442248451089e2d645aa84fd077204fc24a401b801e034c00b8b4100c241bc0668b3d188648b45a48b1516b6017c5a885270036001c1a6805101922cfc02c844f16aa0ee4721405d800e017c5a8834d12e205e459f8b5908a2016687c8758802f034c0078c4320de2c545ad80cd167a48b45a4805f16a2149c00d8051211a005a00dc0070a161434021801b1159005e00780d3019a2cf45a18017169a0bec0be8b4e803714545a34017802e0104878800f01a6310c0668b3d245a2d248378b1516b6017c5a88527000e4bf45a38515068618442c5850b0a1a2d3c0bf80c50cf24c644b4401781a6003c5a18c43019a2cf49168b4920de2c545ad805f16a2149c02880070c22162c285850d02ce4bf45a38515002e22b40be8eb7169e05fc09086792656281200bc00f01a6310c0668b3d245a2d245a3819b000e41bc58a8b5b167e03c402f8b510a4e0d3402c8061007a022400b867f0dfe1b040bf8ad3070a051c26e8b58801f310c06d80c9000e0d6c2858511007e3e6c0079085200a2fa40288093245a30945ff801b02462ef402e90f1170e0ab474441238a22142c7cd8be9000e0d6c2c9858320822e1c83d8225255202e202ec0db001e2e8491b80db001e310c8428051007e024c75b80ed245a2ffc02e811705862dea00dc0db001e001c2888c430a163e6c5f49085245a2ffc028803f01263adc076835b200a017436786d50d5e048c5d0801b068a30d2091cc25007e43c48238b86803701741618ff2801f03345b8800f00a200fc04981491d6d003e028803f01263adc621922d162a14442858f9b00b2032400d80c7049a19f402f8123001e2fca091c0ed000e164c30d861d172a041c5cc8b9b173e1fb40b0819b069a3fe425c81450db5017e286850f224d003e003867d0a2a024c06480c71886014401f8eb7245a184430d861d0a161434878817f024647847b391dd04e2003c5c68b7d06d22e12007c0930c2203240638f6704e2187430d91e1000e14541268051007e3adc076922d0a16143400782ad00be30ac5fc8c2306d329b42938af480bf001c28a8051007e024c75b80ed245a017403080c902ca08e405c83cf00be1c1437c86df0d6204342238c031896066c7fc405f800e0da41b28447069a312a007c05d00be142c08586a90d5e1af436a909d036e2ecc602800f14da051a33ecc43162a31da0a2c007007a142c286819b0a2a) (ReplayFast.packedGroup 6 0x337c1a38ce68b770ce428f42af80e600fc02280791f0213442c0858f07f60fe427d8430803f0abc1998845107201cc03c83cf085a147c03b801f108216ec42485710a861f422ddc51f0ae718dc94b42af853e0abc14087930f8d0abe2de831906660a042dd82af04f6166a157c07306660a7c03b8573053a01e41e7842d063201040218d11055e36722dec57305021e4c3cf45bb881a16ea2b9c31906660a042b985bb8c5e234a2cdc33305021e4c469457380e601e419983cf085a147c00c829f018e010c20685731992095419c8da684ab16941298255165a1a1c3ad45738082347c18c82ad062e37c22b5c59b07e9147e18a82810cf1134631b867286331f6418c83330fc60a7c3d283150fd6007403b80790c7e18dc32181e70fbe1f9c2b88f2d0f9d0c6618a92970fd5007e14f801d003e01e495b8319225d0cce14083150a3e1344199828118de16e428f856b0f3e18b43c7456b808a146c41a8077053e00740f28f13050231bc2db80450a36010c31787c7101222ec4658827036207541b08d948a3f147c3f386270fa9147e18a90c10fd513468ff85bc86670ccc8ff807700ea0be2199c3150502238c316887285030c6c268828123fa3e3430a851e85030a0435887d885030c6c26885bb053e01d40398019003a010c022807700f20aac2b582811b4a37b417c91ff066615cc3a28deb1bfa079c28a8dbd018e1ee412b8ce8850317042b582ab063613442dd829f00ea01cc01f8019003a010c03b8079055a0be464b864323fe0ccc2b987450ce636a46da81e70b0216446cd9077018e07d414e8ccd1b3e094c04587a7050117062b582ab063613442dd8075008200fc021804500ee01e468c8d0f190e345411682f90c8647fc19985730ce6348c2c085910a2a41dc3ca456b89a218dc18d865d0a3f16048ec44eb9b9e326c1168d9e895312a437344d1862a1342254c5490a82230a18ccf5309d60e2a18ac51f1f261e0c90c877f0a3e0c6437c879d0f0619fc18a84a90f3616842b585c30bb2010401f8045060e0ab432e8c871a32170417285150f161e241ec90068eff147c37c87830cfe0c542548043008a36ac3df865d0b821e2c1b0878e8df31e0c33f83150ad6170c28f84a903621fa22e1c7e304f61e1a2b5c67f0a3e0c54039829f00ee0a7401f80430b861e1c6cf8c9b045a15aa2e1c0730cfe0a7c03b829d0632010402185c30f3a367c68982ad1b9e0d041728bf51ba5170e3c1867f0a3e0c542548073053e01dc14e80430362367a254c073053e01dc14e85bb008622c43ca87db04f6367c254856b8636373a254c041007e08b41568c828633147c3c1877f0b8612a413c827b0632189442a4319863215aa2e1c51f0b7619fc31288b08953147c2dd83150952170c37c900911411be6757878289531e0c3bf84a91d5e2152254c51f0b761e0c75787db0656485218ac77f05b60c540de862509510c56020851f062a0b6c18f82ef0f06176401f879d100a084c93587628a3f20b437c867f053e01cc02180770a3e0a746cf451f8efe20c446d882d0cfe234c3c185d9007e010c022832b1d5e3aa445d877b0b7e1c1c28f853d0be217d42d2840b104e0fd43df91a8906320c437c87830efe010c172834510120cb46d44831905a1be40218d9e905b1dfc33f88d3105a1e0a37cc77f0cfe234c3c186f9105b09e441646f990621dfc76c877f0cfe234c37c879f107a22ec2d08041008a216442e875b109a145468c82ad068e37b242ec78310a3176442848598efe19fc46986f90f3e20f445d85a10f0617640218045257217c43ad88518656390237cc77f0cfe234c3c185d9053e01cc01f804500ee089410985a703620a7445d8dd51936205437c875d104e0f5472248318efe1e0c01f88db1062326c428879f045a4862428c7bf0ad520c63bf867f11a61e0c4188eaf117520c6039867f053e01dc41e829c905b09ec3fd879e902b010c02291eb0a42167c8c147e98f4e010c18d8da48f4f00fc0218f308cff1e9c1838ee90f4e0c1c3bf88150fd219fc40482ef037a236a40ac7a706122052415c79d0c4e1e3a40ac7bf0efe00fc0218ee90e861e7a3dfc3070f4f48643c1c77f053e1f1c40a927d102a0a7c3bf87c7062a0a7c3bf87c7102a0c7c3c187bf0b9620ac33f92290f4d20ae14f83070cfe1e9c0de82ef0f85205614f87a5053e1dfc3e385bb0c661ee23fdc3170ad51e2614f87831d9a1e223f9c31705391dfe3fd862f0efe18b43f982ef037a21aa3fdc2db0f2718bc3bfc62d0fa91b062ee92a48b1b0c342c6447185de368214fc82b0c5a11c4360880905ca0a7a360c471053e398c17287fa88e31e4c238882b0c620a7c41885bb1dd222c2238c79308e20ca414f83070d8245a447a877f10a220c42dd88b1102a3b2c45646c18d8220ac31888548f271b04416879f1cc61e4a416c82d08e2172c42c882d08e22c2c2dd8471065220ac3bb8e4b201e18c43ed4859a44e1fa242ac79f0b761e52428c631105521362e585f0907b010c0228f62906b18cc4314831808a22ec28d88d2905720ac43185bb10de20b431787d4905b0bbc14f482b90ba398c315886e902b155c92d429f853e188c14f862d10d51ac626a88148cfb135424e429f8fda0a7c73192e8853f0a7c238886b037a1fca14fc82b0d621f5433e878f061216ec43181b100ee)) (q (ReplayFast.packedGroup 6 0xbbc732865d0b02134426a832912650a7e3518329053e2672351c9e90c6625e2145c65f09aa39448b284291f26197c7288e650cba16042c484d52456230c19288c71196136c17b824d09a248e41a491a5117e0a2c12f863b0d46122c32883b11092233c6628d711aca3244116833c919f360464990d5198d21260c986c30e123c0423888cf109233cc67b8cf1069a4532467ccf51dce32a2465c2f7064a0bbc268827704de3eb414588cb1d2205c40b348cb89b622fc31d848b23e21942463c5890b02273a461c2e50cba160419284d10cbe13542ad48c1807a00ec01b8c948ab7156c501832712cd156e1958329127914ce0f587ab0c72156c6318532839b0bd40e648bf94d629d245dc397216522de0c39255018d22c60428081092922b648588ad0c5a24a2456ce6312410f3621384250b3d0f2e1e583cc915308040f248a1862e059a44ecd4707b23222448cc8707b2347a446cc931b020f646c34889861a23ba29dc53b1191221626f8af091073eac4dc8635157121de15c81c486a70d4c1ba40fb897203ec08946158c2a3112439c3e706e121be097839b089e49e207fc13501fd0f4e2d2870707a61cc2435c12f09022eb403c471586fe1c52431d0e107b23f8a42ec0f3028d2166285862090ab04fc871484d81e6113408c484988020302422c0cb239a3b9a336c32b0cd921061d6912c8eab155c78890210a761944039c3b900e51a8e1b48a37225611b22acc1fd23a50e26869808b0d45025e04b80b8854b07742ac875484470eec21940c58676049471f81e30bca2bf41c482a5018a088a41ec27b232d20e605b91a91ea120d62ae860290630f04760482d81ce10b2415cc891956113c6534827876610b240fc4270a1120767758eb90e2114a62e8837f09c614a240ace7f231d178e2698504865b0cb42f1480984a61e1a3ddc0d503e61eec8794805a0f60ab436a86af0215006600c8f489007006484347ff803243c23fdc0191d391fb600c8b328fd7006497243cd80320f323f4c019166d183600c860c8fcf006479f47e3803240623efc0191d790a9600c82a48fb700648bf47d98032464a3eac0191dc5106e00c841a896f006425b4421803210823e8c0191e091cfe00c873e8f9f0064817414f8032053a3abc0190ead1f2e00c90888873006421c428b80320a2a3e3c0191e511f0e00c8f2a81430064050429580320a523dfc0191e3d0ba600c82e88c33006430c47b9803226823dac0191d6d1eae00c8e748f4f006473b47a5803239c201ac0190069021e00c80868f3f04bc99b45e383aa178a3cecca1045236922f3c32b254d178e2968eb924ad079e2f385e303cd1e6e00c83b913091e5e1d28c528f2b18ec94146b7809e1ada30ac2c30c291e4e06991728f1f00ec4d7478b8c4e4ad223ad16b08e905160248144821704ac0854261872e098200ec3af00391e260f8910e8f0f033484847838c824bba3bfc5cb12a11dce06990be8ebb0c748d04743807a3cf2386ca53000d1be61a790ee8dcf4734854410b81de042a35bc0db17611ac61ec83188d4f04ac0778451017e41a2343c44701de04ac7e9467f8fe244743d74235804a01bc2ae80430c1608d40e2467980ae014c21a91368607085418683028c2b093c0f986b68b873bfc93c45c1826a06622dec5591e1d16ee11590f28b3f0064730459b8032435a2b6c45121b50b461da82d08a5700dc5b64523819a2f0a05fc6a70e1a02fc008838086cf0d341cb83668a3f0acc81e44a9827e3fac1da849921d6193488a83531f7911d609f83b5093a1254326864f220e3ef47f58437222911c606980db19510e3e311862d15450d8e31183338c5e1dba054c22d01510c6606990de862b0e7c1d38e0e862300e401b8c80855f094c1288dbe85473374669824f19d50a7e3198abc85030e841b141c980763e5a0d0c2a3057d01e6097811880ef090412381a1039101d600c8e4280e700644c640458bca448c8ca90332321010e2d9855d0a3900fe00c805311e5007622f903900620e3a00cc2810c56006418a829f00ea01cc01f801d0086011403b807908ea0abc7b288c105b60c443fd81e50ffe1d0c13c832705de45e445891b30b9e461c45642af8086011418c852306660abc45b43338c460a0218cc3190f2a20ac00c82db00860114290853d05020a7c23885530f2d0c66199801905de0a04186847500320a7c00e807705b6079428f875d095214ac1938623063222da295c7ff0b66200a254c31500ea01cc03b80790bd6173c13d85f1102a14f446088b7236612a228fc2811c963bd4311880488eb0a7c02180450f72148c2c0829f062a1f2c3b987b486670a0402180450b3e148c23a431980860114290853d0a4616cc14086231e2a15ec37982e50aa61d2c401852b11850a06140801905de1fb2157c2ef003101061ff8e2c803f0c6467e4019803e0a0414f83330a3e010400c87c70f560abc31187c28a3f010c022852080330ccc00e8077053e147c2dd874503ce0c6400c43338a3e16ec3a28333003a011403b80790ada15c441e84d10b0240c218cce0b04ae3732020c51f0b761d142cd801f066612a402082af118e14fc45b42af8b76147c19982ae8083207c29f881c803316ec00c8073053e031c676801d00ee0a7c28f85bb0e8a079c00c8073018e0c64020804319aa332c65b824f055a) (ReplayFast.packedGroup 6 0x186c3e14b63a62a2d8a51bc0d9146d32d62e28246971f354469b85ed1a8d2cb66dd85271bb12bb62c09268930b2cb457641cd839a349a3f9c23723a1073627781cc8a8b2e3c2a2812d1ede033465a898519a1151669e8d3119fe32f46968257026203342a241cd8fe6073432a84f306721364268816b0b16050417792869ac70ed46a5c1410929346e26c8d1a9a830d24697c0e500e91b5e75a86d69a57326c65985ed1951233e4678d128fe71fcc693c4ef0925338e078913e919f348c2f68d1e8fe713bc31b88cf0bd622c438987f2925b04b4657892d19f1233e467813f0c6e19542f584f309de10a4458849519c60ef40b18d111a37098c685cd0b1c61344619088149a17377c2f68e389a0f377c68984471ba933b695c8de299d70ee421947f39cce1fca673cee5028d338e2f5850d0a164bdc97f48cf8c6e17ac73384ef11621c4c3f984ef09e618dc73388cf180e338c0b448cf89de13cc19c86371cce19cc0c28581027612544678ce391be1362467c1850bd610a432d82631c62233c15182e5229133260708074855f301c0b442a3855e0a8c6648dd099bf39bc6b642b5856a3d2a66ec095017115ae2c4856a99b712c426c4cd599a605844d04cd38b06164c1f84ccb8b06164c1fc4cc984ae36e2621c61d0c36310a662c0f52479294e0258a5298fb0c5463e8f6e9977021465d4cc380fe01ec24c4cbb8102126265bc399074e375a655c13b1405079e0cf81e694fb050417c420d841a238a157c2af054509262c18595049108c6118823b0b39290653e840d1481326619c8188992f160c2ca8246992b161c7b54c918b024832524c5490a86292242cc3af0721068e0d190bb10b132161858930990700e4640c1311edd31f61d1839d1c1908e60b4823902d531ee34c911698df4a548cf8b1e983700e401e803719092fd68768fc117e92cf659e8c1a98d338841cb8e1294a7013c5294c638bd60a9a59ec0d91679306e59e80dd01aa32425efc00704822d2c6068c1b11962f7a4d5c62f1355314e6a08d4b0a2a34ba622c08f239d310e08387b4986b143c77d468d81b6012c096910d18d10c5606d81910d8e1b2434686b706292ef601e80db17792cb606c8b2c95db2bb45964c33825a483c0c74aed81ba2bb2611cd271a0e35c46b288051ad130167408f0321a524b60458e81125a1b1413d904a8347068c0e58bf58a2218825dec39f1edd2ec601e8f6e975b0f5c5204b9f9bb211247a14b9582ea355a5c7c1f903ea365a06bc0d7019633d25c6c08b21512cce06d8b3296fb036c6ed4b7b9952413c67a4b6da0fa02940458cf091c701444714b559aae326c3588dd496a342e405c4b4f8586418a5a1cde1089a34da5a0cb411c6a0e747114b41874e0e647164b3f99c23ecc64d46a98d521abc780869b21a6103488b4a1b8822103c50d4b3d967a034c06d8c98967b323c06b8d6a961f2c3c66180cb191d2cde02880df010d2cce0668cf4965b3e9c7d18cda8bef17dc6cf410587660412587c0d3019a31f22fbd09d1b7517d62fb85750be92bf66708d6d1a26148c6ab410581ce04123d0c5a30b4e1e8257ac5850b2e0fda467c5eb119e251a576c0cf198929d6014812694db04c48674a6b827229aa3e7c0550f9d29ae16781268c2b04b430a4a53809232ea461c229118528de06780d518f5282e09c8a0a8f3f012c3cf4a0b807e0b740934a07875238923e7c7cf006a067c15f4105a17204120cbc13101de065a502c04f171d259e0718966940703f409349f784a624b24edc0e7086527561618f9884e7166414782729367034c88248d391a626ca4e7c04b00721a044dcc6b3092a11243ac449b875e117c09d849a935f276c53c424b873e092a4d0c5830b260fd216ac2d522a90ade15b8620933308dc8d2498d859a4892431cfc7017107fe09d87e883cb097c0ff81e48e8324444f689570e822b0200acadf088a003400a88628d4f0e641fe86a6930b33244028ce292f725ec4c28caf07ae32924c2c3d907b638624bdce1519520f74718497199c20ffc6ec496999f610041fe8cf28f3b32e41ff8d1c89d713ac798879c92cf0ecc21946e98dd249fa4b1c0e50cd11d5631c87548b1b08542c64951961a237c9748aa8929b172c49ec215061a3972499cf791d9924a6097844f09011fee02887fa8e170d3438587011f9e0e0a435c0f3074a1bac313886a9243015c1d893309237039c1d990e4922f04d47f6490b873e4714209469f8dfe1a7a479c0e90c020eec21648ef81de4162154c02b0551236e46d891a91c7038404348df86360732145c32b05150aa601482a8839b48ac0e68e6511c6398c57641cd91c6073432e85810cbe399426a88df161d238e31988e2839b073447746f59bfa40546d241cd839a238c80786f50d0a197c25e8e651cc647ec3198a7c91df238c7c9865f09aa18d448448e385de39944718e631355238e17786311cc6264a0d1c1a30395237e19c84d091b7137c48b48d782ee0d22469c9a509be267a467c963081a2532465c22d11871454456484980fe021414e46a39aae358414fc5ed1ac50a2e194893a839b39947c9828b05de0732145c6a30cbe135417782e512f63e4c8b28e65064a0bbc17286a31092394432e858109a20a2c14f922b0c6622b44fb8a0b13aa0f0454085cb24ce1ce2424ca070c6625f2351c3250cbe))) (q (q (ReplayFast.packedGroup 6 0xf2e2f5800b0a1a3f321c2c5850b2e0fd20d1caaf0c4e2892005c00b034605048af433d811e1b9a190cf0719350c4673988ee84fb326c9878d568347193c005c00b13ee09f400580c302ca068c029845708c2116c09d8125093a0214188832105f10c4626c84b307960be213ec0c302ca09f4005849b0186116c0b18927079e11244e78cde84fb030c0b281a38186057459e8c468017122c06185eb0622116c22f800b19be10a42f58cdf1fb60f3c1f281a31af6324c6c98d911b0a360466384050e1631ea0d1c1a319bd07f6027868900d21b3437f81fc801717ac32a84290bd6122c06186551fb60f3c188845f08b6002c61e8b3e8017058c1f28c1b08be12340058cb31a4638b470e8131009e0e5c84d81ef04fa09fc3fd833d19f9002e1f483e51cb2058c1e7815d001507f61a68fcf0709002e60d845f001604c46818b93190e346468e879506320d3485786991a1e1c048ed400b83f6117c52980d9091a440c5298d5f194e384418c852b0d32013400580090e02370c3fd91db03fa36b232ac31108b6249c22f80c302c6122c2248a4d02ca2d04467813100722cf44e78b0f0caa28546ec804f03223dbc361854722012c3e71a8e2d161e0dc40c8834b0d861c24888465596821952526c927079e05944e7cb41119e04c401c8d2b167a273c32a8ddb142a29324e7ce35216e38b232ac1fb0bda440c7114311818605740618163091a122c22486551a5217ac66f8fdb0622323c6a98d050eb21ad475a8c89195e437a188cd55192603541888c931a12364c3ac812b03f61ad435c89cf140a3ad41d18d8521be44cc6c046558bd62df432a8c8981924bd232ac0c302c617ac2458b7d1fb6195208cc6c30d8a1acc75a8fb902312df662380d916f9195622486551912436c64546558caa112486d812d031e1b0c35987591a0519562f58d25169e1954657c3cf0851311e66f84490d46436c5c74c0581e64362576c0f320b129069828a37927631b24fbc5eb1ec124ee3f682628dcf036c37344a9a2d612a2494c131180921361cd89288eab16d43aa483d826a213228fc5a7107903e607c851e90e70ecc4394877840e21da0f3c1fd03cd0dbe2d2836e84b3173c12c428d851a4b8a3eac33b0fa914ae069852a8fcf19143f3465384c631b2061c14101860554741815f0ca60c6c8af849d07720ed449d46538186057c0aa8e830576122c326864f2466194c1a0859f01c632da329d2ff1a1620543298af504c524ee1f98d1a834717ac61e40c381862abc97483130c52264a061c341201a068c02884490916193c2cf82e511be037c06180e31a56342c4678cdf25da1b0c3598759135a0c5c0b4892d200605c413d855b1a69068e49d81a3028205a44fb915f093a0ed41f9814d063629024fbc169034603ac245864f1a16053446f8cc30b3d068e0d1893b82b20d0465b41a382820ee424e88df0c9e19340b4814d03460d0490f818d1816049449d8a371c0e32bc6908d8f1bbe27dc67c493b85ea098c1e78b3f04c60c1c5768317127524b64af8952834705a40ba81a3125927de09889f6834717ac21483cf1fa205a40bd845908aa13d40ba8149029a05041dc849d11be193c326830705ca34c41898aed1276307c6898d371bb2068c623492d946e24b20d1cc35034533461898e908ca7194c6884cc390c2229c260888e997b3d548738476996f061422d818a991b111c571478b955e1e2c95d493b8efe24ea496cd8f125a377a59fcde11fbe2cfa629c4051bb1311e3438dd4987b038c97a493ba00609ec4af893a95db09b47a682211d263a3c5768033222927de04589f695c7387465e8dd490bb023c42e495f92be13044b2493b927648a44ad4a4d996e1b2a50acddb07fa3762493ce33187a378246dc8db124d179e2f38a4d064e2852526c5e712e929265248a4c95af2b8c56b84e109be29c256bca7909c62b5a137c5810b1209ba611c22704563232333c6670be529466c78c9307ba3602526ca5114992ef619f8cc486e70ee41b94a1b80620dd24b4c96925be33ea33bc0d3014d025650d80950cee0cfc661833923ee04ec9374b0f9c3a0f646594a37946e2c3a496c92d1a992d3e098812d1a01294e1d1839d1c2129062f584291a35286e04a8fd6839b0ee41f940959a4e02540e680f7027e0bbc089494782b20d223f9c0cd219116a62698492812b13bc24984ef012915160038f6f177a0e5c6234095812a17ac38992f489e703340698c7e87f725944af84c3128d06be6e98d371b762d3c68940958c9e18dc0e685eb02f6399c3398095035e056466841af87f60ed496d87130b3d02560e68d3d02b6237c0e68d3d012a05d40bc817b0e8a216452986370ce6160473384f325b622c43898d631a5a098c172815919ba1fcc4cc81eb1a82089468682ef072a06bc61185451c5d06be50d8a4118c6314c2d4812d1ede15340d78db09a7b18dc0e6817b0ce6160473384f30bd622c43898d2d11be0a7426c8d31862e05ba696cd1b0cba057432d41cd89de0732634c3151ede31f46344cff82be0d22668c0b712c60d22020c0411c69068e0d19114997b17b470a41cd8bd61c4c97a81cc8cab063c7428318839b124c31b86551cce073460383390ce6162c0a082e51ffa0612596cb2d1bc5073624986370e264b6c0e683390ce60fec1da859e961b18cc58647c38c3a) (ReplayFast.packedGroup 6 0x1d520cec685033929be29e903a839f0cd40e749159992245241ac5b31069272e59c862f1395138e27184e109be29ba271ca7709c62b522eac5d5244132b620f85b707ed327e3f5860a9607189c5814c79954606f44f2422f8b4e09ec109822e94f3189c53c4c6f89be3c6a591cc6f16452d4e63c8b52993b0634501818a95e704e47fe493f865624fa547c97f037a27324e7d2af1599250e4a181bd12e526969598a8c93432a3c3138a6892bf06f44ec493f865224fa2ccc55312be3b220e1c1c325cd14b66fa8d3b089a37ea1b7c3bf06dd073e147852d1dd6073c29e826f0b31260e2f0828f21a1257e7a1903a915318f41f846558656195478a48858cda3934681477d925232823b2c8bf1bf506960d288a88e171c2c58d469d831634240c6463d8b0e163c30145ed8bda38b2300c83b065a1eda2ddc00706b626822b2c207038901ee041807a87f70ecc7aa428584560a142dd42b58c7a4042111c0e90c02088a118c999046e00ac8ac409781ca08c404b40fb8aca1a7407d42a78316061c1988cc481f703ec153816b1a3605b2153c14d117e03ec6fd82a707f60ad234ec2ef0b2f0b6c3c543fb85de349a15ac14d056a234c1fd862f16350fee3178f08856b0a9c47880fb1bf50a9e15382ef05690a9e0a48225029a050c07d83fb079e02dc7ba816f022604a415385970d3a35cc6828c9c8d3b24b44d289cf0982486457942a7995a0a9c6ba8d05193d0a9e68e895f054e269234bc44b073612022cbc8d30d3a165a1fdc14d028603ec34b88bf1bee4b241fd46978b2e1a5c469869d8616221234bce370d2e260c1858a4515e20f0425586850efa1d9453f42b5955e188c15a459795ba0c2c4cf40fb81f6159646f912123362aba07dc0fb09ed0a9e3168d1c81f703ec24f814d02d60a9c6918cc51a5223c46ac8df31ae634e409a819301e61b0c35986bd022e217467281831bd20ca49038b1a854f1a74694814d2302159407d8597085238c431782a68d3b053469e45658aca053434e8d239a820f1c691469d82d61e2c662869c9a4705b47d6816b066234d22b2c14d0aca34f43c540fb89ee34946a8878b05de05ac69183c7027a03ea691cd230c5e165a691cd2313251a760b69243180e06142b2834505de05b40b582f701f61a745b2456582da05ac05982970aca12e417b87eb249d354627b83311a4a05b40b58d3d1a820f1c7d68d349a8305ac17182db01f534f6198816d02d60d241438c071a6b0b6c6804d2d86524b323cbcd6f1bce1e5c6f249a596360cac4d243fb8d2e260c1fd832b0c5e2696578857915b9260e4d889a50986260a478c8f1061634b2478c9b1061a23c2696c309124934a6177878a9a4f4ba415a830d121134960a684f6939f273c5584d23936213144c14d1d95620c2c4c94d1b9d22490203dc07b0861344616d8e909a1f03cc8524d0982720b945014cad9b1632b4682d1471f11340e1958e969a033a440c24cfb8c5e18b44ce4cdd819a473a664c27b12b532ce0738cdc995f18b4315862f1329323e5338959152e27bc1968ac2963f18c458f4c8b816603aa187c30f1675322617182e1010d31ee52b81bd13ad31465298262988f172c75d442f8b9610ba37fc1130f8d0bce17986fe88471fac328441d8846107404345658c26194414985651cf5311610e8034983703346224b9381ce025a2d7c5650b5d22164428b1a96fb06f43138aca96cb161c2c7860896b74c0490d4b539d4225da1a1c34316352cfe0fd81f703e63662587c81b253d2c3600383dd07ae2d4a555c58b0b064cbc3014a53800e0d6c05b8cca949b38ac71d85271b9527de65f82511a6521865808f451609206e1de83b90c1507361da81cc8a57001c1d18397189d0d0e0de8a00856b4ba455842558c52189c4cd40c390c2228c1b0881a8017237c15a859304aa002c860848b091a0ad42c18593209a002c061858b13ee116c1a1864f25790d0e8268ccb258e29340af8159188614ac1a1922e93ef122c15a858b0b0612344fb86051f421822061c4d90186108c1a3852a949b02d46654679896219e250ac4cd0fd909562788254856b237c00582b5091a122c50a88610f71285650a862d114d285600582b5091a122c3dc49f7868610fc3dc49cf8c5e264a4d5c4c11d851c2e4b2911d14011bfe1788086856b403415a46559c9a19b215ac31311be0ad400592930dfe273c189863113550ad632a84290e1615fc18b83130c76122c215807d056a18b44e7c9930c662aa2385c65524da1954214857f062e18ec245807d056a0c4c46f86ff961a26c217fc5b1042a0bfa15ac0430a360ad47ab4655891a002c21192230a5516be2ae913d0fd514ae2db8f11062e0c4c29586550dfe49ec2cc85c70b5e18b454d45af8b5e18b448445af8b5e08543168aab14c2254c27091e506561dec33746ff8fd618b4430465591be165e4d88635156114ae189920711be2c6a259c329141d002e46f800b155a18b458b4435800e0d6c61f8bd918b22d6c8848ba887d32f3c45743c5878a0fda1e5c051199108e611c8f76878b0f148dc4255886a12ca005c347001507f688b825521a5030e95f84d88017030c00581fd02ba006c2248bc517b6436c5d541fd80160f2c97f80c30bd60ee47ed8007007a45ac2248bfb02c610a41e78c1d18ee2f6c5c88c5101b22d94529813103f9)) (q (ReplayFast.packedGroup 6 0x3bb409e80590c2219443ee820f0b36248401f930d10f6330c79340a181ea184430d8053198a028402f8ce48153005401a816120d6058c09e8007007a1844285850d0ca21f7458a8f330032035460e85eb015230245ee804d09a2030c2cd80f501c6017c5cb89cb1ede0a0a268c04d000e00f40298057172e272c7b78baf168a308c3dd428396be0a0a241c8df04530bbc47840c38b36038c05040a9800e00f46138bb7182a2d345f08c0d17f20e84114804d0f7500d600a906b027a0164003835b0a16160c28685110a1e120c0aa80f723620aac16f903709a2334c330815301861fb401a82630112315c5f68b571852300c1ec80a889a300540ab8483802a0164003835b0b26160c26883f50ba63bb40b682bb1d222e5c241800717ae315c5df8b5707b23c1a329c249000e142c69c45d3800e0d6c2c9858309a20fd400a906b00b2174c124865317a62f1c5a28bcd07b208b4480465389a2005483585d30492160c32e8c5500b2001c01e800f05de2ca44788bf9182a2f8402690488ba7058c00a44d1802a0164003835b0b0605846698eed0cb6194a1dbc00706b6184430d86170a16081c15c8bf4802b1f2c1db801500b226f43e583b7002a01640b7850b0c22194458a85830cb6144498884d112d62ad452985d2956b165430e8583057e090c47849bd8c22194458a85830cb6001c1ad85930a1605641fc80c30fda098c6308b8b088a419c2ca8583048a305c48447cb8f962f6a461c0070a162d345f088c3185925ae5c08bd501de2e72215c07100d610aa3e5c50b0c22194400a8b15001e0edc0ad8d41000e00f42ca85830a22057412385d3183a2ca46048bdd0f96013400b91dd13963dba495c93517a22ad206ac00f179603545a24817801e3dba083d129117d005602c800706b6315400a8cd3020e134469e8b0d144a1e96220844717111346003850b01861fb4325858302b2497433080ed04c62b7c630448391be098a00ac059020e0bbc46f815d02b6005484188f0820f0164325858b020e237c177834705ca0d142688b831746156c14388f08597001c1ad85830a22081c0da410781ba4c6c62a864b0c221944107903f26060bbc59487a5189a415c4de8b2481bb003c5e980dd1795016602c8107027a083617791b0820f041c6a0820d000e0d6c3088651162a017c82b89cb00360b2c0b7906716522c945ee8bc91256120a165c20d0c2219443ee850b0a1a3ccc58a8583083e01642ca8cb302b2090c1779052820f0834308850b0a1a13ec26986510fba083c799842700be44a401f8ba70b3e0176003850b102e215c1b0887c80b3083402c813d0c22142c28686510fba083c79984270fa200fc02e925f09f605b415d923280bb1844328820f162a41ac09e85950b06057c121805c80b30bbc02c405d81ce1844285850d0ca21f74799841f16a1016610686110a16143402c816909f619443ee820f1e66109c02f9129007e2e9c02e4059841a039c626861b0c22187432887dd162a083c01f810700be016482b89cb059613ec0c342cb8c9606145f589bd059625aa4e5c9cb000d08365dc820d02ae1422106cd5117720bbc308865120d604f462a850d0a223a44089801b172e03b417290371a6a354c5e4819916961b0c1a286b3030a083479b8b99022e2e6c0f882c317c52e6e5fe90a518012e665cc81f11735354e003803d0d123dbc75a8bd3175e43fc5a24d51977205842844c1189da33125f5c01b172e35425e4cbc703e22f225dacbf303e23022241c64b000e00f40cc8f6f0d8e1cb42418beb03e230025a5c007007a06647b786c517ba3ad45a58c110d622ed260acbcd026a309a5dccc151771005662a864b000e309c6128b4d002a2e0256fcadf17153056284815b076d2f563258007184e2b7c5c043b78c96001c1db8c669747001c6138b8120ca2eda5bfc4d31f592c966a0864b000e00f43a98f6f0e5e2f545928482937b001c5ee8c15137a2dfa5cbcba3172d35463258007007a3dbc3a98bd517ae1cbc6a84b6b809e01245b54c55800e0e7c1d08c549aa3110424147c38c22185c02a922d264e1f0a6a0d079210134f6325800718c2315c5c5801516ad30de003803d130a2d7c5b390791edd2ee60038c670742192c0038c6718ba2e4400a8b5c964b001c1ad8b249707192c0038c37170641945dc4d39978e2f345a288cb17b101762cf805d10ad2e5e5ea812f172d34d6026804b17352fa65ff81f117d12f760fb81f317b910ce038806b086534a65578627236d21fe293887e91472abc45185411149349e50b93071159348e2c585831a461812692c07100de4b12691ce9b0c1117f680d8c488bf317e42fe4d1d88d2331268dc39907063d3c20b4d09875a31ea0f0c083010a0be203fc07f03c131ee1f590449893182c7f3860893970e5c1d08c488ecb31ec52d438d9cf20e3211fc23f0ec924fe49f89ca9a0707d45024ccf86620be25b1c0db221925be4b7893696bf2d8c5e549778b122d7a4a1c39b07423842297c52f262516764a18976847f093c6674233846608fc2ce4ce5a58611b20f6c125066206320f5c1ed03d600ac03e80c689030e942098ef309011236246848b010d33662a98e58999f094c6674cc98c4e256256ac627159129de313895492df18bc4b74481874a12023b2cdb719b101de2e280768eab13dc3b246858bba) (ReplayFast.packedGroup 6 0xafc97f8c550a2245d47fd896f1d8e30da271c0af0302310a02cc5bb002a001c1ad850b0a1a308402c8c2d09a32924525406980d22f240cc86c90e4210645f44069800e00f40348f6f0e1e10645e944bb802a142c2868ac687d32e9c02e40ad815a30aa1e5c44118cd0a16220879e84e3234c18488da815b001c2858c7116b2232c5f740a98f4a001a02cc00717c2145461640199006059a00ac0a9002a0504327820b015a41ac02c83b901d2006403987e9000e0d6c285850d142e0fa202cc2ef00b2160c32e80ad04e20a14003835b19a648cc51b4285802a193c003835b015a41ac01e850d0a22143c243929120ae0a1416f9037198a1f845ed801b0cc231a2142c015091e09c405680a900b2463c91980f71a5e05b2138c0ad002a0164327814fa0d60584058c249045502b61778583002a02a4105864f0282001c01e835b0b263ec40a780ad2056334c3f483b90032415c295803f0fc20f2c5ed40ad829e02a402c87d901523ec402c80150416193c0a0824901ca1fa482b852b015a0ee400c803f0fc2196c5ed40ad802a02a410580591f62092407285830c9e162c3018b2905ca0a1c3f08bdb0162003c0a087e920ae001c01e848f0a8a00fc056414f81523ec410580150c9e050402c8007007a0d6c2c98583029e40ac3f490570a560a1413883b907d6006401f86530fc20f2e00d861684e30054054820b000e0d6c2c985832056193c308858b0b76180c0ad829d1cce0d145088271142a123445f84f718e50a16054814f1f62016405b82488457001c2858c2f18ee2d744658bf2829f0a1402c8583002a1974054820b0282053c1dc80e909fe352c5a8822a829f0a1405480590b06005432e864f0b16180c594834504ee0f2c11592db029d0f2e0548345002a121c24784f907961a7213bc58b0b2a3eb413b8962850b02a400a864f0b16409414283b909fe3f72142c0150b1602a4143864f204a0b9459480591f620924072815b04e202c663b8c5d0452318c0584271802a02a4105848f09f20f2c01f8186845330bc5c882ad17e502a617780150452001c1ad80a919a60ee466580e704e248cc2cf4271802a193c05485830b161814114800706b6334c66583b91fb2005432781410452001c1ad80a919a60ee400c8bf70a1a143c243929120ae14ac125cbdb0ba62e42054c0590b2a160c11480a907d6091c00a864f0f8502c6003835b0a1614344db89bf12fa25b449b40a9815208a42dd80150c9e02c405b82ca81630164003835b0c3a335415f40a98452001c1ad8cd500b2313400a864f25fe4c6c11485bb0a16134c26680b1016a056c1a4824b05ea123405488b484974b6c6218339030209c456d8c728457136402c814f0cf2059a114c0150b16160c115824b0c0a41ac14282290772276c061422989760a142ca858300b208ac125906b0486162c302865d25fe001c1148a4318520f5c61244bb8456092c1dbd06b02c2030a142c22b0496005409f8007007a14342878487091e4a442959057050a00645fb8bdb001e3dbc09682e5198a2eaa142c01500b208ac1258487050a1434287929120ae160c2c586050cba001c01e80dd0a0a4bfc26887ed05ca2ca46088bf717b615140968ba517420f5c1db42858b06162c30286110b26186c0ab84f909fe1b3c25d80dd25fe09c42718161185630645e08b5926720a12115c22b002a092c2c1858b0c0a1eec1dc8059105a05ba115c24b002a1eec1dc85830b16181402c859509fe276c3e54227844e08ac5a3414f8a22143c26c814f02cd1f2e12387c38596030a3ddc24b00b21eec1778c4c8f774bfc2c585830c12187428582bf01523e4455b4661825a2eaa32dc01b000e00f430bcf6f015b04c40968b7480b30d1c30b801500b21eec1dc80ad00164b6c24a813b0cb6001c1ad8ccb02b24b1c621465b802a002c056805925b6160c32d893b0cc11eee3308059015a0054003835b19a6002c46f92db1275198602c8c6c815b02b430bc24b02be41ac06143b7945628ec52a40ad802a123c24880590a1a143c0059291000e0d6c28580ad04960edc295905700322fdc6368b91088e24ac2e9c007007a003c64040ad80b21414277824b076e02b40ac80c2815b016400a858b0b061824003835b19a6092c97f84d101ba196c24784910a1a143c005929102d20b941778b2905ea0d04562859f166e02b48f480ed0ba62f6c0038193227e1b0c5bb8b85170e4c7c5b045d3927e30e2268c0070a1621a441183611169092e327801480b3058c02c400b890e002a106c00706b6184430d86170a1614449848bf480b3057402c40c38b2a160c122800706b6142c69340a9800e22645f94059802a016427f83b90016352a02cc0150c9e0edc286850f00b2002c948905702ca02a43e187e1000e00f45ed8c5d17222f145ae8131049502a600a864f0b16160c30180070a16143497f8bf318ee145458e8b29179d016600a864f0b16160c30183b7000e0d6c30885930c36142c286850f090e123c27c86cf252212ec1388c7309c6059497f87c307962f3c4b48a17150500d65d88006802f2dac9169322802b005409e820d0152030c0b68015057600d405480151d22005c8ee89cb172e006c003835b0b26160c06183f91dda016432d826318c22f5c79385c285072f1c49a8a471159030e0548583002a057c330803501ce))))) (q (q (q (ReplayFast.packedGroup 6 0x13141b08195117900d60118021002a142c210886d0a82219200cc0b1002e0054692805700aa014c003835b0c22162c01a80191996018c06184bb25e611047cf853a818714ac00d8007007a31945d48285189d02c698680151a4a015c02a8053002e14346358c0318963c9c43f4069802a0164692858b0b06180c03440a9a5aa4b62050c05700a60054692930d00ba310402a850d104a2084058847d1f3d01a602c8017000e0d6c669805300360054692805700aa011c01e806900be02a458683d700c62f4c5d0812d18f9017e0288057002e001c1ad8cd3002a349462c8b6f07ae4cb44084059938a030c02f805900d202842c1858b00e61812050c0170b26160c286850f01aa0e3406a84fd0c22005c00a800706b6186c0508447172204fc8a88477258e1ffa06ac3b9000e03541ee882d16b9035600a80a92435030e02f8fa100b102a600a850d0a1629245258ae9149d017e061858b0b06180c0348017000e0d6c669801500be02a490d40c380b20054838865a81630054285850d20bd02b61eb841881530054285850d164612ec38684c5098228e202fc0170fd9016602f80170a1202b4212881f0b16160c02c92310c09017e00b8509015a107c02f858b0b06200c0b58069015202c4302823917b62dc45c88523178902c66a089cb002a080c83393230ca502b600380690796028600a866080d3005c636403580a6015c00a8d25261a0174620850b006a006200bc01700d200540368071093a005c03480151a4a015c029850b0a1a4c3443d88a3188101a600b805700a60054308861b09a601a496a92d907d101a62698015002e349402b805300e2142c27c84fb15564c3400c805d188200d6979870d1171006698680151a4a015c029850b0a1a220445a88c515d2310200bc5830032058c32e861d0c36005c308801902ae47840b18161006a01a400a80a125f218442c58671162a41ac12481070159028600c8161014100d601a801900d2058c06e906b0b2a160c12380150a162f7c4618227155e189c48440a18c3a186c00b86110032055c8f080690b76136201ac1610033028400c834700690286034803502ca142c2888f9b0c3a0afc00a8229211d00d6034858b0b0600d410680590c0a02c41658c9701ce0fac675867880b3005474d40358b16160c304801516b5005e01a8059162a0d1c0a7803500b20d1c0398b1500be14ac00b8019162a142c2888f9b01622cbc3f080e517b5016605080592615028602c803500d202840a7858b0b06180c285851101623e6c00c40b198ee0054003835b0c3a142c2868a17057e08a44da40a1802a001c1ad8c3b0c22162c285850d20e215a45f285eb0762005c8c48345165e1e34102812102c202842cb88f081432f34007843480b30d1c01ac0b100d20054003835b0b2a160c28881cb02c2091c01a89c7010a0ef40da80c2806b01a405881cb02c2037402c80d50a1641ac1158bdf2672017c82b89cb02ae058401a8b971a22028202cc5830b16181c2ca82470a1641ac5ef8059044e160c2c5860725fe248a115c5950b06090c003835b0a160a0a0e5c1630163072c10680b100d2005411582cb192e02bc0ad9299188508ae2c18595048608ac2c1858b0c0a092c97f83b91fb5092e00a857b0c3a0afc285850d162208a49228c76841b072c03480b102ca00540618f6d0419072e034801501620ef47b692c481cb35042a240b18b16160c05880dd802a14342858d230ad102c6302867880d301a40e580dd01ca058458a80b08397058c06ec06901ca13fc285851101ba017c4e5801705320a5c59781c70243350432940e5802a039469180150a1614342b483b681cb01a400a8d2301bb13fc33c406981ba16ec2c58069002a001c28585830a1a0394838860318ee31745ae870d07b21342072c0dd0b1601a400a85950a16160c2868fe50ad21f2c00a850d0a1615a42888313062e072c06140dd82c201a42c5858302ca037428585111f36187415f801520e2180c61780e5000e0d6c61d820b068a05043f4801709a6056c09087751f5a0614993827682432fcc2c585830c0600547638b91055a174c4e08bd881bb01a42c181650b1613e400a800706b6142c28685111fca15a461f834909a6056c06e8fad066240dc0318b670495037600a850d0a1615a4003835b187e02bc6218d7f17f6018c82b8a870ba62f6a034c12109c6058c0ab80dd00d202c683580b080d300545f283b1002e1434285858b0ad246241028b2f0bd6141c62a819900362e5c6a98069179106666888c1080d3003c003835b1aa601a40cc8b690d8a07c475a8b4917661ac45ff443598aa001c1ad8c21182a01a206ec4e302c6055c09084d30cb6142c8358bdf2672160c2c5860701ba141c1a492ff086a0b34608443598aa00542858b97086a354c38688b289c7048427180188cf30054003835b20a2198625d921a8cb700542c5850b0b061434304856889c70d1c090850b0a220c4c18b81cb002a162c28585830a1a18242b480c289770054285850d20c212ea090c4d309aa05940b0815b09c604847d6850b0a223e6c30b8d4118aa4c9c5b38653800e00f45ed8bb5102d185e1a281848243187428585111f360afc07280af05221ed46218015007e04840f04545800e00f440b44e38a0e0d242718fad0c3a0054286850b0b16160c30485690596) (q (ReplayFast.packedGroup 6 0x288216bc4ef1f010b2e8df84cb087a0b8c089923e85930b5c68e42b78e8a06047a9421f843e3112097c12f01de1d642218fba856b121424487b884df0c3437641e3851e3b8419781e304dd092e875860a83bf0b942b984bd03be011426984cb04960adc15a862d0b96168c1948b0b0ef61ddc3178ebf1c961a0c36d82c90afa0bf491082bf85de0afa164c2ef13210ade15b862d13e10ade24385cb0c5a274c4f287d713c5092e164824b0c5a2a8419491f914c5092e31689ea802b0dfc00a41df83be124424784ff0c9e18320efc2e500ff011492984d500fe077c12582ef061d092e26a807f03be274426a807f07d2077e03f81df09aa27bc2658aa5097a10820efc07f0996135426981df10c21d944d284e1101d077e02284d300fe132c26a84bd04960adc5a982ef03be27844bf89d7093a23f20efc473129e28fc53d8961123e26a496685b103be2b6203fc07f01ca011403f84cb09a612f41659213064a18b463c82d923f22992165c07f0996134c3168c7905b227b419482ca85b306f44e98ec513b10b2e4888a65071228b203fc04500fe0ade14b9213079a182c78e82f719161faa03fc4d309960114125807f079618b451189e5120e297c58c82150bae157c379424ba4860a3c0b282f7079a470464f407f856a18b402284d300fe141c213842505de092c657407f808a134c25e84fb00fe0bbc657428b8c56289a03fc4db0bd6157441a929320364ab42e3834705de0a2c03f866f061a08543bd82bf0abe1e5a15ac62d07190a1690281888497146c021837100660bcc2b2407f91fe24343b387771d7e397a022c04520fe134c03f40a99542189c2bd407f89de402c938850720860ad2022c4cb09aa02a403f8aff008a132c26a8aa505ca03763138b00808b132c26a8b0510c2135426589fd0652134c51f85a50b962a9406e82ef1352077c4b083350eea29ec48f83bf042a403c31986f315ee46f40228afa83bf29ec1df860f0a7a0b2c1258afa81bb135426589fd0652134c51f8ad901ba258419a82ef0eea29ec4d492cd123d037656c89fd0652085c53d89a724ae1c543bc82b715f501fe06e84d5015201fc56482db0c6a272206ec4d500fe02a425e8b3909662a2a03fc0a90996135426984bd0676172c21a807f01ba077c1428a35251a2872142c9a7188d01fe21a8331050a13b40f68761024a192472a809b0c3e10e423782d900fe031a142c43506620cec05484cb09a6135425e82e5050a11f44a48a3514ae0cac702447d8b960f0423e89a71e3511f62e58ec106562572142ca2f152e0f041424435867602a426a84d308fa12ec21a8765134a138462344358976135425e82ef086a18d44bf4435865210d225dc33509a6135451789ef139e0ca4177877514ce266c489849d86120bfa210c329084111f625e84d501520cec5a9842108e647e44d2447385de10d68fc8635131d10868fc8a66867702a419d43e98c6a2b4219dc4d5061e2b44177863513a1077e5178831152d037627681df0ec102a605483e901b9077e30f8649024a0cec91c81de87d3132c172838e81bb02a426583cb0c5a31e417780dc8797132c3168aa687630b942bd42c98c5a2b2a054c0a905ca095616d836283bf10e40ef82d88153095431680a9059215ea1c4c30d05fd0b2617782c884ab18b412a43618a6a0902141c28312e9095626984bd07120d840728ec312be09521b0c3350eea12f417783610b963b0c4ec893d12050e261d88389146228b41dbc1bd13a50e261c48ec301c90ec61c68ec3071228621c6c2ef06c10e263bf85a314d227644a58b0b042e48843bd43618c5e2672165c5530c622bda164c62f132d0afe3178980856f1c941778f47135218cc57b42b58672327413b913514ea3262146c0a90af50a169558ec08507189c4ad4277813644d212ec62d0c562ae212ac62d14c9092e10b8d7c800f001c2fc4233800e08ca124c00715e5025e0038096848f001c15b4239800e0ad2115c007172508a60039010844f001c7fe420d800e218a102c0071029080e00382c88397001c3ca41b5800e45da04ec007013906b6003825c8207001c08141a7800e3ef20a7c007220d016e003805a8243001c7e34107800e39fa07fc0070c4103e617582ed0fa10396311862d159d0376317862d1321035656a857a819716cc30340c3941a2cd2058c7cf034d02a65be89ea8143032c1c4406981b21852031c62304a9017e16380f880bb08042994059826a170a01ac13114b1006e1ca847280330ee4146401589ba1ba2007c44101fd001e00a850d0032003c02a80571a4a001c5e888a4800f003c00a80190a1614344518006802f14544574007802a003c69280570a56014c00d806b00aa011c0388019002e001c01e835b0b2631ac5d4805f025a42640318f6e801f006400b8015000e0d6c007803519a60ee44e38017006a001c1ad92c7001e334c1dc8019002a127409d88031885003e00c80150a1614346948059002e0064003803d0a16160c2868c6b17b2319400783a1088204d4554885f0fda2a6c4e28ab104c63144261900300ba3a343a184490ed2313a02ec50b0a2207bc0d681c717e1016600b8015000e0d6c01a8e9b19a500d600b8a4100330054308861b00b201a400c84fd0151006600a8d2500ae014c00b80070a164c340588019083e028402e8c41006a) (ReplayFast.packedGroup 6 0x3a1a044c4791a2603bc06d90db1d0e1124227855f250100066ef8d6d0112000427e809b1bba37542768f4306a23764689844f025d00060008508813700f40448d6d025a012c6ef84fd1bba11041d0809b19c203348648191122e3dbc68986c5089e07bc2a08dd91936015c1d680e71cf5026e04484fd1bba35b408a8c1f02f2038c6ab84290dd6326c224844f0126301c6ec8183229e0eb42f28355013605ac0d7823304ca083204dc15f22e902266b6812d0096377c6f085030a0a02241bc8ce101c6026c6ea803d021a344c09f815302aa1fec64d81ef01a61e4c1ee8f6f0d8a0e8c1cb8eb51bc637647c490c509d504360968b090219026e29d809b03b7064c1888d1281370de4670809b025a04fc0a987fb193607bc01b80d30f261b240ed8dd9140a083c6f141db9d1644d4298855503b50de60968ddf019a3ffc36186c51e023ad41358c9b0116445c86990b5079e101415ccdd521ce3762135c12d1ffe1b0c35980cd02a6344c86487591a0e11448988dd8800335b40968ddf1bb6141406d8ea70d8a3ad435580011aae05e467091191936054c68990c904cf18d408540019ada04b46ef8ddb0a0a136c06d8143096642840008c9b0946099c06d90db089204b475386c50d9a1b0c78084791e1623e47d28dd908a6176c10b83af1e860e2c3938dd506961cc41eb839f0a2e0d92133cce1058235b40968ddb1d4e1b2406d85050096014406f84590306374c1618dbb04021e9c3df8a7d1bc60d240e482b91b3d00066b6812d1bbe02246ed8ea70d8a1b6436186bd1aae036c85084b319361b24282804b10ba0004670805101be11643a981ef0f7e099c27484ef03060f3c6e984c706522c0a133cfad180e060c3ba40899aae03cc6b68ddf09fa3784250808919361e4c0468ce6811313f408a8c1f011206240c38c0704ce09ac09040899ada355c6ef84fd1bc20de4073812d097202e40168089219a1afc6ec44b99ada355c1dc84fd1bc220b41bc80e70972138c2b690a11bb2015c3f48f43072211f430c813f1a0e3d4c54c81bd15ad138e6b681410a4512e627e8d571ada04540c484fd1bc216e42de88591bb215b4271820f24690de6224923715d90d461d98ddf0a8a326c1f381531aae3d0c6ec839b089e1bac16c84c5097e3d541a8837909723ce456c4545826a034c0c886c70e5a3d0c6ec839b08d3113c4268627122d10a66ef813501a6064436285411baa1aac36186b30266023468984291a6e03cc86d90a5173d10a660f8c1101ea04dc2a2846308d210a22a2c0f5026a06443618f010302374c0bf8ce1214e29ac6dd45418742110486144298452044a0ebcddf1bba075c0a98d130a82338406684288a8305e40b88de11a6e113409744299bba377c0eb81531a26110c0ac90c91a6e0da60b9834883af377c6ee81351936034c0c886c30d8a3c0475a854103ae3784281854519c2022c8699117216a10141e78dd5085237641b485511d15075e0bd81d68acb1124227855f9e8637622a9c2bd09d51516363872d02e234dc437844d1bb204641e788408a83377409a8ddf01a606443628eb51bb60e9488c805919c205e40b88b4283af37746ef8c9b01a60d240aa8d130886432469b81750a06068a0e5c1410772072c06480d3019a148c3d58c9b19c2081c6dd815302b205c40bb8d9f1a26373c69b8dd3055a27520e5c3b90292307c2a08d3702e605d40b88dd31bc233840c986c31e02072c6dd90a704ae022c0608c9b080a039c6ec803f15de07bc16081d6839729ac1678ff5207a072a2a0c1410292044c0968d130a6a378486481911a0e1b0c35988ef0a77112422886f91bb114d61dc84fd0a674bac295c9b90d85067e0cf8d9e8a47036c0668ddb0ff63382288c15b1935143e1e783d91f3a375222cc3a507320e7c6ee8dd91baa11647a1450d819a142e0bf8ce089c70334670826b180d035e06b8b7b01ae2db226ecd911a0a32c212cc21304f60962268c4f900fd0a8630784ed0542159c2ab84870a0e1dac3e842a1890e13b415044bb912618c442d4491907e18c4417404380863b7c24390ea8087492420f863d09a632b42db83f10a1212440378027004a4664021823705de071225ac62d10e91246924841f09a61424248848f0f7112ce1ed8f0680c301840c8447d8df612d2239c6c50d56042c31a8fc283af3c0434881d70179067e736819f1d26475a08bc0f30586045a21ec2c31776429a21cc30b061a239a21aca770af5108603f850287d32abc31381a2879b0f341858888879b247c18489a88797041c7f5851c821b03bc223810c871b100449442a180a63c8a0e1c3a100b1068e150899307962ab41e689e703462acc3c585cb11be2ac449e89090386480c1c641c383460f343c588df1562254c1c681a315660f2c55683cd13ce2c2c3bd874b0b961e2c46f8ab1127a242415089931ef6070c29e915c83470a844c982ef07962ab40d18aae879b0a8416d899287970a844c982ef0796188c55743cb95620a8493e899285430f2c46f82a0879718a4557438d8c562aa20d1d273155e189c2f591d506363a8c32f8e650ad2418453084290346103471a42ff86120cac17f43898b4a40a20d1c4d503450cee26a92e885e7237c1798a2509aa4174319898085fb28948c68a2a85e7068c18d84d52242289a16cc2d9146a398c51942d98c5a))) (q (q (ReplayFast.packedGroup 6 0x4b478086c31ffd017e0d98d6d0f0e3c043618c1f04fa0b3402f81011bba04d47ff410181ea040416a80fe859b09f40d981430176062c16480f5183e0aee02f8a6b08c603fa13ecd6d0f0e3c0436180cd059906ce05d91430365099e1cd8058836735b406687871b7609f46cf86a505a23c0436186d30002307c15d8267055617dc0d984eb02c2377c32f85c1125a37744d6847521d633b215dc14301760aec1a08d0085a33c0436182cd1ad909f66b687871e021b0c066827d059b4bac689427d9ada1e1c78086c3019a0af4133cd6d1d2208a68b98d3683b304b47d441af9dfa23ba03ec3eb07de376c5b18dd480cb013c01e801d872e3dba007c1ef010201f404287ab040e083c6dd8d9f1bc6066c6b6801d00ca003c6ed81af1bb207641e7822907de3754676834d06ca1c1437e86df0e123fe4569824d180e25c2114cb2d1bb6036c6cf803b1b7601340008c1f1ede04d40988ddd1a2611d4676919d0a4214dc58341d99bb6036c1078065040e367c01d807d010a02043d58dbb009a07bc0008c1f03b2377c7b781350262377468984751baa33b42908bac83b307bc0ad8d5703b204c40b08d1283b3036c01d804d0d121a043688f011e1633847d6816102ca0894689907b1b9d06be107801d00ca081c6cf803b00fa021404087ab1b7601346b6800f1bb6036c0f78f6f00fa01bc0428001025a04d40988d371bba344c24d80f505d240e2007c20f003a01946b682071b3e00ec03e808501021eac6dd804d03de000404d8dd519da41147ec8c7b079e0fb42f5927b1bbe16f42f08c0719c203340d791270ed20d2c2248365001e1b346ee868908be04b469b41af9bc63764596834d0a9e1d3c1b2411782a6355a04dc001123501966f18001074e0e8c6ed891b1ba900761078de3003a0e8c1ce8dd51bb20d3c1078207010a445200ec1ef041e01f404280810f5636ec02682071b3e00ec6b68c9b01a600747b78d6d0002307c032812d026a04c469b8ddd1a2606040b982cd02fa03d423a8de11aae331481c8ce11baa11246ec8b2d0136101434f8386803b35b464d80d3040e367c01d807d010a02043d58dbb033601341078de303de000460f8dd3003a338408b8d3702e2355c0d78ddd045207640988d1308ea3754676809b0d321b4c999909c84530e8c1ce8dd5041b0b446ec41d981a61dc46dd41af826a0ea47b7411783de01f404280810f56083c1038d9f1b76066c01d8d6d1936374c00e8ce101a6378c09682c3035e377485186b90236045c0e5c44d1aae05e46f041af825a374c64d80d3041e378c03e808501021eac6dd820703de00040d78d130a56063a0d7cd9f007601340008c1f08ea37541d187530d121ae43688117013e355c0aa84ea8137326c04680d320ea42d427581631bbd00760698dbb009a378c0458257214e1a9436e900103b20b041618525165a34dc00e8ddd026a4982000c09b0002377409a8d6c8003026c0008d37183e35b40988d1301ea06bc04d8d6d000234dc0988d1301ea04a46888126835f11840a2c457034d026e04d80011a6e307c0d78ddd027635b40a28d5702ea3784282817119c203347ff86c31e0205cc6e98267140608342028dd910b2433432383570452072a106c20d0181099e0008d37028a355c0b98d6d035e37740ba8de102e233847ff86c31e02302c6ec840521a6251c64d41459ada026c0d78ddd028a13f46f08267183633846ef84a102860c4424384e714f2297a133c09b1bbe06bc6ee814509fa378425083b90286000469b813b00a6099c071827d0622121c273859b0f562cb48a58af90c4e2a7a188c0011a6e026c0d78ddd028a13f46f08ddf094209f40be8dd301c60ee409d80530622049c0178029096e44d4938859b0f562cb48ad89f906522a22188c0011a6e06bc6ee814502760b843fd427d82761fec1708aee84cf06bc6ee814509fa37840a180011a6e33840c584051bb20b345774145813635b40d78ddd1bbe000469b8ddb0a0a036c753845b0d861b143648f010d9a1c84133818102fe374c6708971212243347a1824d04ae00cc1a58dd51b760f5c0a2839f06ca14bc20c854d1bc5099e04d8d6d1bb63a9c3618f0101b614140008d371f4a142a0d7cd6d0136000469b84790a0606bc6898c1102ea06040bf8d571ba6338447c820d84ae0b3c6dd41af88f2026c6ef80011a6e110c6b685030a1a3a1c0788b94813735b40008d37035e05c46ab820d1a2603c413381651936034c04d4267800234dc0d7823382fa0d22106c0011a6e06bc0be81db82c60d220d7c0011a6e014c67081af1aae076c1068ddb09f613fc0c582cd00fd08360b08c9b000234dc7488163041a13e46f084010aa60282106c40b1936000469b80531bba011409a905b0c163c1c28784ea83b733840d78d57019a134c6898afd026206443618f011f4a076c6ed840112e2378487384f92501076e0008d3700a613ec27f8de100fe4a0420281250abd06be0008d3702ba0da2097c13106790006000812f1bb613fc6ee84fb1bc211346b681db02ae058413e412f825e00040b08c9b025e35b406d812d0002064436186c50d663ad410690e1014e37541e790e71bb208cc6f0856d035d08ce000815709f2355c6878ddc841b000404681af82ae355a097cd6d01b604b468980ef021b064474386c50d56099a04dd1c90c6a) (ReplayFast.packedGroup 6 0x3c6ee800b1a6e35b40338d5716aa15944354067801e37741d28d6d00be326c069800b1a6e016c67081791bc2113402c405f80be019c6ed405f80b6338402f8449001e37740058d37089e37647a18dd500361b34000884107d643bc1e78ddf06961104140406780be016c670800f1bba002c69b844d1bc2060c6e981791aae35b4044815f05f6373a02fcd6d001634dc096805f0d661b0c053805b19c2019c02f86bb0e46003c6ee800b1a6e0004420886f1bb1019e02f86bb0e46003c6ee8d6d001634dc09680671aae21ac6ed809b1baa0e8493c406780be1aec39186b9001e37746b6800b1a6e04b402581d700fa019c93c405f801634dc04c8d6c8037002c69b8d6d0d6a006c02f80998eb22bb408b8d1280bf1ad402f8dd3001634dc04c82c31b76006c362800f1bba35b4096805b19c2000460f844f1bb2301c13282690142029e7538dda814304844204099801e37746b6800b1a6e04b402d8ce103b2072c08d405f801e37740058d3700b633846b681770306355c41e8de0803735b464d80d30d8a002c114400f80b63384007801b1bb605043fd401b9ada002c69b812d01b6006c68981af001634dc00d8d131ada036c0a0805f1bc204b400084511bb206441d7852a80bf002c69b801b1a2635b406d812d0096016c670800f000205e40c184591aae374c8e491732142436c15586c905820b0c2248a7d21ea1c4c0a08dbb1bc61fa40e4819e803735b406d800b1a6e04b402d8ce10002307c00d8de102f2060c23a81910d8a3ad467f8b548037016c670801b1aae055446b401b827e35b40058d37025a000400d8c9b261e3c1c22483d910aa375200dc00b1a6e016c6708d6d001e037c59b87e9076a37646ea8451217a152c576400b80b633846b6800f02fa05fc6f0800b1a2604dc02f85230ff6376c0ed8ddf0132037c59b87e9072a0ed41de8dd91baa0ff41a683d71216104c676871f0e020af400d409980b633840b88d5702fa002c689805f1ada04dc00787fb1bb6076c6ef8c9b07b61b5c18c405f80b633840bf8de102e2355c6b68ddd026a017c04c8ddb074a028464d8f0700b20f3c1ec844b057102866ee80991bb60e9402f805b19c205fc6b6800b1a260144000816100b211245de815f01f5026602f805b19c205fc6f08d6d0016344c09b8051001e038c0438395075a3764045c44b00b1017e02d8ce11ada002c689813700a2003c00080c901b6034c0438ddb19360ecc0b08dd51bbe11040d1400b9ada064c6b681310212016c670817f1bc205c46ab86c50d8e1aac39680990016377494081330c4e377c34b8dd921ce0f3c1f783208017016c67081711aae35b435580991d6a0424007800102761fec6ed8627155e017c0058495076a2d540b28d0680bf016c1198ce080b7017c02d8d571ada033400080bb02e605ec69b8de1011605740aa81591a26326c86489291a0e4ba4202800b0abd022e6b6805b1aae02ec0b98d37025a05ec6f0805f019a0004050815702b6344c64d808b0dce376c1dc81410a6502866b6805b1aae02ec0b98d37025a05ec6f0805f019a00047ff86c30d66028413581531bb6344c35388ef1bb211241d78d4a814335b402d8d57017605ec6f081731a6e04b46ef8fff0d8a3ad43618f0100be033464d816f01164b3c86990b5014e02846ed84051baa0f3c1dc8dd908ba32f205dc05b1aae02ec0aa83488177016c6ab80bb1a6e05d46f0805f1ada344c08086c51d6a0d24066815d02b2377c64d808b216a24a46ea8405041902ee05d8115031a35b4096805f00b6355c066818f0d8a3ad41a48155028205740ac8d130a6a377c64d91191bb50286000815702a621546ef8c9b1baa022c85a405f80b6355c6b680cd1bba075c09a805f1bc205d469b80a10892055c0d78d12825f03bc8b740a180b6355c6b681d702b6326c045805f1bc205ec6e981751a6e12c46ee8135019a00040ab815d1a26373c077843d125e471c6dd824d055a13dc6cf87450ab1017e6b68ddd026a016c6ab81d71ffe1b0c780805f171a144202fcd6d1bba04d47ff86c70e5a1b1475a86c31e02016c6ab81d7097a03340008ddb02b6326c04580a7014a211486985b10426176c20281511bb20e841d69279089211341c88d37029a0adc45f405b9ada016c69b812d028602ec0c3805f019a00040508339031e13dc361849f0d7a2172050c05b1a6e35b409680cd0892301202dc05f025e35b460f80f500b604d46ee82d5028a263202dc05f0302378409780f5183e3a440d9816302c2326c7f582b3131a13ac02d8c53014106ce0978e91011e35b402f81811bc21b9c6ed813700a6050c00780011bbe41747ff86c518363ad42028dd9075a021c23e80e704c626cc64d405f825e017c0a180bb183e374c0c5818504ae36ec16480f5057504be6b680cd1a2629b46898d6d0262306c6b68d13019a4bac02f85db1a2635b404c81310286472c0d98d3701e2023c05d86c30d8a1af475a8147093e04bc192818b09b609f44b88ddb215a377494081330136394c64d87390632468c83a427d8002119c27b8f43056e2164940412f811e344c07886c30d7a051c1e1805f042e1b1475a85db036634dc6b680011ba606046f0812f080a12846ed8dd91bbe342464d831920ea16c43a8900e8367344c2398d13020335b406692ea80bf35b43c3805f1a6e)) (q (ReplayFast.packedGroup 6 0x3cd442982a11066137c970883682ab1264283412180ae014426d89691096189c41740d781ae048419c88e5231a22aa090c1212182048406b8853066a054402b86c1066223420a8c051003a015c02a8dc307fe3712090c0d70672188c47040d782420c9406b8017105e19ac3bb8ebf032a135c2678811150220da00bc5b51f1a055478c8071004e0dd4011806d0226014400e805700aa011c029801701a20ffc3ce8d451b8638446d6812b01de0e7c0f8868f088a111c712867d1c51005e0a8801682ab3e3401280271cca3ce419184d72315005e013807106ea3c6470a80171b5d0546036806f01360be200bc0571c46014400e805500de01c42b78e3502aa005a06bc12101ae05420aac3ff0a4e371206bc0d702aa237431588b882ab188c31288bc81af04840aa80d711b9055680d812102aa232419881bd100105562d983251da21dec3a581210c463b843e283450662182c7c18806828b42747da87888243015c02a80510d8204844b48843149a157424841218cca05147518043024213c46618151114e199409084f11d8618b442d4151909e18b44174121808613dc2668120828b015c3608325028a1ddc75f815102aa229c2da8ee9032a3e3411a84bd099e058c40891fb1031058e72f84ba82ab05448c6884f0542054402b86c1231a221c41488cd064a05143bd874b004e01c4775853d0c16058c265815506e225ea0b1c5d711363c6c438415180ae1b0419281450eee3afc3bc872500da01ac013806f00e204cc0a88163097a18ac1b8851b1cd647ec41f41638542015c36080270a1211e48d7851b02c605940bb8837098620420bbc4c90c5a215a0b2c895098620820b1c05702c5054615080570d82009c03884cb06e2146c0a881638c5638a443e8eb3115d0546013807106e2015c3608325028a1de4392877b0e9601540a8853d0c1605544bd82d9104220444098dc1088213220aac06b00420a5c05c415182a21314433882f103a215a0a8c2d910423bac40841459dde3b4442141338c5a068a090c14d0cae01b40358025004e01c42db8f5f078e3d6c1f886130b5e0dd488a83cb10ee05aa08dc14d245d045e3fc911d0f65045602a8051242102660a680988213227c19587b28143028443a410591be15ea080c3171fdd035e311862710e102ee25a88e48157130442b40a786fe2332050c1bd0fe9026e02b80550bba458204cc331245d02268ff85df25ae0144037828f066e088203ec16d249605ba034cfad02ee059a033c0e701710186557876f139a1bbc804405f81ea049c8aa8144803b00740348ce8803b331c183805719e6015466b8053197e0094037812d0112017c66681c51e320894289801d18fe13cc9198cb902de01f4678834d00c207d40f98fe119fa00041e783d919ea019c11184ff19ed018602b8cf319e20e5c1128053197e04b400487911fe20f6467a8061207501f602b8cf300aa335c004851919fa07d41ce8791079e026200ec08900be33340378025038a015466b80b7046e00040f980d900fa014c65f812d00ae33cc0048039013200746784099804e01c41b8405f8112014c65f812d00ae33cc02a8cd700da01bc01d81f1013233c404d92331972201402f82250d5e041435b8cf48137015466b808900a632fc63f822d100a01f204cc05519ae07c401d8053197e04b402b8cf300120e5c04c8c7f09e608b43c88689100a0f7475a8cb919f241d40ab8cc08133026465c80892465026602a8cd703e200ec0298cbf025a015c679806d00d601bc038880500be08943578b510d6e0f3c04d8cf48113015c679805519ae014c65f806d00d601bc03880991972022427980d9166600040538ccd100a089408280a116a1026e1f5809a814f015c6798053197e01b4010806f046e266408280a1879e0fac678809b8d0e33e2044c2ab00a632fc04c8cb902161abc381869b0d5600e4096830700ae33cc02a8cd700da01ac013806f00e200246818cfd0136333415880890d123f14678834d0142144c7c3836706ca01841e78cf516a20f6463f40a180aa335c0f9800100ae33cc012806f038e3e6c1128c7f01ae019c8ab864f19ed022602b8cf3004e0e5c044409b8556014c65f80991972042c35786d5007204b402b8cf300aa335c036806f001207c40cd8b79036e1adc3a98c7f0a2633d41cb913919e102661558053197e04b402b8cf300aa335c0138071057a333404c809b18fe08b45bc878f0da60e5c34c8cf121fa02aa04dc09900aa335c15e8ccd03e200ec0298cbf025a015c679802700122f9c67a8873117633c204cc4f301b2054c0008345245d01a6663805519ae014c65f8341068e33bc034800081133f14678407da46632e2033c3bb03de07cc0f88001199a03a401f8cbf089e019c222844319e233e41f28f9c80cf0eec074803f1f6e32fa030c445088e33dc67c81410c9e13fc8af405f855a042a02dc04d0d15006e88e80c0801f0f5c365400b8d761acc39186c300c249e2000c0011ada016c670800b1a6e003c6ee805f1936034c0338ddb0036355c0bc81d71bc2113403e884107ca070c6ea407d801e37740058d3700b6338400d8d5702f237842268d6d00be326c06982671bb1006e02d8ce100ce376c6b6805f1936034c00d8eb5001e37740058d37025a00040798319079e21046ec8efd2149019e02f801b1d6a) (ReplayFast.packedGroup 6 0x9c012805700de495c3bb80211d7e026c74c84e90ff206f444b406f808e006c012866509d23b140844057808e0074012802700ae1b04172806f0cda00861df80250bae0064013801b002e102c3bd87770e2e3afc2038e9909d20082037c02500361ea427487b30652130c8fc40478036005c00e841f0032009c012840b00ae011c360843f064a01bc3d787ad0f7a175c92b83bf06fe404a037c0570d82006c00b841f004a006401385d90cde1dec3bb87171d7e01bc04c882105ca0cb43f740998032009c00b840b077e3a6420392e1004101be013881125c23a6441b4047808e0c9421f40478036005c00e841f004a006401386231096209492b87771d7e3a649708896803b01c400b806b085a011c3e083cf0032006c02b805300de007427e80991b120004050829d044a02dc682882a803b01c400b806b085a011c42387c1004a17641e78019004e01ac02b805100a601bc388801d013236446a78e2b0eee0004096840321f60a7405b84dc808f0094013801b002e102c02b805100a6172c2d184970ef61c1c2f985ef03f6007406780990f5e1e0402384fd1b22353c7159173025a281436440478032015c02380531b1202847b7837d140d028609681351a910266028801d0032009c00d801700ae015402989f704a2372c6e184fd089e371a020c0bd0035006600d80bd0032006c04c883309d221e401280411d85026600c8027004a498c21f8143066a22143d840278032009426d802709be498c0a1843f06620cd43fb911d0f61009e26d802500a2014c0538187087e050c1988335022d006e01187fd003221ec012801b111e19940288053065215e40a18e4880470b941f4401b802e0fa401388a5003221ec012809902361ff419a8600803302ac00d805700a6008c2378025002e01447d7801903da02ea00dc05700a6008c23780250cca005c02880ab1f5e13fc06881ed030e10fc0a18335022e006c26080a110d9034691d80ab80a6008c012805103da061c21f87fd02860cd488e87b68047005c035807109da10c4276883b004a034427680230156229c0a184db02f6045406b832b0f6d035e0128ed10eee392c08a802506020c1474b82111da61e12011c4ed004503460288053030a0c9427680ab09e2330c447883b23f2009205dc80b037a2372055c0171d460c6c7748432814f136c970409180ae0a843608089110d009e035805700e2009a044c0a7109d010643c80ab110d006e012805100a600746c78e371a9a0334270812d03221b0c780801b224900660358018804f1b042184025804a01042b99253004d01b626184c11025009e96b801700d601bc0388571085a022401392710539009e269806d004e01bc03880b7062e05bc83f82f91ef60af41ba91ec811301c400b806b085a13bc269850300de0cfc53e831306720d22020c025017a02ea012c01700d601c4455843121820fa2011c42b002d008644a837f106d005e0208017012223640118021004a009c96985d7011102f6036806b00460c6c26a8ead1d463d7437f409181a21734044c16502a2010404484db00a2007402b8f41166604b40c786c31e021acc06b815506620cd40828345000209448a080bd0f9a02443b14105a142203444287a881af0b0c13a90a681a30104028801d00a6214c2e580d1245e050c06b87f105b61f4c17286291095035e19487631a7e35e410c812d19b9034619887f1037a212c46f884f0c5e0bbc3e9408980d6015c010805100a625a4429843f116e0cc419a81430cfd010602080891075010600b804100ae014400e833902a9022619c878305ae0482020c0890c460102044c0d1064a02243e282d70f6d02261938325243e022419282d705ca1ff2020c0d10082058c06b92d702ee1f243de85c9020905de2e78105109d058e02080d125ae008c0108025004e01bc038864b0ae21ebc96992d702c6150c4214163864a0154028801e8083034402080d70b9a04143e488dd064e0b944054105820a015402888df1d4648ac18d87c5104a225c436823f042e169417d8e9e820b01ac0378f930539035e08288d48083035c02088d5063e21a431a87e480834b5c0b1806f00e2192c2b8804082c7192c4668f5d0676219a06bc06f25ae01c4325857101a201ac14e80d700821ef43cc827b0001035e19288d506360d22020c05700a2150c020801c81a30c9496b805700de01c4463929b0c8218dc2b88e3d01a22354466884f110e23742a18f2e81a30c9494d86370c82188c044c121155d005e06b801701a2058c3c6864301121fc419387ae82c7214c19581150f5d034600b80d70bd6015c013805100e200747018e010732034468b817d079e05dc1b88dfe81a3058c15580d71c06015c700839900a2007406880531a7e005c2f5810b0d5e1c8420b416381ae380c0b180172466345c02b8e010732014400e80d10bd63be40298d3f0d5a18bc085417d81a2105438d871d1e023ad47d291171aba054c651417787ae0f6470381611945058e00b9165109d005e0a88051003a015c06b815504ae058c08a87c911be005a0b2c051003a015c029816482c7035c0b14165a51e35120b1c15100a2007402b815504ae25a426d811502361ecc909922f07861e140a184ab0e7a23d418141559c060ffc700412180da01c4277815481af015c02880d709b625a4090883b09b6)))) (q (q (q (ReplayFast.packedGroup 6 0x5c46f58ce9019a10042028df11bde3d0c1d683911ffe37b43618f0101e232ac27f8df9227e00340b790a701ce36f40ee81fe81e3046c2818045023a0a940354093823e35dc0458d15007e37ec6ad80f1025e04dc743816b09fe47cc0b384d31e86024c6f7840519d104be08f803f1bf637c428383fd1bde40d41728aee823f022c68a8d77007e37ec08f812f1ab6059c0b580f1028a37c406d83fd08023a1c6f78ce91e86037c8f988b103fd051668a8137123631ec74383b923e504be08f803f1bf605cc07e8171029a33a43aa8401067e3b3c6f8807b024d047e092811f1aee022c68a8131007200fc6fd81a30c4e2abc0a2845f025e37bc67483fd1be204dc07187fb187a06440f780990d9228146fe41458c7634546fa91f3088637e40a285311eb23a2a0a2cdfb1bde11b41fe8437212637c209bcc3101b2034c0668dcf194233a40498c0707c60fb40d6409b81b60512045c13701ea35dc01f8dfb18623a440bf8df503e2331408d83e90c7619440d384651bde0ff40458df10192026a0f8c03f024a0b7c1f485070a0601142138425141505fe7488137007e37ec618817f1bde0ff42028df119d21fec16e805e82ff117c81a90cd15de0d5c11c4145826a0e942e1412f807e37ec2028aef1bdd027e1e79144811f0ebc326824905a6080a01fc09f1aee00fc6f781750302356c6f5808f02fe33a409781311a2a331474882df206904be47c82571b7a0b3c577408f9aee027c0ba8d5b030237ac0978df5026a06443618f0102fe33a404788f91012429c1268dcf1b7a082c167901d14d500fe01f81751ab6051468a8d77026200e409d809f025e064436186c91e0242b48758df11bfa3c2c35b8d0303f633a40f78dbd1b9e238c12f82cf2291051604f8c3101ea0604662817f1bd60b046748a6b1d2212a46de82ab057a37b412b90eb1b4a37f428a8144807f027c6bb8df5026a00fc0c08cc502ea05fc6f58d5b19d223e412b81ed859e36f201fcd77025e34540ba8d5b01e2060474391f31aee04bc6fa813502ea356c0c886c31e0237ac0bf8ce91e1620246f8803f1b9d06d62f58044813f35dc097809e833736941238e90825f03340bf8ce8813f116c6fa84671bde0e6c6bb844900b1024e04980df013e031a045c39b011504a60228502813f04a47d685b9075637bc04f8001012608f46d281f701be209c1b9812f1bd904a67d6821b013e000406f8c310486066c6f681291bfa396c0fd83ab06e637bc097cdf51aee036409a80648253027c00083bb04122cdc6bb812901b206443628141027a04e43558d1523e604bc69d419b8766209c72d81b50a3242c204fcfad044a024c06f89991b4a301c479824d0512097c6fe8827075636f46f68def0336027c7da8ff8839703640668dcf19d20ddc0668ce9012603646e780db1be2032461883e307da072a0efcf431bdd076e1cd83a11bde0d3c6f641d983b2058c2628afa83b312fc2618ac283af452c8dd8cc4839f0b7c74841cb835a031a07bc0f702d9071e1608c3283874b7424a403f84160ecc074803e83730ee47df41b381b60ff400241b18786287a0d7c6270c5218944ca40cb8aba032a0cfc35b14dd041e10e81b88207041c0818166831f041c0894187831e28b41798186831f237c15f8a2e82ef0bf40bb41878c4628ba0bbca2f02ee188c5164177834628ac1508a2102ee28a486082e51462274c50c832924ae0cb43bd89450e96073a0bbca2b030e26040bb86291459061e5158177030e28c431f8edd0345061e51682db076d05f6305850905360a6401341778d0a28bc36090e70a360a2a0b2c8fb037a24420b1c16302aa0c4c0b24163863605560d18155154a0e3c0b18573154d058e0aa816302ca0bbc63c415582aa237c890921715462a74550854920ba26447ae8907044a0aac18481b10de905560d184d502aa2a9c0bb816318f105de0848aa482ab0554805907f012a01fa0b1caa505b6058a0b2caa502c718bc4c84155a4a62a820a8c3090ca9048608391e6802f005c268411b802e1082062c0170189045e00b821e81f3005c07c4115802e0ad2022c017008901fe00b807e8213005c0ef4073802e01ca082c017091903ee00b923081af005c21140d1802e03ea067c017083902f600b8c888177005c72740ab802e34ba053c0170f35026e00b859a8133005c3f54091802e447a044c0170fc5021e00b87de80eb005c3ed4071802e1f52037c017083501b600b84b680d7005c3e84057802e1cfa02ac01700e9014e00b875680a3005c14a4047802e1efa020c01705d1009e00b8618804b005c3dc4021802e39ea00ec017010d006e00b859e8033169c12c4017803200940208027002e102c02a805100360cd41368279050e1e842e58666803700640208335022a2354316886880330104012801d0f92253c020802111aa01c400b806b085a006442780250656495c3bb8ebf0ef21c943bd82170e2e010442780250032009c00d80170816014402986f711360f0c25584072402050c04488bd030a0cc47a380ba80430064020884f004a0cac92b877b0e2e009c00d80170816107c41483bf080e0244044809b01750076023801b002e007420f8025004e00843d788110bb20cac274866f1d5620da010c0470036005c00e841f004a00843d684e910320cac03691f88043006c023801d0032) (ReplayFast.packedGroup 6 0x436c2248499025a0644364804b186237f41d38030802335dc02a80051a76004422490db1ab6003e0a9800e8023000c00684fd1be213e46fc83d7073e35dc02a813f000a34ec096800f03221b2c34686c50d9207bc3668721007e02b46f7834d07fe0d94674854d0125003e001800d09fa37c427c8df91aee0154650816d000a34ec09681910d8a3ad488c817919d1003609f80051a7635dc096800d02ae05846ad8ca101a64c3c0c884490d8a21540dc8eb51bda1ac46f8400d83464ba409f8003000a34ec6bb812d009630c46fc800d1be2036c0078455092a21541ca83af077a37b46f78dfd007a0d341eb80131b4a07e479d91da801f068c9748c31029e19340d3400d83464ba409f800318620ee424a81c308aa053c0d340039aee37ec0018011001a37e432f800f089226b413183cf00aa001469d812d0322436c08c8d5b02a63282007c00d1bf204fc0028d3b025a125442a8395075e0ee46f68def1be20ff4007400d800a34ec09681571ab6058465080d3261e06442b684490d9200346f740038022000c2248dfb000a34ec2288def1aee04b402a81910d920036006803f827e001469d804b18622dcc8758dfd006307246d28013829e3faa006d0eb1bfa0e8c1d38ded0df237c2001c0051a7635dc096805503221b1475a86c30d66004409f8c3121b630cc82c8d5b01da000c006801302ae054c6fc8505194242d408c8ded079e46bc08983fb08760aac25483cf21ce37bc8958e650a2646bc01986c50da21b1c0028477090e19140ec80311f9606dc6fe90f71b4900c616081ef03a607a46de4011800a34ec6bb852d0022046c02a81c6802300142968df51aee001469d812d0136002c6f8807915da00346ad815702a637e4650879301a61b1408c80591d6a0f3c1ee83a903b602946f68dfd2156088c27540058022001466280f5006207c47484005807e34546bb80311bea04d4002808b008233a47ff86a11d0d01066bb80051a2a00fc5e181711ab500fe02a8d76806300140088d77006233146558d15181e356a018c13b002200c424c803102760014008803f075e0ee46f881a300ca4932018c0050062123c0d14031802235dc61882cf0c9e010416f8dbd1bfa03240478e91009a07d46f78d15073a320a002c011011635dc0028df5027600c41f48713116212540ff8395076a0ee41de8def1bda37c46fe804f007a036c0298cab024e017c6ad802f062a306c0fd81f519d2373c0f28dbc806300146fa801121d600146fa8d7700aa00c457790351bfa0b7c7488d15007204c40c886c700b60d3c6f683a30089016e00890cc806335dc02a80051bea04ec008808b007e37bc027805b1be214141cc8065198a32ac093805f1a2a356c01881910d9600e460d86c30d920f3c7b78ce90e121c848d781ef082e37b41a683d9070632842a38093966e0ef46fe40659bde0e640278d7700aa04ec008808b00ca12648b683bd1bda37f401e834d01263dbc0988d15059e03d46de81d709a605847f585271942148468d83d91491024e0fa81ec80cb35dc02a801121d6014e6bb82df1d223454098819100a61b1a02dcd7700aa00146fa813b002213fc8a880651bfa0e7402d813100be073c68a4065802243aa02dc0051bea00446bb81910d8e016c6628cab02d5016e09d801122a243ac029cdfd05be3a4468a8039008b016c0f640058022022c6bb803f1bf611e409a80530a0e046c2818045026e109c21280f1023a06441c8801d0d9237bc0f7839b08960012029cd77026a11e4008808b007e37ec31383e9007634548f984431bf23d0c6f7839b08961a5c394872f0e121c841c383810696424c0298df08077073c6624011986200ec0088def08d611940328093017e47ca049c093034501960088def08ca11ac6bb803b1bea11240458c3100ca0f3c04c8df107ce0f940b6816f01fa069a04cc13501b611fc313848080cb00448738dee802335dc01d8df5026a1124045839b24f21ca439587091d6a09841c08ded069600440328df107660dc46bb83cf07ce19dc65040658892022c01d8df5073635dc09a803f1bf649e43948709070e0e041a582611bda1cbc390805381b606cc20b84130a8e0f3c8d38dfc8077014c01d405581a6072c6504053824a017a01dc0930346189c557848b011635dc0608df1019a356c60d8ce901c600ec06c80551b9d00ee0608df10276022c6bb80cd0126117c6f7846108ae00ec0d186271ab6306c67487fb03de038c557804f00a63dbc0328df9073a37b46fe83e50132259a066c0c11be2022c6bb817119d203340298df902ae056c3be8d148183112422f811f1bdd00ee61880390076066c68a40939aee030468a8131007e024c283845f1bde37c4224811f8732022c6bb8ea70d961b0c1e78709222643746f6834b235d0306049803f0a0e115c2308c31017f03d40d34093807e024c092811a812735dc09b84ff1bf2014e09d845f1bde1124092805300bf04ec6bb8c310262017c68a4053811635dc01f8dfb03221b0c3648f010d2613942508d5b02e605c46f58ce9017e03041ce82531bfa014c6e7408b807e37ec045811f012604bc0a2845f09fe37bc2028ce902e205aa0a2cd77025e04dc04580930892047c01f8df50236140c02286491dbe109480b8ded23e60e8448b4093823e35dc0458d15026200fc6fd809302e6)) (q (ReplayFast.packedGroup 6 0xce400a8aae808b011403041eb86720372092c2090c5a2a5206ed271002902a606e8162802b1e0c27786751d9e41fc16b874504fa15ec094812508f213fc42c8435015207ac00a89dc83d702a40ea81eb0c4e298a0f5c96903d60a02054c627157d005625e861320fe27cc00a91bf01510a066e58dc307fa3712092c1290a0a0a040928c9c850309dc89a81890052455213ec783012a13bc09440078b12161c2c28fc9000e2c8213cc0ff20763d2c290427581664822138c01321a109b607c8ee084d70a4c66742698c5a058a073c0e70772006a02ac5eb00a903ee9518a3d098a058a079c0fb052e1f1a00ec3bd02820072058c02b005e02c2036c4e900d9033e06780f28127033c049400f819e003a008c0cf0021027e067809e81ab033c06a4267819e0f32132c0cf1349037606780dc84c7033c4e74261819e1d9212cc0cf19910946067859c849b033c3854247819e2a3a122c0cf16a5090e067830e8483033c1a1423f819e323a11ec0cf131508e606788f080c7033c0314237819e336a11ac0cf1909048e06781228467033c445422d819e253a115c0cf22a508a60678262844f033c7904223819e269a110c0cf13e9087e0678938843b033c539421b819e263a10cc0cf164d08460678930841b033c52b420b819e2a32104c0cf15cd080e0678b1683ff033c57841f5819e2c020f9c0cf15b107c606789c883db033c56841e9819e25620f3c0cf1401079606789b083c3033c58941df819e2c6a0eec0cf15b9076e0678b3083b3033c50941d7819e25ca0e9c0cf167507460678a44839f033c53f41cb819e25920e4c0cf15c9071e0678a0e8387033c52d41b7819e29ea0d9c0cf13a106be06789a2835b033c4d441a9819e23da0d3c0cf1385067606784d88337033c50e4199819e275a0cac0cf130d06460678918831b033c492417f819e26ea0bec0cf159905ce06789ee82ab033c55d4153819e2b220a7c0cf1335051e0678912828b033c53341378cae063a09ac20114f904be067806300c104ae06788fd0c5a23ea092c13b0319047e09d8226823b084c37183d3045d046619486f122d104362e89220820f29c43138a5c815318dc05441058bae0412066c4e1019901960c4818b1d220aba02dc06500b5041610a80fd878639143bb925881eb0cbc3ba40f3a5622ce2078c95f14c903b60a591ac817746ac2e280b700de041c05d40e38b22079c84b824481b718e429c40d782624a12069c1bd0191033e46f8e6307d103368f2877b1ddd032e243811a81930324504862d13d1032673189fe81870c2400140c1890e015205fc07f0a1102b617682eb0039029e0fd81f31b9901ee2f5807a814b13042618186813f26243178a66813713142618162812304f48d8408d8b6e0ed41de88a8804b0a64009813f004a029c1da83bd0122055c0b0863d0136124c758809f09b249f404681e0813f16dc1fa409b8122055c08a84f9054d02460ca813f004a0ef41da8299014e0a6c009863d011e024428284ef0332185c0a991b105b625ec04d409d96060552007c09d001e12fc049409d898613140aa409b8eca026631681868127273c187409180260fa2047d19d0121023609f82db066246c465b405f80be109c212801a811712f403cc2a105ee0bd403c806b21d6017a03cc2f700d605f2032d18d021213e479a84ff097a11e402182a100ca132c03c8b0515a2296c5758e5f0c621cdc595872520362a442648b3480f30a8402184bd09fe042403284cb011601e40099292811711e40458163030e397c39b872508a60dec3608ac3002a299a045c47900264a4c305853d0aae2c7c2948631150901e654b863115c1019603281090542132c4d34065821213e479a82a115d6132c76a8b0480bf142402dc2e500fd0016002814f09510166399876d0cb215d42bb8ec080ab13b409440538c6e1942023c9431c2e0e5c71240458616000a009d0c100250106027804d1b8500fe06c8000807706bc44140378cca09c2018c0cb0bf9009e021901e80270b9414c829b002600c4013807f008d00c61778347052e237c478800280270bdc1a2834700620b942bf8299051e0a5c46f806b014e17fc2fd80cf013a08ac01b8013193900de068815700760612018c299053618ec08282f701ad004e0b38cdb02dd00460618b30801f03740aa400d816e090441c91ed07660142002c13f22d9000e0028d3b00063454077812b1aee0154086400b8052044a001c003000a34ec6bb812d009600346fa800f1ab6002c02a90db21420644224844f05821b143648def002e3ad43668df90a123d0c1d68ded074211043b99095194207bc0738020801735dc00184db001a003c6ad800b1bf20584650808d01a600dc00580051a7603cc6fa812d0096068c7839171261e42840c8847b00221b0c7b78ded0d7a0f541ae81470cf6129410a81d103520672005c0051a7637d409681a3088237b4008800b15d900466fa80051a76112422781de801f000c6bb800f02ae37e40a9865f1942034c0028d3b025a06440a681790d8a098c04f8ce8801f055c6bb8055001a37d400180051a7604b46fc850902f233a40c886c50d8e3ad439681531942445c1e783dd1bda0ecc87383711bde076c234400d9aee01540028d3b001e356c86d844921d635dc09f800d000613f46f880111bda0ed402a80051a76) (ReplayFast.packedGroup 6 0xcc058406d891e02ac03e402f85c6096a015c4e9004f48ec0138075005600bc94e91351e1900be013814d24a9009e32b8027099605348df86130a0a140c09d83b9023e45441738070804f009c32b84cb237e14043098089023d009e265806d005600bc89a898d004d07560f583e883a70c3448840118bce08240e9801103b2075c75481d522c5082610485e701ca168c754877b04d218b456089570c5e085c2ea8061030e3aa43bd86e515821d044ab893300ae41820f9c2d9013612fc0f94295813612fc054425d802603ca12cc25903ad06ee311825c81ab358406a8000810f06ec04340fb81f607d410684bf02f909ee0a6819c809b01340258d3284a3233c079412b84822aba06ac29f01e5030e1a28001052a0cc419a8339064a030c06a82ef04a103562e5858d025606f417780d481870a54198827b02560cd40de82ef01850a5619c82ef066a0d1400080c30c4e2452149d22903cd0a3e09581bd042107f60c7816880bf07f4773401f80be007a009c013003d096e12d801e800f001c00f417582ea007a13ac275003d03a6074801e8197032c00f426d84da007a02dc05b003d022e045801e80f301e400f408d811a007a060c0c1003d0a364c1801e8087010c00f428b9db6007a0f1c1e3003d023e047801e81f303e400f42799892007a018c031003d09ce4bb801e84e309c400f426b96ca007a11ec5eb0479095e587801e849f206c00f424b84e6007a11ad2f1003d08be769801e841f3b7c00f42038526007a0f8d213003d07262a8801e80d701ac00f41c78afe007a0cdc561003d05de2f0801e82a716dc00f41378b66007a094c5eb0bd1048e20f801e822b109c00f410b884a007a079c60b003d03762f68e2281ab005447440cf827a04da006c317001902361dc808c8197004c78840c789da032a060c01324910076107801c814b195c114408f8026092a03fc27917e9007e03f8a6301aa023c06380cf09c20f0c03f801f121e0c5c923895506560304549925723f21ddc0528ebf01b903060f5807f018213b470483310519037618b80c7204e46d206ac08f01aa01fc549801f09da032c7b840cf83d6033a06ac01f011e01fc0f58acb042a0c340858623076227aa067c07f1595031e06780c7058201fc04781eb0519033e177828b003d031e03f816300fe27ac044808f80fe068a044c331004e13a40a6818901120b6c1654089829a0c5c668826a80a70ce4029407f8c5a007e101801f09da007c06a84870251009e274807e803f007c0e382db0529007e160801f019e15ec0a9863505de07c200fc1c90672007c06a4025845a19ba009c0250026009c1f44025802600941f4407f829a062a012c34705320094039807e804b022405f8025002e0d1c1a28141022a0a5c147927701ba3272012c115068e0a5c00987d9004a4942044c347011e0a5c147801305320b8c16d806b054a03cc0448177024612f43ec92510a120096063802482ef0a64171806b0112023c15282db00260d8c11141238246000c31181a4824717ac33687771d7e048c0cd829d0359048e0bb812304ae051a0cdd1fb1502066a079c34705b60a5c147801301e6087c31481d681e710e400140dd9f5a05c411a82db050901fe03f806a811f004c04783e8818f0d1c14b8fad049d023e04783470532045403f806b0111023e00983e905420d1c14b828f0536031c07987d901061094284822f004a0ed404740c7868e0d1406e8297051e0a6c1538fad018e052c0b3823305b6331400b9276854f0d1406e8297054e04e411982db002e3272153c34501ba0a5c1479277002e0b6c11942a5868e0d14147920a85430d1c00141b1878206c203fc29705c604f403f429d8c6a058a12bc1e905fe0512129c63502f9091e12381b2849f05e40b6408f8c7a023c7d691f502d908be14c829b0039069611781a4846b33140b3422f861201820d2c23500c1038e16381a480a70374177801f053a0774317899e803f03743a2801f0266078200fc2a1053a18dc33985c71f02136c94d8f170e8a03741528203039e02541bf801f1c02014c29e8eeb0e8e1d343a48ebf0e321d7c28f818d01c617c42fa8577081e102412b8dc3218e129c1678d8503fe0b046a290a10955038e2c0824f04a6370c6798c0701c5007e14e8f1701ba080c31b86730b024a6c3a2909f07260e447ea8033045e3fec4a8853f003d0a9606e8132854318dc94d80dd0266072a14ec4f51f01045e08b8cb4852b07c431a8152851718bc7be428983220c2c476428183220c240d7427d919e2b8c2238d0a84df01bc2f1426b89961bdc7bb405f8c9e017a03fcedf00fe1f6212dd213062e09aa117c56306d63962112c26f048505d60358ee0823b33647a18ec880b3137c02c410b86524b2c77b40e98026146c7929293076a109c00d40cb85ca032a061c015042218b44888015802a0474061827b12ea075c4a689408187030c1a28000818708941178015023a179c00180c300c20bac17685eb00022124334896311c603a46bc8e03230a328c67782bd0d52345c0b3838d021638240ba8d3e8187030c117c11d002a0c1c2f3827d0b96163491481d8841318b44f6411d841209f42e7827b0b4e0b6c0308309050208bc1958851201e19543ad86f3023a17cc372910b04b50a0642886e084fb005407281d28413075c3168956802b))) (q (q (ReplayFast.packedGroup 6 0x18c40d1401b826625440118053003609041778aae8037014c0ef80230036172c019805303be08e40c3403380a6008c0f381df0036172c2df81cf006a050c585824d0ef600cc18b8f72806b014c01181e70036077c585877b062e172c0e7803302da12f401a814d1d8607fa01ac7070cc6026411e85a507120efc0cf83de80671c1c33185bf014602dc04c823d06dd006e011805300360a34095401b80a6077c0e585d90ab6006c0ff8033006a1644117822701323c6c0d1403580a609c40954033803607940c6805303be072c1138150803704dc01181e707d209c4065858f03c2073c00d828d0395006e02981df065a4b440ee400985020c341444005800a05048758009000a43ac12e801b000a071c326814121d60ee40dc8073092a0004035808b05ce0bc410082071c7238646c78249040a013468683a3169e478a00dc64d000a05041da8495008603a48954009a2a20972002c14121d600140dc8009092632ec5b985a922da13e404c801b058200cc0ab815b032a0cc4446819308e21b0c36287091e023ad401a8d1f1952380c06b805f1a8e05c467a403588e21e8c5a0840d006a329c6528c87009e0d346418547070500d61ec8b8d1a3233c406b81711a8500ce0048493000a43ac0a081b919762dcc00d83310066337c6bc8d55068e0bec0014033801200140a08b73092643ac0dc8cbb09f2006c16d833103123fd40208e91168200cc00088cf014e00d2019c2db06620624748818b068e0a1404480f5180d006e2d4809909f205048b68a7d05560c4c00d8cc51956049c0b380290342266466f80d51d12233a00dc01b03120d1466f8b8f0002035449380d90ada037200dc15702b6006c6c38d471a3e11c40cb401b8822006c44e889107b203bc8e38c928037360468c81971a8500261728141000a06e487580090996042427c801b02a600cc1a280e1193900ce111892680130bbc17a864d028200140dc90eb1a960ed400483170066133405b85c50ad60e1408183f5205a0d6403f40338012050417a87130fd20b943268005012a43ac0ce8657049200cc13d8287068a0bbc06786571142062411d84ad095e025c07f80e301b604a2019c64d05ca00140ce865704920bbc0678009062e352c1da839502820bd438981b921d6337c4678b8f0692012c0198927095a01fc89d8335030601744c28001167e320a019c009062e0d24002864d05ca067432b824905de033c26d827b1e1a0cd460388a08013352c1da83950e260bbc17a82e50c9a050400281b921d600240ce8657019e092401988cf006e09ec7868189068201a201bcb8f01de012c66f813100722b8c0ce8657093e026411b84ad0d4603fc03f82a9017234ac59e82c507b2472434a81ab04fe3672019c3470906000a004cd4b076a0e540a082ef05ca193400281b9097a025487583cf099a00241c2818f049200cc1a381670286000c119803704ce172c39a403399be34ac4678b3d171e04c40258d05190609fc0004009899a056c0b0800919be233c351803f239218d45e1400985ca193404a834509ee22fc0c48c75023d00160198009011a0bbc17a8141003601bc28280b500fa2bd41f98347000a03ac0bc8168806700240a090eb09320ed401e82db1f0a012401981bd04560322019c009028212640e683b5007a01248758f8505b602dc01988ad0c620592019c03d05b600240a08499076a43ac7c2809500660c34049863104310126875814109320ed47c280950376090a01ec141001212640e680b70066018c0d24033828212641da915100120a840804009828200cc24c83b522a2124c04c809500120b6c189802b001e38c470c840d07a2041c4d0928b135d00260a0803309320ed48a88493072a2dcc65d90eb199e02644bd802b009238c46c78e191c7238a420681930d861c2456980091a16372412f8c068013026471884111c7238646c7897b001200f41a482311b6607e4641868d1a423a446a6404980c603ea01ec15f02b20d1c12886a319be342c571898519c500ce0a082e505ea0bbc01983b90ff6039c24a807d09fa0d0464e403380da0bbc17a82e50c9a02648758d0b014a141400d848f007a2b8c89591af006601242c28c5f0a3a0f6c0e280b31a5501267aa8c34807b43ac66f83dd07ae34ac06f8cf5007a317c1248205171e1fcc128403d87ae33d4024803d19be0d7c22388cf182204845c78c5b02ee304a052d0eb0346352c05283b5040a06ca036c2ef05ca193404a8345068e01b40cc82870ab6381c11480a5040a48fa080d0eb15c60fcc05a810121d6342c01e8cdf028202342f1801b16e612641ca800101ba036402781b7069206045c7812d1ede029c0fb81fb1b0636d20dbc00101b2057c0ac825119c61a8a00dc48f0035023687584930346352c1da83b9039a023405b82ef03320d1c0af827c8367323412841998472000a0cace1b19620f647194187852606320bbc12d23c505367af917d076602dc2668657029a00ac7ad861306a601ec02b81fc82a7014c0f6824305de18d40d940ab877e0f040db409981320744055809903d6070a029c05303a900be172802e827705dc172801305c60b84035850703c6093c13c40b180b601e2055c09901560664172820d0c520b6c0ca40ab858202ac17781950c6a061a055c66504c102260b38b7f02d501d60a983f680e3) (ReplayFast.packedGroup 6 0x2e002862d0036002400582db000e0bbc18984cb097a0d24192816323f203c2005c0090006006c00280f901e60b6c05f83bd05d600c4005862b0045002e313800505de0042003c01b000603e428282db001602fa002c01b0006001416d80f9017e001c282800b89da023a003c01b0006001416d82ef02a612f426582630c62007c006813704d9001600d80030002002c04c8153000a001c25e84cb00b606b402e813b01ea136c27d81a91cbe078c2d88215002a1ce2003c00f0002006c0048003000a017419782e305c205d40358137000e095c284400f8036000c03c40058002000c00d8153043e005c00981150216086c002800f035e495c3bb8ebf005602f40d6805d011649fa007c0030002006c10f80170026042c08a8005001d005e00180090002006c0a985d900160264265805b035a053c02e832b066231bc1a48041035d004e0048003003603cc28485050026000400d8003001602642d885ab035205fc058802f033629f2009c00109b6054c10f85d90026085c723866c802700040058099077e086a007c01b0002002c04c8153247606b40a792650435002e004801b000603042698123041e09ac01e801c8003000c00980008013000c00940018036000c000800f05c60b8403580f28003000c00d80b10006006c00780c1002603cc00481f100160064000801b09fa005c09c8c1102d2019c0148f8f024d0006001801b001e004c060800903e2002c00b80190036000c07984fd0216045404c823500023e3c0c28fad02d200840f7820704020a2c0269135005a43bc1f088c1008e2944050909a8033006c0158018803f00fc00f40198036000c1558013001e002400581790496005c0608099007200641518f69039200ea00cc0030012003c005817904960062005c0030036004c004800f01e6030404c82350556009c08d84ff026a0a2c005827700720a8c00cc62f04b1002e00d84ff00c90026001801b001e002401383250182026401c80348013006c001800f002603cc00b810b022a0304155817b003200240b68021027a080c00580668013000c00d802b066a003c26d83250182026418b862f02a602ac0048259045a16c401282131c8d006600d817b002e0c940b5862f0036000c18b800f018202640a98009093a0992007c62f05560064007404182ba395201ec003016a01d201ac62f003f054c05491f904c90066001801f0035003e031825300c100360a980d3043100261478152800b02f401f4003800600140a94003800a014c1778002800b006c015800502c6000c01582ef000a18b431a81ac800b006c01a8ec30006031c0078005007a127c11182ef03e60034004819102320064110403d806a0f0c24f8003018e003c111800505de172c90e928d1d761dec04c800d0c6a499c0d44035801e001400182ef0c6a086a007c62d000b172c0018005006a02643eb8ec5001e297201ac00305ca00142e5800305de00f40068034807b3b0c04f4035806a18bc4754035927a18bc4bc4005800a00661728002800b006c0028003018e4b2400c8221043a064419485a702090066002800325920bbc0b98145029e34b40a34015821a069a002c1e9028a00fc92c877b0786172c001821724020554002800f818e006a002c145007e49643bd8003047e18e42cc811d028e160400c4003800600d42e5801b005600f40fa800f000a075c195821701fa082a002c003007a0014108801b005607d401a85cb1eea082c04c84e11d7605f2002c03d002a006c0018215000a0764007802b03ea00d410583c3019a076c062873b0249001600d802b000600f40fa80350b962c2c3bd80050422082c1e19266800b00d400d8003007a2c2c3bb8ebf058200ac0fa804100c200148fd82648083000c01e8252801f006c001803d0b4a16842d380990432084402b800e807b00f40018627009100f631380030c520b6c0a74035807a000e3118002802318b401a400380820ccc0018125003600ac2e580110c5a0e3c3eb842f00b202640a191df03a5004612a801b0056172c00280550c5a2442001c00306260d8a001c045003600ac2e582db00aa000c008814b09da03b48ef80af114206d409f8485015a01440364055927a27b44fd89ab13bd0046488891d13562412001c01b09da015424482eb04de006c02a8485015a000c186848905b613b4015809900de01440369247016632440a4875d002201c43f3406d80da0d82037c91d1d8a2412036c0b31f5a030c0c540698056006a007c31709a602dc036400d816e12f40078081010a0014148800d038201a40898d3080d3171405b8317192a286c1fc400f816e0c5c25e800f01ee05ba007c0b7062e12f4007816f002601bc0028113010601ec2e280b700d101be05b8317000a12f4036ced7012205b2034c3c510720f24043400f8b8a02dc00284bd192a045c1b68076800b12f418e806d000a46ac034800d021e06fc05d400585de001418e809905b6003a036c005097a08a40348111057a0032034c0b71a6100e604d829500910016015831d097a26b4002803880a7014c67d401180a6004202fc053036101760298246809f014c141404b80a60892024c0530125003e029800e8087014c04e404180a6039201fc053048900f602982428073014c068403780a627c201ac053159d00ce029899c8047014c55e401b8036)) (q (ReplayFast.packedGroup 2 0xc0454001800e0004006898880170004003800d006500260038001025d001e004801b00060014177831305b60d2407c80f304e602fc00e8275000e132c2698099066a16b400585c7001e010c027805f009649d43168036801f006c002800709a60264265800d02c63b1400682db05de03c2006c62d0009) (ReplayFast.packedGroup 0 0x1a4002800b0002000c761400584d20012001c0090036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27653 : (runProg 6 (evenMask 217) (s27653,get4 s27653 0) p27653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h48 h58 h64 h78 h79 h92 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u28 := (R u92 Z1394 92)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have good : Claims4 f s27653 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4352,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u92 (R u68 Z1004 68) 92),(R Z5492 u48 48),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1986,Z6430,Z1986,Z1986⟩,⟨Z2904,(R (R Z7781 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z171 68),Z4608,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1203 u32 32),(R (R Z5737 u48 48) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2267 u48 48),(R Z6733 u80 80),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3327⟩,⟨⟨(R u65 Z428 65),(R Z5131 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u29 (R Z1470 u25 25) 29) u61 61),Z5835,(R (R u29 (R Z1470 u25 25) 29) u61 61),(R (R u29 (R Z1470 u25 25) 29) u61 61)⟩,⟨(R Z2502 u80 80),(R (R Z7052 u64 64) u128 128),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3635⟩,⟨⟨(R u79 Z750 79),(R Z5353 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1787,Z6130,Z1787,Z1787⟩,⟨(R u117 Z2737 117),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3906⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),(R Z5663 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2071,Z6538,Z2071,Z2071⟩,⟨(R (R u121 Z2945 121) u122 122),Z7821,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z225,(R Z4650 u48 48),Z225,Z225⟩,⟨(R u121 Z1270 121),(R Z5764 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2299,(R (R Z6847 u64 64) u128 128),Z2299,Z2299⟩,Z3382⟩,⟨⟨(R u79 Z531 79),(R Z5172 u48 48),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u78 Z1545 78),Z5856,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2610 u122 122),(R (R Z7169 u64 64) u128 128),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3692⟩,⟨⟨(R u65 Z843 65),Z5387,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),Z6210,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2754 53),Z7522,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z4184⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4534 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1123,(R Z5687 u48 48),Z1123,Z1123⟩,⟨Z2147,Z6622,Z2147,Z2147⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z306 u15 15),Z4692,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1341,(R Z5780 u106 106),Z1341,Z1341⟩,⟨Z2354,(R (R Z6931 u64 64) u128 128),Z2354,Z2354⟩,Z3446⟩,⟨⟨(R u92 (R u68 Z592 68) 92),Z5219,(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨(R u96 (R u92 Z1633 92) 96),Z5962,(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨Z2668,Z7268,Z2668,Z2668⟩,Z3750⟩,⟨⟨Z903,Z5409,Z903,Z903⟩,⟨(R u53 Z1879 53),Z6282,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),(R (R Z7611 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z4240⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4564 u48 48) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1163,(R (R (R Z5710 u48 48) u103 103) u106 106),Z1163,Z1163⟩,⟨Z2225,Z6674,Z2225,Z2225⟩,(R Z3208 u128 128)⟩,⟨⟨(R u68 Z366 68),Z4728,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u92 Z1425 92) 96),Z5805,(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨Z2415,(R (R Z6981 u64 64) u128 128),Z2415,Z2415⟩,Z3527⟩,⟨⟨(R u78 Z696 78),Z5290,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1729,Z6030,Z1729,Z1729⟩,⟨Z2705,(R (R Z7387 u64 64) u128 128),Z2705,Z2705⟩,Z3829⟩,⟨⟨Z958,(R Z5462 u103 103),Z958,Z958⟩,⟨Z1947,Z6362,Z1947,Z1947⟩,⟨(R u117 Z2836 117),(R (R Z7686 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4362,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),Z5497,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2003,(R (R Z6446 u64 64) u128 128),Z2003,Z2003⟩,⟨(R Z2909 u128 128),(R (R Z7795 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z175,Z4618,Z175,Z175⟩,⟨Z1212,(R Z5746 u103 103),Z1212,Z1212⟩,⟨Z2275,(R (R Z6763 u64 64) u128 128),Z2275,Z2275⟩,Z3351⟩,⟨⟨Z440,(R (R Z5150 u48 48) u106 106),Z440,Z440⟩,⟨(R u29 Z1505 29),(R Z5839 u48 48),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R (R Z7081 u64 64) u80 80) u128 128),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3642⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R Z5363 u103 103) u106 106),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1805,Z6150,Z1805,Z1805⟩,⟨(R u117 Z2741 117),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4508,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z5667 u106 106),Z1088,Z1088⟩,⟨(R Z2077 u103 103),Z6554,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u58 (R u57 Z2950 57) 58),(R (R Z7829 u64 64) u128 128),(R u58 (R u57 Z2950 57) 58),(R u58 (R u57 Z2950 57) 58)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4670 u48 48),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1282 u93 93),(R (R Z5768 u48 48) u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2320 u41 41) u61 61),(R (R Z6873 u64 64) u128 128),(R (R Z2320 u41 41) u61 61),(R (R Z2320 u41 41) u61 61)⟩,Z3412⟩,⟨⟨Z546,Z5181,Z546,Z546⟩,⟨(R u29 Z1566 29),Z5861,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2634 u49 49) u59 59),(R (R (R Z7201 u64 64) u80 80) u128 128),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,Z3725⟩,⟨⟨Z865,Z5395,Z865,Z865⟩,⟨(R u4 Z1838 4),Z6226,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),(R (R Z7538 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4196⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4542 u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1127,Z5693,Z1127,Z1127⟩,⟨Z2189,Z6634,Z2189,Z2189⟩,(R u121 Z3041 121)⟩,⟨⟨Z334,Z4700,Z334,Z334⟩,⟨(R u92 Z1370 92),(R Z5784 u106 106),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2376,Z6953,Z2376,Z2376⟩,Z3472⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5256,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5978,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2677,(R (R Z7286 u64 64) u128 128),Z2677,Z2677⟩,Z3787⟩,⟨⟨Z914,Z5413,Z914,Z914⟩,⟨(R u117 Z1907 117),(R Z6298 u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2807 53),(R (R Z7629 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4248⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4576 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1174,(R (R Z5716 u103 103) u106 106),Z1174,Z1174⟩,⟨Z2234,(R (R Z6688 u64 64) u128 128),Z2234,Z2234⟩,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u68 Z379 68),Z5070,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u92 Z1430 92),Z5815,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u79 Z2431 79),(R (R Z7000 u64 64) u128 128),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3550⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5298,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1738,Z6062,Z1738,Z1738⟩,⟨Z2713,(R Z7417 u80 80),Z2713,Z2713⟩,Z3866⟩,⟨⟨Z967,(R Z5467 u106 106),Z967,Z967⟩,⟨Z1964,Z6378,Z1964,Z1964⟩,⟨(R Z2857 u103 103),Z7737,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4472 u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,Z5505,Z1023,Z1023⟩,⟨Z2046,Z6470,Z2046,Z2046⟩,⟨(R u121 Z2936 121),(R (R Z7802 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z187 1),Z4626,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u96 Z1219 96),(R Z5752 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2287,(R Z6787 u80 80),Z2287,Z2287⟩,Z3357⟩,⟨⟨(R u78 Z478 78),(R Z5154 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1537 96),(R Z5843 u48 48),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7112,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3675⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5374 u106 106),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R Z1816 u103 103),(R (R Z6166 u64 64) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2745 117),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4518 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z5671 u106 106),Z1105,Z1105⟩,⟨(R Z2081 u103 103),(R (R Z6568 u64 64) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u58 (R u57 Z2954 57) 58),(R (R Z7839 u64 64) u128 128),(R u58 (R u57 Z2954 57) 58),(R u58 (R u57 Z2954 57) 58)⟩⟩,⟨⟨(R u78 Z263 78),Z4678,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u92 Z1316 92),(R (R Z5772 u48 48) u106 106),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2325,(R (R Z6882 u64 64) u128 128),Z2325,Z2325⟩,Z3420⟩,⟨⟨(R u4 Z557 4),Z5190,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5866,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2659,Z7221,Z2659,Z2659⟩,Z3732⟩,⟨⟨Z882,(R Z5401 u48 48),Z882,Z882⟩,⟨(R u68 Z1854 68),Z6238,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2763 53),Z7562,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4220⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4550 u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,Z5699,Z1135,Z1135⟩,⟨Z2207,(R (R Z6650 u64 64) u128 128),Z2207,Z2207⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u4 Z341 4),Z4708,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u92 Z1377 92),(R Z5788 u106 106),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2388,Z6965,Z2388,Z2388⟩,Z3489⟩,⟨⟨(R u79 Z640 79),(R Z5267 u103 103),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u65 Z1692 65),Z6002,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2693,(R (R Z7292 u64 64) u128 128),Z2693,Z2693⟩,Z3801⟩,⟨⟨Z919,Z5417,Z919,Z919⟩,⟨Z1925,(R Z6322 u80 80),Z1925,Z1925⟩,⟨(R u53 Z2817 53),Z7656,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4270 u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4584 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1178,(R Z5722 u103 103),Z1178,Z1178⟩,⟨Z2238,Z6702,Z2238,Z2238⟩,(R Z3258 u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z5081 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 Z1435 92),(R Z5821 u48 48),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨(R u79 Z2440 79),(R (R Z7015 u64 64) u128 128),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3591⟩,⟨⟨(R u79 Z742 79),Z5309,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1760 u106 106),(R (R Z6098 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2717,(R Z7447 u80 80),Z2717,Z2717⟩,Z3875⟩,⟨⟨(R u4 Z973 4),(R Z5472 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1971,Z6394,Z1971,Z1971⟩,⟨(R Z2881 u64 64),(R (R Z7758 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4328 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4484,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R (R Z5653 u103 103) u106 106),(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨(R Z2056 u48 48),Z6482,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2940 121),(R (R Z7814 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4642,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1226 96),(R Z5760 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2292 u106 106),Z6823,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3375⟩,⟨⟨(R Z515 u15 15),Z5163,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1541 96),(R Z5850 u48 48),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2602,(R (R Z7151 u64 64) u128 128),Z2602,Z2602⟩,Z3686⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5379 u106 106),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u4 Z1825 4),Z6178,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2750 117),Z7499,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z4172⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4526 u48 48) u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1116,Z5681,Z1116,Z1116⟩,⟨(R u121 Z2125 121),Z6586,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3027 121),(R (R Z7851 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z277,Z4684,Z277,Z277⟩,⟨(R u92 Z1325 92),(R Z5776 u106 106),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2346,(R (R Z6900 u64 64) u128 128),Z2346,Z2346⟩,Z3427⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z5206,(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5871,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2663,Z7253,Z2663,Z2663⟩,Z3738⟩,⟨⟨Z895,Z5405,Z895,Z895⟩,⟨(R u68 Z1862 68),Z6258,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2783 117),Z7574,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z4230⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4558 u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1151,Z5706,Z1151,Z1151⟩,⟨Z2220,Z6666,Z2220,Z2220⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u4 Z351 4),Z4720,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1393,Z5794,Z1393,Z1393⟩,⟨(R Z2395 u106 106),Z6972,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3498⟩,⟨⟨(R u78 Z686 78),(R Z5275 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1703 65),Z6018,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2699,Z7358,Z2699,Z2699⟩,Z3823⟩,⟨⟨Z940,(R (R Z5454 u103 103) u106 106),Z940,Z940⟩,⟨Z1937,(R Z6342 u80 80),Z1937,Z1937⟩,⟨(R u53 Z2821 53),(R (R Z7672 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4286 u48 48)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4592,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,(R Z5729 u103 103),Z1182,Z1182⟩,⟨Z2242,(R (R Z6712 u64 64) u128 128),Z2242,Z2242⟩,Z3263⟩,⟨⟨(R u65 Z421 65),Z5087,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1444 92),Z5829,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2481,(R (R Z7033 u64 64) u128 128),Z2481,Z2481⟩,Z3613⟩,⟨⟨(R u79 Z746 79),(R Z5317 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1764 u106 106),(R Z6110 u80 80),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2728 53),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3883⟩,⟨⟨(R u4 Z986 4),Z5483,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1975,Z6410,Z1975,Z1975⟩,⟨Z2892,(R (R Z7765 u64 64) u128 128),Z2892,Z2892⟩,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4354,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),(R Z5493 u48 48),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1990,Z6434,Z1990,Z1990⟩,⟨(R Z2906 u128 128),(R (R Z7786 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z172 68),Z4610,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1207 u32 32),(R Z5738 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2268 u48 48),Z6736,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3331⟩,⟨⟨(R u65 Z430 65),(R (R Z5138 u103 103) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u29 (R Z1472 u25 25) 29) u61 61),Z5836,(R (R u29 (R Z1472 u25 25) 29) u61 61),(R (R u29 (R Z1472 u25 25) 29) u61 61)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z7067 u64 64) u128 128),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3637⟩,⟨⟨(R u79 Z751 79),(R Z5356 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1788,Z6134,Z1788,Z1788⟩,⟨(R u117 Z2738 117),(R Z7472 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),(R Z5664 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2072,Z6542,Z2072,Z2072⟩,⟨(R u58 (R u57 Z2947 57) 58),(R (R Z7822 u64 64) u128 128),(R u58 (R u57 Z2947 57) 58),(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨Z228,(R Z4652 u48 48),Z228,Z228⟩,⟨(R u121 Z1271 121),(R Z5765 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2304,(R (R Z6855 u64 64) u128 128),Z2304,Z2304⟩,Z3384⟩,⟨⟨(R u79 Z532 79),(R Z5174 u48 48),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u78 Z1546 78),Z5858,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2611 u122 122),(R (R Z7172 u64 64) u128 128),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3696⟩,⟨⟨(R u65 Z845 65),Z5388,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1834 4),Z6214,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),Z7528,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z4186⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4536 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1124,(R Z5689 u48 48),Z1124,Z1124⟩,⟨Z2149,(R (R Z6626 u64 64) u128 128),Z2149,Z2149⟩,(R u121 Z3038 121)⟩,⟨⟨(R u79 Z315 79),Z4694,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1358,(R Z5781 u106 106),Z1358,Z1358⟩,⟨Z2356,(R Z6934 u80 80),Z2356,Z2356⟩,Z3469⟩,⟨⟨Z599,Z5220,Z599,Z599⟩,⟨(R u96 Z1634 96),Z5966,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2671,(R (R Z7271 u64 64) u128 128),Z2671,Z2671⟩,Z3756⟩,⟨⟨Z908,Z5410,Z908,Z908⟩,⟨(R u53 Z1885 53),Z6286,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2788 117),(R (R Z7617 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4242⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4566 u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1165,(R (R Z5713 u103 103) u106 106),Z1165,Z1165⟩,⟨Z2228,Z6678,Z2228,Z2228⟩,(R Z3209 u122 122)⟩,⟨⟨(R u68 Z367 68),Z4730,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u92 Z1426 92) 96),Z5810,(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨Z2418,Z6995,Z2418,Z2418⟩,Z3531⟩,⟨⟨(R u78 Z697 78),(R Z5294 u48 48),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1734,(R Z6042 u80 80),Z1734,Z1734⟩,⟨Z2706,(R (R Z7397 u64 64) u128 128),Z2706,Z2706⟩,Z3830⟩,⟨⟨Z961,(R Z5464 u106 106),Z961,Z961⟩,⟨Z1954,Z6366,Z1954,Z1954⟩,⟨(R u117 Z2843 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4364,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u92 (R u68 Z1013 68) 92),Z5498,(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z2030,(R (R Z6448 u64 64) u128 128),Z2030,Z2030⟩,⟨(R Z2910 u128 128),(R (R Z7796 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z176 1),Z4620,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),(R Z5748 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2276,(R (R Z6778 u64 64) u128 128),Z2276,Z2276⟩,Z3352⟩,⟨⟨(R Z461 u14 14),(R Z5151 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u29 Z1507 29),(R Z5840 u48 48),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7085,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3645⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R Z5366 u48 48) u103 103),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R Z1813 u103 103),Z6154,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2742 117),(R Z7483 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4510,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1090,(R Z5668 u106 106),Z1090,Z1090⟩,⟨(R Z2078 u103 103),Z6558,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u58 (R u57 Z2951 57) 58),(R (R Z7831 u64 64) u128 128),(R u58 (R u57 Z2951 57) 58),(R u58 (R u57 Z2951 57) 58)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4672 u48 48),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1288,(R (R Z5769 u48 48) u106 106),Z1288,Z1288⟩,⟨(R (R Z2321 u41 41) u61 61),(R (R Z6877 u64 64) u128 128),(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,Z3413⟩,⟨⟨(R u4 Z548 4),Z5182,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u29 Z1568 29),Z5862,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2635 u49 49) u59 59),Z7205,(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,Z3726⟩,⟨⟨Z875,(R Z5397 u48 48),Z875,Z875⟩,⟨(R u68 Z1848 68),(R (R Z6230 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),(R (R Z7545 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4206⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4544 u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1128,Z5694,Z1128,Z1128⟩,⟨Z2194,Z6638,Z2194,Z2194⟩,Z3052⟩,⟨⟨(R u4 Z335 4),Z4702,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u92 Z1372 92),(R Z5785 u106 106),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u78 Z2378 78),Z6957,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3475⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z5258 u103 103) u106 106),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1659,Z5982,Z1659,Z1659⟩,⟨Z2678,Z7288,Z2678,Z2678⟩,Z3789⟩,⟨⟨Z915,Z5414,Z915,Z915⟩,⟨(R u117 Z1914 117),(R Z6302 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2808 53),(R (R Z7631 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4250⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4578 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1175,(R (R Z5718 u48 48) u103 103),Z1175,Z1175⟩,⟨Z2235,Z6694,Z2235,Z2235⟩,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z384 u80 80),(R Z5078 u106 106),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u96 (R u92 Z1431 92) 96),Z5816,(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2433,Z7005,Z2433,Z2433⟩,Z3575⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z5302,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1741,Z6074,Z1741,Z1741⟩,⟨Z2714,(R Z7428 u80 80),Z2714,Z2714⟩,Z3868⟩,⟨⟨Z968,(R Z5469 u106 106),Z968,Z968⟩,⟨Z1965,Z6382,Z1965,Z1965⟩,⟨Z2859,(R (R Z7740 u64 64) u128 128),Z2859,Z2859⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4476 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),Z5506,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2052 u48 48),Z6472,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2937 121),Z7806,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4628,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1221,(R Z5757 u106 106),Z1221,Z1221⟩,⟨(R Z2289 u106 106),(R (R (R Z6792 u64 64) u80 80) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3359⟩,⟨⟨(R Z490 u106 106),(R Z5155 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5845 u48 48),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2560,(R (R Z7117 u64 64) u128 128),Z2560,Z2560⟩,Z3677⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z5375 u48 48) u106 106),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R Z1817 u103 103),(R (R Z6168 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2747 117),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4162 u48 48)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4520 u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,(R Z5673 u48 48),Z1110,Z1110⟩,⟨Z2082,Z6574,Z2082,Z2082⟩,⟨(R u58 (R u57 Z2955 57) 58),(R (R Z7841 u64 64) u128 128),(R u58 (R u57 Z2955 57) 58),(R u58 (R u57 Z2955 57) 58)⟩⟩,⟨⟨(R u78 Z268 78),Z4679,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u92 Z1317 92),(R (R Z5773 u48 48) u106 106),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2342,(R (R Z6883 u64 64) u128 128),Z2342,Z2342⟩,Z3422⟩,⟨⟨(R u4 Z561 4),Z5191,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1586 96),Z5867,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2660,(R (R Z7226 u64 64) u128 128),Z2660,Z2660⟩,Z3733⟩,⟨⟨Z885,(R Z5402 u48 48),Z885,Z885⟩,⟨(R u68 Z1857 68),Z6242,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2780 117),(R (R Z7563 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z4224⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4552 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1137,Z5702,Z1137,Z1137⟩,⟨(R (R Z2210 u41 41) u59 59),(R (R Z6652 u64 64) u128 128),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z345 4),Z4714,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1381,(R Z5789 u48 48),Z1381,Z1381⟩,⟨(R u78 Z2389 78),Z6967,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3491⟩,⟨⟨(R u78 Z683 78),(R (R Z5270 u48 48) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1694 65),Z6006,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2694,(R Z7295 u80 80),Z2694,Z2694⟩,Z3803⟩,⟨⟨Z926,(R Z5444 u106 106),Z926,Z926⟩,⟨Z1928,(R Z6326 u80 80),Z1928,Z1928⟩,⟨(R u53 Z2818 53),(R (R Z7659 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4272 u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4586 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1179,(R Z5723 u103 103),Z1179,Z1179⟩,⟨Z2239,(R (R Z6706 u64 64) u128 128),Z2239,Z2239⟩,(R Z3259 u128 128)⟩,⟨⟨(R u1 Z398 1),Z5082,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 Z1436 92),(R Z5822 u48 48),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u79 Z2443 79),(R (R Z7021 u64 64) u128 128),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3594⟩,⟨⟨(R u79 Z743 79),Z5310,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1761,(R (R Z6100 u64 64) u128 128),Z1761,Z1761⟩,⟨Z2718,(R Z7449 u80 80),Z2718,Z2718⟩,Z3880⟩,⟨⟨(R u4 Z976 4),Z5477,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1972,(R (R Z6398 u64 64) u128 128),Z1972,Z1972⟩,⟨(R Z2883 u64 64),Z7759,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4330 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4488 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),(R (R Z5656 u48 48) u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2067,Z6486,Z2067,Z2067⟩,⟨(R u121 Z2942 121),(R (R Z7816 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4644,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1228 96),(R (R Z5761 u48 48) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2293,(R (R Z6828 u64 64) u128 128),Z2293,Z2293⟩,Z3376⟩,⟨⟨(R Z518 u15 15),(R Z5165 u48 48),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5852 u48 48),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R Z2607 u122 122),Z7156,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3689⟩,⟨⟨(R u1 Z814 1),(R Z5380 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),Z6182,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4174⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4528 u48 48) u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1118,Z5683,Z1118,Z1118⟩,⟨(R u121 Z2126 121),(R (R Z6598 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3028 121),(R (R Z7852 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z281,Z4686,Z281,Z281⟩,⟨(R u92 Z1326 92),(R Z5777 u106 106),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2347,Z6910,Z2347,Z2347⟩,Z3430⟩,⟨⟨(R u68 Z581 68),(R Z5212 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u79 Z1596 79),Z5872,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2665,(R (R Z7256 u64 64) u128 128),Z2665,Z2665⟩,Z3739⟩,⟨⟨Z897,Z5406,Z897,Z897⟩,⟨(R u68 Z1863 68),Z6266,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4232⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4560 u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1153,Z5707,Z1153,Z1153⟩,⟨Z2222,Z6668,Z2222,Z2222⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u4 Z352 4),Z4722,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R Z5798 u48 48),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z2401,Z6976,Z2401,Z2401⟩,Z3500⟩,⟨⟨(R u78 Z687 78),(R Z5276 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1712,Z6022,Z1712,Z1712⟩,⟨Z2700,(R (R Z7361 u64 64) u128 128),Z2700,Z2700⟩,Z3826⟩,⟨⟨Z950,(R Z5456 u103 103),Z950,Z950⟩,⟨Z1939,(R (R (R Z6346 u64 64) u80 80) u128 128),Z1939,Z1939⟩,⟨(R u53 Z2822 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4290⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4596 u48 48),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1186,(R Z5730 u103 103),Z1186,Z1186⟩,⟨Z2244,(R Z6716 u80 80),Z2244,Z2244⟩,Z3317⟩,⟨⟨(R u65 Z422 65),(R Z5092 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u29 Z1450 29),Z5830,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2482,(R (R Z7035 u64 64) u128 128),Z2482,Z2482⟩,Z3620⟩,⟨⟨(R u79 Z747 79),(R Z5320 u48 48),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,Z6114,Z1765,Z1765⟩,⟨(R u53 Z2729 53),(R Z7461 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3884⟩,⟨⟨(R u4 Z989 4),Z5485,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1976,Z6418,Z1976,Z1976⟩,⟨Z2895,(R (R Z7767 u64 64) u128 128),Z2895,Z2895⟩,(R Z4342 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4358,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),Z5494,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1995,Z6438,Z1995,Z1995⟩,⟨(R Z2907 u128 128),(R (R Z7790 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z173 68),Z4614,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1208 u32 32),(R Z5741 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2273,Z6740,Z2273,Z2273⟩,Z3337⟩,⟨⟨(R u65 Z431 65),(R Z5145 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u29 (R Z1473 u25 25) 29) u61 61),Z5837,(R (R u29 (R Z1473 u25 25) 29) u61 61),(R (R u29 (R Z1473 u25 25) 29) u61 61)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7070 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3639⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z5360,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1789,Z6142,Z1789,Z1789⟩,⟨(R u117 Z2739 117),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4504,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R (R Z5665 u48 48) u106 106),Z1076,Z1076⟩,⟨Z2073,Z6546,Z2073,Z2073⟩,⟨(R u58 (R u57 Z2948 57) 58),(R (R Z7826 u64 64) u128 128),(R u58 (R u57 Z2948 57) 58),(R u58 (R u57 Z2948 57) 58)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4656 u48 48),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5766 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u41 41) u61 61),(R (R Z6862 u64 64) u128 128),(R (R Z2316 u41 41) u61 61),(R (R Z2316 u41 41) u61 61)⟩,Z3385⟩,⟨⟨(R u79 Z538 79),(R Z5176 u48 48),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1553,Z5859,Z1553,Z1553⟩,⟨Z2613,(R (R Z7187 u64 64) u128 128),Z2613,Z2613⟩,Z3719⟩,⟨⟨(R u65 Z851 65),(R Z5390 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),Z6218,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2756 53),(R (R Z7530 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z4190⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4538 u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1125,(R Z5691 u48 48),Z1125,Z1125⟩,⟨Z2151,(R (R Z6628 u64 64) u128 128),Z2151,Z2151⟩,(R u121 Z3039 121)⟩,⟨⟨(R u79 Z321 79),Z4696,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5782 u106 106),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2365,(R Z6940 u80 80),Z2365,Z2365⟩,Z3470⟩,⟨⟨(R u29 Z619 29),(R Z5248 u106 106),(R u29 Z619 29),(R u29 Z619 29)⟩,⟨(R u96 (R u92 Z1637 92) 96),(R Z5970 u80 80),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2672,(R (R Z7277 u64 64) u128 128),Z2672,Z2672⟩,Z3763⟩,⟨⟨Z911,Z5411,Z911,Z911⟩,⟨(R u117 Z1903 117),(R (R Z6290 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2789 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4244⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4568 u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1167,(R (R Z5714 u103 103) u106 106),Z1167,Z1167⟩,⟨Z2230,Z6682,Z2230,Z2230⟩,Z3211⟩,⟨⟨(R u68 Z372 68),Z4732,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z5812,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6997,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3540⟩,⟨⟨(R u78 Z698 78),(R Z5296 u48 48),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1735,Z6046,Z1735,Z1735⟩,⟨Z2709,(R Z7405 u80 80),Z2709,Z2709⟩,Z3854⟩,⟨⟨Z964,(R Z5465 u106 106),Z964,Z964⟩,⟨Z1961,Z6370,Z1961,Z1961⟩,⟨(R u117 Z2845 117),Z7735,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4368,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),Z5501,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2033,Z6454,Z2033,Z2033⟩,⟨(R Z2911 u128 128),Z7797,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4622 u48 48),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1216 96),(R Z5750 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2278,(R Z6779 u80 80),Z2278,Z2278⟩,Z3353⟩,⟨⟨(R Z462 u14 14),(R Z5152 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u29 Z1509 29),(R Z5841 u48 48),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7087,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3647⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z5370 u103 103),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R Z1814 u103 103),Z6158,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2743 117),(R Z7484 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z4146 u103 103)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4514 u103 103) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,(R Z5669 u106 106),Z1093,Z1093⟩,⟨(R Z2079 u103 103),Z6562,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u58 (R u57 Z2952 57) 58),(R (R Z7832 u64 64) u128 128),(R u58 (R u57 Z2952 57) 58),(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨(R u78 Z256 78),Z4674,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1305,(R (R Z5770 u48 48) u106 106),Z1305,Z1305⟩,⟨Z2322,Z6878,Z2322,Z2322⟩,Z3415⟩,⟨⟨(R u4 Z551 4),Z5186,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1571,Z5864,Z1571,Z1571⟩,⟨(R (R Z2639 u49 49) u59 59),Z7209,(R (R Z2639 u49 49) u59 59),(R (R Z2639 u49 49) u59 59)⟩,Z3727⟩,⟨⟨Z877,(R Z5399 u48 48),Z877,Z877⟩,⟨(R u68 Z1851 68),(R (R Z6232 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2761 53),(R (R Z7551 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4208⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4546 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,Z5695,Z1129,Z1129⟩,⟨Z2196,Z6642,Z2196,Z2196⟩,(R u92 Z3088 92)⟩,⟨⟨(R u4 Z339 4),Z4704,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u92 Z1373 92),(R Z5786 u106 106),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u78 Z2383 78),(R (R Z6958 u64 64) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3485⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z5261 u48 48) u103 103),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u1 Z1663 1),Z5990,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2679,(R (R Z7289 u64 64) u128 128),Z2679,Z2679⟩,Z3791⟩,⟨⟨Z916,Z5415,Z916,Z916⟩,⟨(R u117 Z1917 117),(R Z6310 u80 80),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2809 53),(R (R Z7632 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4252⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4580 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1176,(R Z5719 u103 103),Z1176,Z1176⟩,⟨Z2236,(R (R Z6698 u64 64) u128 128),Z2236,Z2236⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z387,Z5079,Z387,Z387⟩,⟨(R u96 (R u92 Z1432 92) 96),(R Z5817 u48 48),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨(R u79 Z2434 79),Z7007,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3577⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z5306,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1744,Z6078,Z1744,Z1744⟩,⟨Z2715,(R (R (R Z7433 u64 64) u80 80) u128 128),Z2715,Z2715⟩,Z3873⟩,⟨⟨Z969,(R Z5470 u106 106),Z969,Z969⟩,⟨Z1966,Z6386,Z1966,Z1966⟩,⟨Z2878,(R (R Z7747 u64 64) u128 128),Z2878,Z2878⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4478,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 (R u29 Z1032 29) 53),Z5507,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z2053,Z6474,Z2053,Z2053⟩,⟨(R u121 Z2938 121),(R (R Z7807 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4632,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1222 96),(R Z5758 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2290 u106 106),Z6798,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3372⟩,⟨⟨Z493,(R Z5156 u106 106),Z493,Z493⟩,⟨(R u96 Z1539 96),(R Z5846 u48 48),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2576,(R (R Z7136 u64 64) u128 128),Z2576,Z2576⟩,Z3682⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z5376 u106 106),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1818,Z6170,Z1818,Z1818⟩,⟨(R u117 Z2748 117),Z7493,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4522 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1113,Z5678,Z1113,Z1113⟩,⟨(R u121 Z2121 121),Z6578,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u58 (R u57 Z2956 57) 58),(R (R Z7842 u64 64) u128 128),(R u58 (R u57 Z2956 57) 58),(R u58 (R u57 Z2956 57) 58)⟩⟩,⟨⟨(R u78 Z269 78),Z4680,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1319,(R Z5774 u106 106),Z1319,Z1319⟩,⟨Z2344,Z6895,Z2344,Z2344⟩,Z3424⟩,⟨⟨(R u4 Z564 4),Z5192,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5868,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2661,Z7229,Z2661,Z2661⟩,Z3735⟩,⟨⟨Z887,Z5403,Z887,Z887⟩,⟨(R u68 Z1859 68),Z6246,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2781 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R Z4226 u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4554 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1143,Z5703,Z1143,Z1143⟩,⟨Z2216,Z6654,Z2216,Z2216⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z346 4),Z4716,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1386,Z5792,Z1386,Z1386⟩,⟨(R u78 Z2390 78),Z6969,(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3493⟩,⟨⟨(R u78 Z684 78),(R Z5273 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1698 65),Z6010,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2696,(R (R (R Z7306 u64 64) u80 80) u128 128),Z2696,Z2696⟩,Z3806⟩,⟨⟨Z935,Z5448,Z935,Z935⟩,⟨Z1931,(R Z6330 u80 80),Z1931,Z1931⟩,⟨(R u53 Z2819 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4588 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1180,(R (R Z5725 u48 48) u103 103),Z1180,Z1180⟩,⟨Z2240,(R (R Z6708 u64 64) u128 128),Z2240,Z2240⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z415 65),Z5085,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u92 Z1438 92) 96),Z5823,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R u79 Z2446 79),(R (R Z7026 u64 64) u128 128),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3595⟩,⟨⟨(R u79 Z744 79),Z5311,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1762 u106 106),Z6102,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2721 53),(R Z7450 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3881⟩,⟨⟨(R u4 Z980 4),Z5479,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,(R (R Z6400 u64 64) u128 128),Z1973,Z1973⟩,⟨(R Z2884 u64 64),(R (R Z7762 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4332 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4490,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),(R Z5661 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2068,(R (R Z6490 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u121 Z2943 121),(R (R Z7817 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4646,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1231,(R Z5762 u106 106),Z1231,Z1231⟩,⟨(R Z2294 u106 106),Z6844,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3378⟩,⟨⟨(R u79 Z525 79),Z5169,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u78 Z1543 78),Z5853,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2608 u122 122),(R (R Z7157 u64 64) u128 128),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3690⟩,⟨⟨(R (R Z833 u25 25) u49 49),(R Z5381 u106 106),(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,⟨(R u4 Z1828 4),Z6194,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2752 117),Z7506,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4178⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4530 u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1121,Z5684,Z1121,Z1121⟩,⟨(R u121 Z2128 121),(R (R Z6600 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3029 121)⟩,⟨⟨(R Z302 u15 15),Z4688,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u92 Z1328 92),(R Z5778 u106 106),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2348,Z6911,Z2348,Z2348⟩,Z3441⟩,⟨⟨(R u92 (R u68 Z586 68) 92),(R Z5215 u48 48),(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨Z1597,Z5954,Z1597,Z1597⟩,⟨Z2666,Z7259,Z2666,Z2666⟩,Z3741⟩,⟨⟨Z899,Z5407,Z899,Z899⟩,⟨(R u68 Z1864 68),Z6270,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),(R (R Z7596 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4236⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4562 u48 48) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1158,(R (R Z5708 u103 103) u106 106),Z1158,Z1158⟩,⟨Z2223,(R (R Z6670 u64 64) u128 128),Z2223,Z2223⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u4 Z353 4),Z4724,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u92 Z1422 92),(R Z5800 u48 48),(R u92 Z1422 92),(R u92 Z1422 92)⟩,⟨Z2412,Z6978,Z2412,Z2412⟩,Z3501⟩,⟨⟨(R u78 Z688 78),Z5283,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1717,(R (R Z6026 u64 64) u128 128),Z1717,Z1717⟩,⟨Z2703,(R (R Z7369 u64 64) u128 128),Z2703,Z2703⟩,Z3827⟩,⟨⟨Z952,(R Z5460 u103 103),Z952,Z952⟩,⟨Z1942,Z6350,Z1942,Z1942⟩,⟨(R u117 Z2833 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4292⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4600,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1189,(R (R Z5732 u48 48) u103 103),Z1189,Z1189⟩,⟨Z2245,Z6719,Z2245,Z2245⟩,Z3319⟩,⟨⟨(R u65 Z424 65),Z5100,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u29 Z1455 29),Z5831,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2485,(R (R Z7036 u64 64) u128 128),Z2485,Z2485⟩,Z3632⟩,⟨⟨(R u79 Z748 79),Z5323,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1770,Z6118,Z1770,Z1770⟩,⟨(R u53 Z2735 53),(R Z7464 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3885⟩,⟨⟨(R u68 Z999 68),Z5486,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1982,Z6422,Z1982,Z1982⟩,⟨Z2898,(R (R Z7768 u64 64) u128 128),Z2898,Z2898⟩,(R Z4344 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4360,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 (R u68 Z1010 68) 92),Z5495,(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z1998,Z6442,Z1998,Z1998⟩,⟨Z2908,(R (R Z7793 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z174 68),Z4616,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1210 96),(R Z5743 u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2274,(R (R Z6747 u64 64) u128 128),Z2274,Z2274⟩,Z3341⟩,⟨⟨Z436,(R Z5149 u106 106),Z436,Z436⟩,⟨Z1500,(R Z5838 u48 48),Z1500,Z1500⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z7076 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3641⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z5361,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1790,Z6146,Z1790,Z1790⟩,⟨(R u117 Z2740 117),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1087,(R Z5666 u106 106),Z1087,Z1087⟩,⟨Z2076,Z6550,Z2076,Z2076⟩,⟨(R u58 (R u57 Z2949 57) 58),Z7828,(R u58 (R u57 Z2949 57) 58),(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4668 u48 48),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1277 121),(R Z5767 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u41 41) u61 61),(R (R Z6868 u64 64) u128 128),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,Z3386⟩,⟨⟨Z543,(R Z5177 u48 48),Z543,Z543⟩,⟨(R u29 Z1564 29),Z5860,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2623,(R Z7196 u80 80),Z2623,Z2623⟩,Z3721⟩,⟨⟨Z859,Z5394,Z859,Z859⟩,⟨(R u4 Z1837 4),Z6222,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2757 53),Z7533,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z4194⟩⟩,⟨⟨⟨Z88,(R Z4540 u103 103),Z88,Z88⟩,⟨Z1126,(R Z5692 u48 48),Z1126,Z1126⟩,⟨Z2154,Z6630,Z2154,Z2154⟩,(R u121 Z3040 121)⟩,⟨⟨(R Z330 u103 103),Z4698,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u92 Z1369 92),(R Z5783 u106 106),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R (R Z2370 u14 14) u48 48),(R (R (R Z6945 u64 64) u80 80) u128 128),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3471⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5251 u48 48),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 (R u92 Z1643 92) 96),Z5974,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨Z2673,(R (R Z7282 u64 64) u128 128),Z2673,Z2673⟩,Z3786⟩,⟨⟨Z913,Z5412,Z913,Z913⟩,⟨(R u117 Z1905 117),(R Z6294 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2806,(R (R Z7626 u64 64) u128 128),Z2806,Z2806⟩,Z4246⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4572 u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1169,(R (R Z5715 u103 103) u106 106),Z1169,Z1169⟩,⟨Z2233,(R (R Z6686 u64 64) u128 128),Z2233,Z2233⟩,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u68 Z373 68),Z5057,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u92 Z1429 92),Z5814,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2428,Z6999,Z2428,Z2428⟩,Z3546⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z5297 u48 48),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1736,Z6050,Z1736,Z1736⟩,⟨Z2710,(R Z7407 u80 80),Z2710,Z2710⟩,Z3861⟩,⟨⟨Z966,(R (R Z5466 u48 48) u106 106),Z966,Z966⟩,⟨Z1963,Z6374,Z1963,Z1963⟩,⟨(R u117 Z2847 117),Z7736,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4470 u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u92 (R u68 Z1016 68) 92),Z5504,(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z2040,Z6462,Z2040,Z2040⟩,⟨(R u121 Z2935 121),Z7801,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4624 u48 48),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1217 96),(R Z5751 u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2285,(R Z6781 u80 80),Z2285,Z2285⟩,Z3355⟩,⟨⟨(R u78 Z472 78),(R Z5153 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1518,(R Z5842 u48 48),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7094 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3651⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5371 u103 103),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1815,Z6162,Z1815,Z1815⟩,⟨(R u117 Z2744 117),(R (R (R Z7485 u64 64) u80 80) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4516 u103 103) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,(R Z5670 u106 106),Z1100,Z1100⟩,⟨(R Z2080 u103 103),(R (R Z6566 u64 64) u128 128),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u58 (R u57 Z2953 57) 58),Z7838,(R u58 (R u57 Z2953 57) 58),(R u58 (R u57 Z2953 57) 58)⟩⟩,⟨⟨(R u78 Z262 78),Z4676,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u58 Z1308 58),(R (R Z5771 u48 48) u106 106),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2323,(R (R Z6880 u64 64) u128 128),Z2323,Z2323⟩,Z3417⟩,⟨⟨(R u4 Z555 4),Z5189,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1584 96),Z5865,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2649,Z7211,Z2649,Z2649⟩,Z3729⟩,⟨⟨Z879,(R Z5400 u48 48),Z879,Z879⟩,⟨(R u68 Z1853 68),(R Z6234 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2762 53),(R (R Z7556 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4212 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4548 u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1134,Z5698,Z1134,Z1134⟩,⟨Z2198,Z6646,Z2198,Z2198⟩,(R u92 Z3098 92)⟩,⟨⟨(R u4 Z340 4),Z4706,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u92 Z1375 92),(R Z5787 u106 106),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u78 Z2384 78),Z6961,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3488⟩,⟨⟨(R u79 Z638 79),(R Z5266 u103 103),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1689 65),Z5994,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2689,(R (R Z7291 u64 64) u128 128),Z2689,Z2689⟩,Z3794⟩,⟨⟨Z917,Z5416,Z917,Z917⟩,⟨Z1924,(R Z6318 u80 80),Z1924,Z1924⟩,⟨(R u53 Z2810 53),(R (R Z7651 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4254⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4582 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1177,(R Z5721 u103 103),Z1177,Z1177⟩,⟨Z2237,(R (R Z6700 u64 64) u128 128),Z2237,Z2237⟩,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z389 1),Z5080,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R Z5819 u48 48),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨(R u79 Z2437 79),(R (R Z7008 u64 64) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3589⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z5308,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1750,Z6094,Z1750,Z1750⟩,⟨Z2716,(R Z7444 u80 80),Z2716,Z2716⟩,Z3874⟩,⟨⟨Z970,(R Z5471 u106 106),Z970,Z970⟩,⟨Z1968,Z6390,Z1968,Z1968⟩,⟨(R Z2880 u64 64),(R (R Z7753 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4480,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 (R u29 Z1038 29) 53),Z5508,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R Z2055 u48 48),Z6478,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2939 121),(R (R Z7811 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4640,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1223 96),(R Z5759 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2291 u106 106),(R (R Z6805 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3373⟩,⟨⟨(R Z514 u15 15),(R Z5158 u48 48),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5848 u48 48),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u58 Z2577 58),(R (R Z7144 u64 64) u128 128),(R u58 Z2577 58),(R u58 Z2577 58)⟩,Z3684⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z5378 u106 106),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u4 Z1822 4),(R Z6174 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2749 117),Z7495,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z4170⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4524 u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1114,(R Z5680 u48 48),Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z6582,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3026 121),(R (R Z7850 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z274 78),Z4682,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1322,(R Z5775 u106 106),Z1322,Z1322⟩,⟨Z2345,Z6899,Z2345,Z2345⟩,Z3425⟩,⟨⟨(R u68 Z574 68),Z5204,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1588 96),Z5869,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2662,(R (R Z7237 u64 64) u128 128),Z2662,Z2662⟩,Z3737⟩,⟨⟨Z888,Z5404,Z888,Z888⟩,⟨(R u68 Z1860 68),Z6254,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2782 117),Z7568,(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z4228 u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4556 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,Z5705,Z1146,Z1146⟩,⟨Z2219,Z6658,Z2219,Z2219⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z347 4),Z4718,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1387,Z5793,Z1387,Z1387⟩,⟨(R u78 Z2394 78),(R (R Z6970 u64 64) u128 128),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3495⟩,⟨⟨(R u78 Z685 78),(R Z5274 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1700 65),Z6014,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2697,(R (R Z7342 u64 64) u128 128),Z2697,Z2697⟩,Z3808⟩,⟨⟨Z938,Z5452,Z938,Z938⟩,⟨Z1935,(R Z6334 u80 80),Z1935,Z1935⟩,⟨(R u53 Z2820 53),Z7671,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4282⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4590,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1181,(R Z5728 u103 103),Z1181,Z1181⟩,⟨Z2241,(R (R Z6710 u64 64) u128 128),Z2241,Z2241⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z418 65),Z5086,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u92 Z1439 92) 96),Z5826,(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R Z2448 u103 103),(R (R Z7030 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3596⟩,⟨⟨(R u79 Z745 79),Z5312,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1763 u106 106),Z6106,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2724 53),(R (R (R Z7452 u64 64) u80 80) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3882⟩,⟨⟨(R u4 Z982 4),Z5482,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1974,Z6402,Z1974,Z1974⟩,⟨(R Z2885 u64 64),Z7763,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4494,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1059 117),(R Z5662 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2070,(R (R Z6492 u64 64) u128 128),Z2070,Z2070⟩,⟨(R u121 Z2944 121),Z7819,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4648,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1265 121),(R Z5763 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2295,Z6845,Z2295,Z2295⟩,Z3380⟩,⟨⟨(R u79 Z526 79),Z5170,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1544,Z5855,Z1544,Z1544⟩,⟨Z2609,(R (R Z7162 u64 64) u128 128),Z2609,Z2609⟩,Z3691⟩,⟨⟨(R u65 Z840 65),(R Z5383 u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),Z6206,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2753,(R (R Z7511 u64 64) u128 128),Z2753,Z2753⟩,Z4182⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4532 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1122,Z5685,Z1122,Z1122⟩,⟨(R Z2131 u106 106),Z6606,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z303 u15 15),Z4690,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1339 u122 122),(R Z5779 u106 106),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2353,(R (R Z6916 u64 64) u128 128),Z2353,Z2353⟩,Z3445⟩,⟨⟨(R u68 Z587 68),Z5218,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u79 Z1598 79),Z5958,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2667,(R (R Z7264 u64 64) u128 128),Z2667,Z2667⟩,Z3743⟩,⟨⟨Z901,Z5408,Z901,Z901⟩,⟨(R u53 Z1874 53),Z6278,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2786 117),Z7601,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4238⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4563 u48 48) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1161,(R (R Z5709 u103 103) u106 106),Z1161,Z1161⟩,⟨Z2224,(R (R Z6672 u64 64) u128 128),Z2224,Z2224⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u68 Z361 68),Z4726,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u92 Z1424 92),(R Z5801 u48 48),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2413,Z6980,Z2413,Z2413⟩,Z3505⟩,⟨⟨(R u78 Z695 78),(R Z5285 u48 48),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1723,(R (R Z6028 u64 64) u128 128),Z1723,Z1723⟩,⟨Z2704,(R (R Z7382 u64 64) u128 128),Z2704,Z2704⟩,Z3828⟩,⟨⟨Z954,(R Z5461 u103 103),Z954,Z954⟩,⟨Z1945,Z6354,Z1945,Z1945⟩,⟨(R u117 Z2834 117),(R (R Z7684 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4294⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4604,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1195,(R (R Z5736 u48 48) u103 103),Z1195,Z1195⟩,⟨(R Z2264 u48 48),(R (R Z6730 u64 64) u128 128),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3323⟩,⟨⟨(R u65 Z427 65),(R Z5128 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u29 (R Z1469 u25 25) 29) u61 61),Z5833,(R (R u29 (R Z1469 u25 25) 29) u61 61),(R (R u29 (R Z1469 u25 25) 29) u61 61)⟩,⟨Z2491,Z7047,Z2491,Z2491⟩,Z3633⟩,⟨⟨(R u79 Z749 79),Z5325,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1782,Z6122,Z1782,Z1782⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),(R Z7466 u80 80),(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩,Z3886⟩,⟨⟨(R u68 Z1002 68),(R Z5488 u48 48),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,Z6426,Z1984,Z1984⟩,⟨Z2901,(R (R Z7775 u64 64) u128 128),Z2901,Z2901⟩,Z4346⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27653 ok27653)
