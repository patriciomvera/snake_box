import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s28453 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3506491) (lf 104465416306736) (lf 90119)) (node (lf 855771900802187414) (lf 954849988058529820) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13356277955) (lf 9298239972726016966702) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 1022408385615937568) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 12416524453) (lf 1035930175722176540) (lf 12416524453) (lf 12416524453)) (node (lf 51132458639373) (lf 1144039658134208566) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484301) (lf 1022438074980466758) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 1035914784774340638) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688749) (lf 1134993975837900830) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307530437) (lf 9371900865823608832078) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566549) (lf 7010483402019495477262) (lf 8389566549) (lf 8389566549))) (node (node (lf 102815008776339) (lf 918836587491065914) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 9298077842039919706156) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718605909) (lf 1022435872064864268) (lf 68725718605909) (lf 68725718605909)) (node (lf 140204511772862) (lf 96767089967126) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 1597575) (lf 3375437) (lf 118760007204926) (lf 1597575)) (node (lf 12013838499) (lf 94564040146972) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 7896134304032744914996) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241449) (lf 1022421580024102948) (lf 15638241449) (lf 15638241449))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550758539) (lf 1035941170838618140) (lf 12550758539) (lf 12550758539)) (node (lf 130305886822541) (lf 8486430117691059191866) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 2056286) (lf 16175194287) (lf 16175194287))) (node (node (lf 954862087250813060) (lf 1035922481221517356) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1080961228892078224) (lf 9298113863140357341214) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775721031) (lf 9371909876321398472788) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 108861181181966) (lf 8523800679) (lf 8523800679))) (node (node (lf 51129237069837) (lf 1135019265344110668) (lf 51129237069837) (lf 51129237069837)) (node (lf 434221) (lf 8855401020266358947884) (lf 434221) (lf 434221)) (node (lf 69825364451415) (lf 1022438071222370318) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 96767358402586) (lf 3260685) (lf 3260685)))) (node (node (node (lf 122887) (lf 3211609) (lf 122887) (lf 122887)) (node (lf 8412526037914533249156) (lf 1080959575597105180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023109831) (lf 9298185932829023305780) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958125) (lf 124805710594086) (lf 1958125) (lf 1958125))) (node (node (lf 113811198828687) (lf 98964972404764) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707655931444491223180) (lf 1144031961552699420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174932173) (lf 1035930175722438714) (lf 16174932173) (lf 16174932173)) (node (lf 16175177905) (lf 7969687071156861091852) (lf 16175177905) (lf 16175177905))) (node (node (lf 963857191810515078) (lf 1135002772535476270) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339638464533) (lf 9372080983420424912926) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 9298185951520720978006) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443580601) (lf 7969714097152671875092) (lf 16443580601) (lf 16443580601))) (node (node (lf 52229017165851) (lf 1135024762768031830) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228309039) (lf 6862999539014284247086) (lf 4228309039) (lf 4228309039)) (node (lf 14765719712) (lf 1044959918052671508) (lf 14765719712) (lf 14765719712)) (node (lf 3195163) (lf 855771896439357472) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1106053) (lf 3424613) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 112155286749212) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270277) (lf 116554273030198) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 15235219512) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187983) (lf 131950321729564) (lf 1187983) (lf 1187983)) (node (lf 97318524510351) (lf 6641602572536254922782) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430150867) (lf 9298086866831360507980) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 9396011020) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 1080962875541815348) (lf 10805780629) (lf 10805780629)) (node (lf 34638307680295) (lf 1135001672419295276) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384969) (lf 9372081021903331885156) (lf 14564384969) (lf 14564384969)) (node (lf 2056379) (lf 9932881940) (lf 2056379) (lf 2056379))) (node (node (lf 52231030431759) (lf 1135033558861054054) (lf 52231030431759) (lf 52231030431759)) (node (lf 140200551768223) (lf 8855274920576303972398) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074085041039229124) (lf 16845553686) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211559) (lf 792724800190939174) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3522881) (lf 118759067680816) (lf 286731)) (node (lf 1318945) (lf 1035914782559158300) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1080962874132054068) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243913) (lf 1130507970812559392) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 15637881001) (lf 927853678659469340) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 1144052852273938486) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523751535) (lf 16845946950) (lf 8523751535) (lf 8523751535))) (node (node (lf 7748434236364146507923) (lf 1144001175831429150) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703085) (lf 837756398149779486) (lf 7583703085) (lf 7583703085)) (node (lf 134704738771141) (lf 9371909873022863589454) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852433461) (lf 90169483231246) (lf 7852433461) (lf 7852433461))) (node (node (lf 102265185853586) (lf 1026922978682372154) (lf 102265185853586) (lf 102265185853586)) (node (lf 1126004372998013082) (lf 927836087278747692) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725718605853) (lf 15234859020) (lf 68725718605853) (lf 68725718605853)) (node (lf 3416479) (lf 855766398881218582) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3408207) (lf 990899676470018116) (lf 1335443)) (node (lf 1351717) (lf 1135001672419213340) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 9371873829932193398836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 124805576376356) (lf 909421) (lf 909421))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055082509) (lf 963886874261880860) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104534031) (lf 7896161328929044070458) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114718415) (lf 5903597691702104670220) (lf 17114718415) (lf 17114718415))) (node (node (lf 47832447049751) (lf 1144008872278605868) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959873587) (lf 9298122870339612098590) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1135023662652145748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 9530228750) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129505521685) (lf 1135020364855738446) (lf 51129505521685) (lf 51129505521685)) (node (lf 1024045) (lf 1080958476085837868) (lf 1024045) (lf 1024045)) (node (lf 69825364451359) (lf 16845488142) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260687) (lf 891797394923503642) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1171591) (lf 3391835) (lf 1171591) (lf 1171591)) (node (lf 56628540153895) (lf 837768490630152220) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489772093574) (lf 9372080995515052818484) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 1022421580829409328) (lf 1941675) (lf 1941675))) (node (node (lf 7600842271574581174406) (lf 102263641554972) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1433647) (lf 138546787336220) (lf 1433647) (lf 1433647)) (node (lf 1679561) (lf 8486529196882861523002) (lf 1679561) (lf 1679561)) (node (lf 1007733) (lf 6493974566855176880140) (lf 1007733) (lf 1007733))) (node (node (lf 3825410071) (lf 98964972421172) (lf 3825410071) (lf 3825410071)) (node (lf 101716973625493) (lf 783720899202629676) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549287205854937160) (lf 9372026971011221946454) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 135256306679992) (lf 6789140490831622602772) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 34636831121423) (lf 125353251864666) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341871) (lf 837765192095285294) (lf 8523341871) (lf 8523341871)) (node (lf 1892579) (lf 1130488178931875862) (lf 1892579) (lf 1892579)) (node (lf 3490079) (lf 118757993938976) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1646727) (lf 3408231) (lf 1646727) (lf 1646727)) (node (lf 3825541159) (lf 6040240156) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 1144030862041055286) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 1022438074443595838) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879587985) (lf 139646903238684) (lf 11879587985) (lf 11879587985)) (node (lf 131404458762415) (lf 8412490003615593103390) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 9371900864724097204300) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 5903633721598635327502) (lf 2023651) (lf 2023651))) (node (node (lf 14563942553) (lf 102263507337270) (lf 14563942553) (lf 14563942553)) (node (lf 93696104730989123407855638) (lf 7896044227642150830124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368537) (lf 1022395190134030348) (lf 14564368537) (lf 14564368537)) (node (lf 139105000128748) (lf 7305604289999667413014) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 88521357615255) (lf 1135039056419192944) (lf 88521357615255) (lf 88521357615255)) (node (lf 1144019321196232862) (lf 9298077843139431333934) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731273252903) (lf 1022408385213284378) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408175) (lf 8117423167627042734118) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 127555160834096) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 783720896249823260) (lf 2214830105) (lf 2214830105)) (node (lf 55531042086981) (lf 9297996781644673400884) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257893) (lf 124805307940896) (lf 15638257893) (lf 15638257893))) (node (node (lf 10403045515) (lf 3424627) (lf 10403045515) (lf 10403045515)) (node (lf 3959808043) (lf 1026932871938015260) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849485) (lf 918836584605384762) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 15235481688) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980840614172431630340) (lf 94566925910060) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132503030849709) (lf 9371783745845017919518) (lf 132503030849709) (lf 132503030849709)) (node (lf 134705007206549) (lf 8486529207877977800782) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007221) (lf 8117360104038119899150) (lf 2007221) (lf 2007221))) (node (node (lf 18143888236565) (lf 1135009369605242938) (lf 18143888236565) (lf 18143888236565)) (node (lf 483373) (lf 9371873825534146887724) (lf 483373) (lf 483373)) (node (lf 68725718491165) (lf 1022405085873045518) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178761) (lf 10067099670) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3375445) (lf 13288325190) (lf 106501)) (node (lf 88255274414891845003001860) (lf 837765192095219740) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 9371900851529957670964) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 1022413883576811558) (lf 909411) (lf 909411))) (node (node (lf 918828891648401540) (lf 3473791) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292621) (lf 1080980466318344220) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920488879339913230) (lf 9371900854828492554298) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 6493920523659648335884) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 84023517546408279848181766) (lf 837765197128482862) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 1134993975838195742) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 9371981933915436531796) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023639) (lf 7305586274501646270484) (lf 2023639) (lf 2023639))) (node (node (lf 1946329101) (lf 1080980467727859796) (lf 1946329101) (lf 1946329101)) (node (lf 8389042205) (lf 8855464070661142249516) (lf 8389042205) (lf 8389042205)) (node (lf 69825364353055) (lf 1022407285298987028) (lf 69825364353055) (lf 69825364353055)) (node (lf 3326229) (lf 747685505382268960) (lf 3326229) (lf 3326229)))) (node (node (node (lf 139271) (lf 3539291) (lf 139271) (lf 139271)) (node (lf 88859811120685952419553286) (lf 963869282075574300) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286981) (lf 1080966172666970166) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 1044959919931719728) (lf 1958059) (lf 1958059))) (node (node (lf 2214731791) (lf 116557158711324) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994319) (lf 1144039658134208540) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174915729) (lf 9298194943326812946490) (lf 16174915729) (lf 16174915729)) (node (lf 974947) (lf 87970325725196) (lf 974947) (lf 974947))) (node (node (lf 5972893717) (lf 927840488210939956) (lf 5972893717) (lf 5972893717)) (node (lf 1098979476296319140) (lf 810742494550982700) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1549287205854838808) (lf 1135033558256894042) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 134155989614776) (lf 96766955749396) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 34636696870935) (lf 138547525812314) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216705591) (lf 1135002771930923054) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 1022421579084578838) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244321) (lf 91270471270436) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646725) (lf 3539303) (lf 1646725) (lf 1646725)) (node (lf 7046766629) (lf 138546787041308) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 1135024762163740726) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 1044959920871243838) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 810734803271188510) (lf 1543675923) (lf 1543675923)) (node (lf 7010555477762724118670) (lf 783713202621235230) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51132995624981) (lf 1135019264605634636) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056403) (lf 8117243010447808053262) (lf 2056403) (lf 2056403))) (node (node (lf 32437673631771) (lf 8926216246) (lf 32437673631771) (lf 32437673631771)) (node (lf 11511025036863824265240) (lf 8855274919476792344620) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52233044189211) (lf 1022405085738827788) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089087) (lf 7010483406417541988374) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282391) (lf 1144052852877934716) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228325409) (lf 9371900848231422787630) (lf 4228325409) (lf 4228325409)) (node (lf 131407277777095) (lf 1022425977399590938) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408183) (lf 990883183795601446) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 120958627840056) (lf 1597573)) (node (lf 10805829777) (lf 918828887084204060) (lf 10805829777) (lf 10805829777)) (node (lf 97926681115943860034904068) (lf 918833286070501428) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638257865) (lf 15235022880) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (node (lf 11611234443) (lf 954876376337989660) (lf 11611234443) (lf 11611234443)) (node (lf 15906611405) (lf 9371864826031473524794) (lf 15906611405) (lf 15906611405)) (node (lf 7449731119) (lf 1044959922884509788) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 954857687928700972) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1080961229026328744) (lf 9298086841542593069086) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9002984002601856041108) (lf 9298239990318203011150) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443547861) (lf 8117423154432903200782) (lf 16443547861) (lf 16443547861))) (node (node (lf 15944730714125) (lf 963882479369502796) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389091381) (lf 8855392013067104190508) (lf 8389091381) (lf 8389091381)) (node (lf 16980353229) (lf 1022421578547707918) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 8117288053041151606810) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3424599) (lf 127558113624156) (lf 1155205)) (node (lf 99517413531813) (lf 963865983540641820) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 9371909858729212428340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811083) (lf 1022424878693253158) (lf 811083) (lf 811083))) (node (node (lf 81605370651179753903570950) (lf 94566925828124) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304007577741) (lf 1026938369496236060) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893165199) (lf 8855401027962940342330) (lf 13893165199) (lf 13893165199)) (node (lf 1657386792527921200) (lf 81373255860236) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 711652314142883974) (lf 963865986829303854) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1482805) (lf 9298194927933650157598) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1080981565830021206) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577798361) (lf 8117261028144852451348) (lf 16577798361) (lf 16577798361))) (node (node (lf 1302559) (lf 117656670388310) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 9371981911925203976236) (lf 4228341815) (lf 4228341815)) (node (lf 1810649) (lf 1130511268542185492) (lf 1810649) (lf 1810649)) (node (lf 3277079) (lf 96767761055776) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335889) (lf 3342687) (lf 335889) (lf 335889)) (node (lf 783718705347707014) (lf 1080962874132037660) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1646791) (lf 1080976068271767606) (lf 1646791) (lf 1646791)) (node (lf 2056363) (lf 1022421581366280248) (lf 2056363) (lf 2056363))) (node (node (lf 3288604689) (lf 9060433948) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943850287122169870) (lf 1135039055815114780) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 9372080998813587701818) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 8117360102938608271372) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 98964972716084) (lf 10268893333) (lf 10268893333)) (node (lf 1098979476296204436) (lf 8855247897879028072492) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14564384981) (lf 1144052852273938522) (lf 14564384981) (lf 14564384981)) (node (lf 1007707) (lf 8117450179329202356244) (lf 1007707) (lf 1007707))) (node (node (lf 52231030431771) (lf 1135032459349426276) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216607263) (lf 7822257252446690033710) (lf 69823216607263) (lf 69823216607263)) (node (lf 130307766132933) (lf 1022438071759241238) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260709) (lf 101166076067876) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384601) (lf 3391851) (lf 1384601) (lf 1384601)) (node (lf 11879653543) (lf 954865381221548060) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 138546787336246) (lf 13893198019) (lf 13893198019)) (node (lf 16175177901) (lf 1022438074846249028) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 963857190602063902) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715618958) (lf 9297969747952281223198) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 9372081008709192351820) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 6493947546356924235790) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707979) (lf 131950455947318) (lf 50031738707979) (lf 50031738707979)) (node (lf 1531963) (lf 7822338316140471222316) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 1022418279878557708) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544365527102) (lf 87970996813846) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 105014032031887) (lf 86865042718748) (lf 105014032031887) (lf 105014032031887)) (node (lf 401441) (lf 9298185929530488422446) (lf 401441) (lf 401441)) (node (lf 9076870068535266394310) (lf 124804905287706) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359035) (lf 101166881374256) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 107763951239216) (lf 155655)) (node (lf 855771900802187406) (lf 963857187447488540) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13624713411) (lf 9372026949020989390894) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 1022413883174158368) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 15637749925) (lf 1080966172666970140) (lf 15637749925) (lf 15637749925)) (node (lf 12249124504285601153092) (lf 1080990361923141686) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16980484269) (lf 124807858077766) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 1080950781048127518) (lf 14161207443) (lf 14161207443)) (node (lf 3288719401) (lf 7527109338470707314718) (lf 3288719401) (lf 3288719401)) (node (lf 119311307530389) (lf 963883575995449422) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566517) (lf 8117288046444081840142) (lf 8389566517) (lf 8389566517))) (node (node (lf 102815008776331) (lf 954865384510095418) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015911211163) (lf 9371864818334892130348) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398294557) (lf 1022438071088152588) (lf 51133398294557) (lf 51133398294557)) (node (lf 140204511707326) (lf 828744801116946454) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1204363) (lf 3391821) (lf 120959030493246) (lf 1204363)) (node (lf 11476983971) (lf 1026915279751708700) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 927840485325258804) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175145161) (lf 1130511269615927332) (lf 16175145161) (lf 16175145161))) (node (node (lf 81000834017453136398098436) (lf 3441021) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1417261) (lf 1080977167783411740) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 8855364999165921312826) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 15571116136) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 1080958477495304236) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 963857187716382750) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1026937269984641108) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 118756785979406) (lf 8523800663) (lf 8523800663))) (node (node (lf 6241361947) (lf 1144026464464650316) (lf 6241361947) (lf 6241361947)) (node (lf 434205) (lf 9298122878036193493036) (lf 434205) (lf 434205)) (node (lf 52232909938719) (lf 124804099981326) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162383) (lf 8117423161029972967450) (lf 3162383) (lf 3162383)))) (node (node (node (lf 188423) (lf 3277145) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 1135002771930857500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 9371972909123995729972) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 1044959919260631078) (lf 1941731) (lf 1941731))) (node (node (lf 6420178585566483398790) (lf 98965106622492) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1062946280693907596) (lf 125351037190172) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695945) (lf 1080966172667232314) (lf 1695945) (lf 1695945)) (node (lf 16175145137) (lf 8117261023746805940236) (lf 16175145137) (lf 16175145137))) (node (node (lf 1253401) (lf 1135002772669693998) (lf 1253401) (lf 1253401)) (node (lf 3557072917) (lf 6862972516317008347180) (lf 3557072917) (lf 3557072917)) (node (lf 1108004270018969750) (lf 9298194958719975735382) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16443449529) (lf 8117288049742616723476) (lf 16443449529) (lf 16443449529))) (node (node (lf 18144022421519) (lf 1135024762902249558) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228309023) (lf 7896017207143898185774) (lf 4228309023) (lf 4228309023)) (node (lf 827491) (lf 15234924564) (lf 827491) (lf 827491)) (node (lf 3244315) (lf 104464342564896) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187975) (lf 3457381) (lf 1187975) (lf 1187975)) (node (lf 1384489) (lf 113254932594716) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 1026937269984591926) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 16845832248) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715085) (lf 131950455947292) (lf 10805715085) (lf 10805715085)) (node (lf 105015240155303) (lf 7822194193255813709854) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916739) (lf 7896161338824648720460) (lf 14295916739) (lf 14295916739)) (node (lf 2007251) (lf 5903624714399380570126) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 1135006071070359604) (lf 12416393365) (lf 12416393365)) (node (lf 30239992635415) (lf 1144008871808253996) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384921) (lf 9298240003512342544486) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 5903651740395191353366) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798358) (lf 1135033558995271782) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105015844126878) (lf 9297996778346138517550) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003074085041039229092) (lf 1022405086678351898) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260711) (lf 8560081975002093977638) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 990888681353740336) (lf 548875)) (node (lf 2214846493) (lf 1080950779503951900) (lf 2214846493) (lf 2214846493)) (node (lf 14161633475) (lf 1135006070465806388) (lf 14161633475) (lf 14161633475)) (node (lf 62129454227529) (lf 1022425977802244128) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403029131) (lf 3506545) (lf 10403029131) (lf 10403029131)) (node (lf 1400875) (lf 954875276826345500) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601103884) (lf 7600977394952135344186) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584211023) (lf 1022438076188426328) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801187861) (lf 783720902088310828) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703057) (lf 8486340030305348829214) (lf 7583703057) (lf 7583703057)) (node (lf 119311307415701) (lf 1080977167783510094) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072821) (lf 8117315068041846112270) (lf 2072821) (lf 2072821))) (node (node (lf 102265185853578) (lf 1035930177802911802) (lf 102265185853578) (lf 102265185853578)) (node (lf 1126002723126591642) (lf 8412643133699505373228) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718556749) (lf 1022399588314824718) (lf 68725718556749) (lf 68725718556749)) (node (lf 3514795) (lf 104463671476246) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3440975) (lf 120959433146436) (lf 1597587)) (node (lf 55528894341157) (lf 1144008871808172060) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 954862083089530932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 893027) (lf 1044959919126413348) (lf 893027) (lf 893027))) (node (node (lf 918813498284261508) (lf 3383707) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288702989) (lf 116554273030172) (lf 3288702989) (lf 3288702989)) (node (lf 52232104501263) (lf 954865381624414266) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718383) (lf 78074720927756) (lf 17114718383) (lf 17114718383))) (node (node (lf 84022336846697872777953286) (lf 810743599364210734) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405347) (lf 9371909846634584522782) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151126) (lf 1144030862041104468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 127552879132686) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214830093) (lf 963886877550231636) (lf 2214830093) (lf 2214830093)) (node (lf 1024029) (lf 1135001672419590188) (lf 1024029) (lf 1024029)) (node (lf 69825364418639) (lf 1022399588717477908) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178773) (lf 990876586725834778) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1237127) (lf 3440987) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 918833285130780700) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 927843783054671926) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 1022425978875985968) (lf 1958115) (lf 1958115))) (node (node (lf 7600842271574514024582) (lf 112159112134684) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189349391) (lf 139646433181724) (lf 26941189349391) (lf 26941189349391)) (node (lf 16174915785) (lf 9298185936127558189114) (lf 16174915785) (lf 16174915785)) (node (lf 958563) (lf 7969714092754625363980) (lf 958563) (lf 958563))) (node (node (lf 5972893719) (lf 837768495663366196) (lf 5972893719) (lf 5972893719)) (node (lf 134702591025317) (lf 8412499018511429255212) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691760790363645214744) (lf 9372081014206750490710) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 135256306548920) (lf 90169885884436) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 52229017165839) (lf 131950321729626) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341855) (lf 95663551856686) (lf 8523341855) (lf 8523341855)) (node (lf 1859779) (lf 1022405086409916438) (lf 1859779) (lf 1859779)) (node (lf 3522847) (lf 990879885260718112) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1187973) (lf 3424615) (lf 1187973) (lf 1187973)) (node (lf 7046766631) (lf 125351036895260) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1026938369496236086) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 1130524465500487742) (lf 7315693645) (lf 7315693645))) (node (node (lf 1319057) (lf 139647037456412) (lf 1319057) (lf 1319057)) (node (lf 105015105904783) (lf 9297933719155262193694) (lf 105015105904783) (lf 105015105904783)) (node (lf 963886882651390098) (lf 8486466156383682871372) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023635) (lf 6493929531958414721038) (lf 2023635) (lf 2023635))) (node (node (lf 14564139161) (lf 112159112134710) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407757334) (lf 837764094731173932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 1022398488668962828) (lf 14564368585) (lf 14564368585)) (node (lf 139105000128732) (lf 693636812295585814) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 88521357615247) (lf 1135039056553410672) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650795946142) (lf 927837186790375470) (lf 139650795946142) (lf 139650795946142)) (node (lf 108203214782563847118798918) (lf 1022413882771505178) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440943) (lf 104464745218086) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 104465953177656) (lf 1138821)) (node (lf 2214830097) (lf 810742494416699420) (lf 2214830097) (lf 2214830097)) (node (lf 97926090784102505085681668) (lf 9371783757939645825076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608659625) (lf 137999447474208) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11476787339) (lf 3506547) (lf 11476787339) (lf 11476787339)) (node (lf 11745468587) (lf 1080976068271767580) (lf 11745468587) (lf 11745468587)) (node (lf 14832738501) (lf 8486421110491804434490) (lf 14832738501) (lf 14832738501)) (node (lf 7449927727) (lf 16846094424) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840616371656237060) (lf 837764097616855084) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132503030833321) (lf 9298077834343338311710) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002018649834406084) (lf 9298185947122674466894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549861) (lf 96766553096206) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888236557) (lf 1135009369739460666) (lf 18143888236557) (lf 18143888236557)) (node (lf 483357) (lf 7896161321232462676012) (lf 483357) (lf 483357)) (node (lf 12839352759550854397980) (lf 1022407284896333838) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3211529) (lf 6493974574551758274586) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3424597) (lf 120960775323736) (lf 172037)) (node (lf 99517413499043) (lf 918829986595848220) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687948871) (lf 963869282344288308) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007727) (lf 1022418281623388198) (lf 1007727) (lf 1007727))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 1135023662652096540) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 963872580879171642) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510992432) (lf 7969660049559096819724) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118207768879251) (lf 918829990421299246) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824099) (lf 1144001175227154462) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 9298239993616737894484) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 675621314274443284) (lf 17114783975) (lf 17114783975))) (node (node (lf 51129237020685) (lf 1135023663256404052) (lf 51129237020685) (lf 51129237020685)) (node (lf 8388976669) (lf 9298185928430976794668) (lf 8388976669) (lf 8388976669)) (node (lf 12913148743045081579550) (lf 1022408384810631188) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162391) (lf 7010555469509138186272) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204807) (lf 3342685) (lf 204807) (lf 204807)) (node (lf 127004935774371) (lf 98962086723612) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047028805) (lf 1135009369000722486) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 11811971120) (lf 1859787) (lf 1859787))) (node (node (lf 3288473615) (lf 116557292929052) (lf 3288473615) (lf 3288473615)) (node (lf 34637770711055) (lf 1080990361923141660) (lf 34637770711055) (lf 34637770711055)) (node (lf 1974473) (lf 9371981919621785370682) (lf 1974473) (lf 1974473)) (node (lf 974931) (lf 90169349013516) (lf 974931) (lf 974931))) (node (node (lf 3825475609) (lf 954862085975212084) (lf 3825475609) (lf 3825475609)) (node (lf 1098979476296319124) (lf 7896017206044386557996) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1549287205720621080) (lf 1144040757645852762) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 2056315) (lf 7231952420594004721684) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915351) (lf 1035953267547095140) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823216705583) (lf 1144009971319881774) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280644) (lf 1130507970141470742) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277089) (lf 7010555471708161441828) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253521) (lf 3211625) (lf 1253521) (lf 1253521)) (node (lf 3825606697) (lf 139646432886812) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 125351037190198) (lf 13893214411) (lf 13893214411)) (node (lf 16175177957) (lf 15235268670) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 86870478733342) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 9297942726354516951070) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 46734814781461) (lf 1144026463994593356) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056371) (lf 675618015739559950) (lf 2056371) (lf 2056371))) (node (node (lf 50029859676187) (lf 125353251864630) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622761) (lf 9297996777246626889772) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961290) (lf 1022407284762116108) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902529118) (lf 7305631311597431685142) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 105014166282383) (lf 774706000279355420) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228259873) (lf 9298122879135705120814) (lf 4228259873) (lf 4228259873)) (node (lf 128108608413863) (lf 1022435873004388378) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424567) (lf 120957419880486) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 12348801080) (lf 1138823)) (node (lf 88521290481808) (lf 927836086473162780) (lf 88521290481808) (lf 88521290481808)) (node (lf 117111747289283) (lf 8855355988668131672116) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257833) (lf 16845635616) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 12550791339) (lf 963883575726948380) (lf 12550791339) (lf 12550791339)) (node (lf 14832738445) (lf 7822347331036307374138) (lf 14832738445) (lf 14832738445)) (node (lf 16175194343) (lf 15235514460) (lf 16175194343) (lf 16175194343))) (node (node (lf 954846693886673028) (lf 963864887183458348) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8855234388183685070992) (lf 9371873817837565493278) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9003002017000365523092) (lf 9372081009808703979598) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547829) (lf 104463134605326) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946378261) (lf 963882479503720524) (lf 1946378261) (lf 1946378261)) (node (lf 3959791645) (lf 9371900847131911159852) (lf 3959791645) (lf 3959791645)) (node (lf 139103053717709) (lf 1130507969604599822) (lf 139103053717709) (lf 139103053717709)) (node (lf 3326217) (lf 720660609083113498) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3473751) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 95663551791132) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486189767) (lf 1080962874132348980) (lf 127007486189767) (lf 127007486189767)) (node (lf 811051) (lf 1022425978204897318) (lf 811051) (lf 811051))) (node (node (lf 113811198713999) (lf 94567060045852) (lf 113811198713999) (lf 113811198713999)) (node (lf 130303739076749) (lf 1035945568885194780) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714383) (lf 9298122885732774887482) (lf 16040714383) (lf 16040714383)) (node (lf 16175194345) (lf 5903633720499123699724) (lf 16175194345) (lf 16175194345))) (node (node (lf 7895918115861830975622) (lf 95666437832750) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557187621) (lf 9371981904228622581790) (lf 3557187621) (lf 3557187621)) (node (lf 1108004270019068102) (lf 1135024762163773526) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577798329) (lf 693635712783958036) (lf 16577798329) (lf 16577798329))) (node (node (lf 18144022454295) (lf 117656804606038) (lf 18144022454295) (lf 18144022454295)) (node (lf 4228341807) (lf 9298239971626505338924) (lf 4228341807) (lf 4228341807)) (node (lf 14832836769) (lf 1022425976996937748) (lf 14832836769) (lf 14832836769)) (node (lf 3293463) (lf 8117396142730743578656) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598033) (lf 3514795) (lf 598033) (lf 598033)) (node (lf 8486285992611741450374) (lf 1135006070465789980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 1135019264605519926) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 1022425979412856888) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 125351036682245) (lf 9731956877) (lf 9731956877)) (node (lf 91277957943850287122137102) (lf 1144046255204073500) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839167571) (lf 7822347340931912024140) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 96766418878476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 1026919680013271092) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930791) (lf 9297969755648862617644) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 9371981942711529554020) (lf 14564384969) (lf 14564384969)) (node (lf 1007675) (lf 107762072190996) (lf 1007675) (lf 1007675))) (node (node (lf 34636696838159) (lf 1135032459483644004) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015911243935) (lf 7896044228741662457902) (lf 105015911243935) (lf 105015911243935)) (node (lf 134705812644005) (lf 124804636852246) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309861) (lf 104464611000356) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646745) (lf 3457387) (lf 1646745) (lf 1646745)) (node (lf 12416524455) (lf 963872580610506780) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 1035953265466703926) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 15235317828) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 963857190736281630) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 9371756724247253647390) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 7896161339924160348238) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 7010456380421731205134) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590831888008332066826) (lf 138547391594550) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341787) (lf 7896125292435443646508) (lf 4228341787) (lf 4228341787)) (node (lf 104576584825607806998102042) (lf 1022421578413490188) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 115457101795695841518534718) (lf 91269531746326) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014031999119) (lf 837756396002066460) (lf 105014031999119) (lf 105014031999119)) (node (lf 3825606689) (lf 9371972905825460846638) (lf 3825606689) (lf 3825606689)) (node (lf 9076870068535266394278) (lf 137999044821018) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391803) (lf 7231979457584931782704) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548871) (lf 3244349) (lf 891809489551409200) (lf 548871)) (node (lf 855771900802154638) (lf 86867458637852) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14161584323) (lf 9372080992216517935150) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 1022418281220735008) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812045835) (lf 3441009) (lf 1812045835) (lf 1812045835)) (node (lf 12416589993) (lf 1135009369000722460) (lf 12416589993) (lf 12416589993)) (node (lf 12249052438445024641036) (lf 1135039055815114806) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906480301) (lf 1044959921408114758) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 1134993976576671774) (lf 12013756563) (lf 12013756563)) (node (lf 3288719377) (lf 7822257243650597011486) (lf 3288719377) (lf 3288719377)) (node (lf 121510330785941) (lf 8412679181188222074958) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852564565) (lf 720654012013346830) (lf 7852564565) (lf 7852564565))) (node (node (lf 837756402512576650) (lf 963872583764852794) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1126004372998078634) (lf 7822347323339725979692) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725718605901) (lf 124803965763596) (lf 68725718605901) (lf 68725718605901)) (node (lf 1148555360443678910) (lf 101165136543766) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335435) (lf 3457357) (lf 12751454270) (lf 1335435)) (node (lf 12013854883) (lf 1035922479140667420) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 8855364995867386429492) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175145129) (lf 1022425978070679588) (lf 16175145129) (lf 16175145129))) (node (node (lf 112711552835723) (lf 3473789) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055131661) (lf 1135020364117164060) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 9298086856935755857978) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 16846225512) (lf 16040911055) (lf 16040911055))) (node (node (lf 47830836387863) (lf 1135001673023848492) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 8412679154799943008286) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1035944469373599828) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 990869989656068110) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888187405) (lf 963883579015348302) (lf 18143888187405) (lf 18143888187405)) (node (lf 1024053) (lf 9371909854331165917228) (lf 1024053) (lf 1024053)) (node (lf 69825364451407) (lf 1044959917650018318) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 855768597904474138) (lf 3211535) (lf 3211535)))) (node (node (node (lf 319495) (lf 3342681) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 1144009971319816220) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486430125394151096454) (lf 9298194940028278063156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056429) (lf 15235072038) (lf 2056429) (lf 2056429))) (node (node (lf 7600770206283894702214) (lf 8925921308) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1062944631225090188) (lf 126450683035676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1974479) (lf 1135009369000984634) (lf 1974479) (lf 1974479)) (node (lf 1085498367919587504) (lf 693631314737446924) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1677910037) (lf 1144009971790233646) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740197) (lf 7822203208151649861676) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108003719927611542) (lf 9371981935014948159574) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 15638143161) (lf 720657310548230164) (lf 15638143161) (lf 15638143161))) (node (node (lf 34636831121431) (lf 1144031962022789206) (lf 34636831121431) (lf 34636831121431)) (node (lf 8523341879) (lf 810743596478529582) (lf 8523341879) (lf 8523341879)) (node (lf 843875) (lf 16845537300) (lf 843875) (lf 843875)) (node (lf 3277083) (lf 107762877497376) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253511) (lf 3506533) (lf 1253511) (lf 1253511)) (node (lf 2751782949) (lf 116553870131228) (lf 2751782949) (lf 2751782949)) (node (lf 1777865) (lf 1080980466318344246) (lf 1777865) (lf 1777865)) (node (lf 7584194637) (lf 1022425979815510078) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456909) (lf 138546786828293) (lf 11879456909) (lf 11879456909)) (node (lf 97318524477583) (lf 7895981169550786134046) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 954875277229064268) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 81373390077966) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 1135006071204577332) (lf 14563877013) (lf 14563877013)) (node (lf 34638307581975) (lf 7527109346167288709164) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 9372081023002843512934) (lf 14564368585) (lf 14564368585)) (node (lf 14020088513050675347548) (lf 6493947550754970746902) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 86441664369572614550798350) (lf 1144040758115811430) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 139650796044462) (lf 9371783754641110941742) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003056068993060733092) (lf 1130491477735243802) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309863) (lf 96768163708966) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 120958090969136) (lf 548883)) (node (lf 2214846489) (lf 1134993975837704220) (lf 2214846489) (lf 2214846489)) (node (lf 8338874188302428700867) (lf 8412553066105004310580) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282128667113555558440) (lf 1022435873407041568) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476770955) (lf 3359091) (lf 11476770955) (lf 11476770955)) (node (lf 3154485291) (lf 963882476215304220) (lf 3154485291) (lf 3154485291)) (node (lf 13758980237) (lf 7822338323837052616762) (lf 13758980237) (lf 13758980237)) (node (lf 7584210991) (lf 124809066037336) (lf 7584210991) (lf 7584210991))) (node (node (lf 83417800140907063963435012) (lf 783720902222528556) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524526761) (lf 8855274911780210950174) (lf 97318524526761) (lf 97318524526761)) (node (lf 134704738771093) (lf 1135020364117262414) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007269) (lf 91268994875406) (lf 2007269) (lf 2007269))) (node (node (lf 102264984453258) (lf 1035930177937129530) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227823600260169882) (lf 8855364991469339918380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51132995575837) (lf 1022401787338113038) (lf 51132995575837) (lf 51132995575837)) (node (lf 3547567) (lf 891795195900248086) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3457359) (lf 13154107460) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 810743593928343580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 8412670159695316156468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 893003) (lf 15235055652) (lf 893003) (lf 893003))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020201997) (lf 1026937269984591900) (lf 3020201997) (lf 3020201997)) (node (lf 12322920488879339946054) (lf 8486457139288823463994) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040714415) (lf 5682263784414951669772) (lf 16040714415) (lf 16040714415))) (node (node (lf 84023517438318590189256710) (lf 95666437537838) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550840499) (lf 1026907583170691102) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 9298185950421209350228) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089207) (lf 5903633724897170210836) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521677) (lf 1026937272199315540) (lf 51129505521677) (lf 51129505521677)) (node (lf 3557138461) (lf 1144008871808548908) (lf 3557138461) (lf 3557138461)) (node (lf 52232641437727) (lf 1022401787740766228) (lf 52232641437727) (lf 52232641437727)) (node (lf 3195157) (lf 120956614574106) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1368199) (lf 3473755) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 927840484519739420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 963872580610506806) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 1022435874480783408) (lf 2056431) (lf 2056431))) (node (node (lf 1187857) (lf 112159246352412) (lf 1187857) (lf 1187857)) (node (lf 34637904994343) (lf 1080989262411497500) (lf 34637904994343) (lf 34637904994343)) (node (lf 1974477) (lf 9371972912422530613306) (lf 1974477) (lf 1974477)) (node (lf 958547) (lf 8117288045344570212364) (lf 958547) (lf 958547))) (node (node (lf 2214797333) (lf 837768495797583924) (lf 2214797333) (lf 2214797333)) (node (lf 134702591025301) (lf 9297942734051098345516) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549287205854937112) (lf 1035953265466703962) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 1108019664322756792) (lf 7010555462912068419604) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 52231030448159) (lf 131950455947354) (lf 52231030448159) (lf 52231030448159)) (node (lf 34638576148527) (lf 1035923578652377134) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 1022407285433204758) (lf 1859747) (lf 1859747)) (node (lf 3178785) (lf 120957017227296) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253509) (lf 3457383) (lf 1253509) (lf 1253509)) (node (lf 3288670245) (lf 126450682740764) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 1035945568885194806) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 124807321206846) (lf 7315693613) (lf 7315693613))) (node (node (lf 1450129) (lf 774706006386376734) (lf 1450129) (lf 1450129)) (node (lf 105015105872015) (lf 9371720695450234617886) (lf 105015105872015) (lf 105015105872015)) (node (lf 1744981) (lf 9298122895628379537484) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 6789077437138304417806) (lf 2023603) (lf 2023603))) (node (node (lf 7969822190145161576596) (lf 116557158711350) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 8412553061706957799468) (lf 1515577) (lf 1515577)) (node (lf 1777865) (lf 1022399588180606988) (lf 1777865) (lf 1777865)) (node (lf 139105000063196) (lf 84672461881366) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 105014166282395) (lf 1144046255673950320) (lf 105014166282395) (lf 105014166282395)) (node (lf 516129) (lf 9298086850338686091310) (lf 516129) (lf 516129)) (node (lf 108203214782563847118798886) (lf 1022421579353014298) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457327) (lf 107763280150566) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 8117450199120411656248) (lf 1204357)) (node (lf 10625473221738958618640) (lf 94561624227868) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 97926681079912863791333380) (lf 7600977391653600460852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175145191) (lf 1044959918857977888) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 11611234467) (lf 1135019264605519900) (lf 11611234467) (lf 11611234467)) (node (lf 15906480325) (lf 8855355991966666555450) (lf 15906480325) (lf 15906480325)) (node (lf 8523735119) (lf 120952923603036) (lf 8523735119) (lf 8523735119))) (node (node (lf 117110136283283) (lf 837764097751072812) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833297) (lf 7896134291938117009438) (lf 132503030833297) (lf 132503030833297)) (node (lf 8117540287063797563540) (lf 9298194954321929224270) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549845) (lf 828740403070435342) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214830107) (lf 1144016568860000314) (lf 2214830107) (lf 2214830107)) (node (lf 1024059) (lf 954857685043019820) (lf 1024059) (lf 1024059)) (node (lf 14832804045) (lf 1022408384407977998) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 7010483408616565243930) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3473749) (lf 14496284760) (lf 303109)) (node (lf 125905692565667) (lf 927837185984806940) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 8855401024664405458996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 1022421580158320678) (lf 909387) (lf 909387))) (node (node (lf 43433863667727) (lf 3539327) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390243469) (lf 1144030862041055260) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197967) (lf 8412679170193105797178) (lf 13893197967) (lf 13893197967)) (node (lf 1657386792662171696) (lf 8117234002149041668108) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 118208171548823) (lf 954858787440328750) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824083) (lf 8486529181489698734110) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 9372026969911710318676) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 82473304375316) (lf 17114783959) (lf 17114783959))) (node (node (lf 6241361941) (lf 1135023663390621780) (lf 6241361941) (lf 6241361941)) (node (lf 11658900732827557789724) (lf 9371972904725949218860) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 12913288357382577635358) (lf 1022418280415428628) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3211543) (lf 8117360113933724549152) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598023) (lf 3162463) (lf 598023) (lf 598023)) (node (lf 127005338443943) (lf 1026919677798285340) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047159881) (lf 1144016568389681206) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 15235153968) (lf 1859755) (lf 1859755))) (node (node (lf 2214731789) (lf 117656804573212) (lf 2214731789) (lf 2214731789)) (node (lf 91276186993368266130636814) (lf 1135033558256893980) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1974417) (lf 9298239979323086733370) (lf 1974417) (lf 1974417)) (node (lf 974899) (lf 7010555458514021908492) (lf 974899) (lf 974899))) (node (node (lf 5972959257) (lf 954862082686615559) (lf 5972959257) (lf 5972959257)) (node (lf 9002839869819446395028) (lf 810742496966901804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384981) (lf 1135039055815114842) (lf 14564384981) (lf 14564384981)) (node (lf 1024123) (lf 101165002326036) (lf 1024123) (lf 1024123))) (node (node (lf 34636696870927) (lf 1035953267681312868) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216672815) (lf 7527109347266800336942) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280612) (lf 1022425977131155478) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 96768029491236) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384593) (lf 3309929) (lf 1384593) (lf 1384593)) (node (lf 7046832169) (lf 918836583665713180) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 126450683035702) (lf 13758980291) (lf 13758980291)) (node (lf 16980517101) (lf 16845881406) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812127763) (lf 918821194462494750) (lf 1812127763) (lf 1812127763)) (node (lf 8781442908838841073806) (lf 7896017198347805163550) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133264076869) (lf 9298185946023162839116) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 82472901722126) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 126452763508790) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 9371783753541599313964) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357961242) (lf 1022408384273760268) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529086) (lf 8117288050842128351254) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 87421577519247) (lf 783713199668314140) (lf 87421577519247) (lf 87421577519247)) (node (lf 466993) (lf 1035923578652672046) (lf 466993) (lf 466993)) (node (lf 131407143297191) (lf 1022438072027676698) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522871) (lf 11140841510) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 127555697705016) (lf 1204359)) (node (lf 2617548835) (lf 954857684640038940) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 9298077846437966217268) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175145189) (lf 1022408385884373028) (lf 16175145189) (lf 16175145189))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452171) (lf 113255738097692) (lf 11745452171) (lf 11745452171)) (node (lf 15906480269) (lf 7896134307331279798330) (lf 15906480269) (lf 15906480269)) (node (lf 17114734831) (lf 16846127196) (lf 17114734831) (lf 17114734831))) (node (node (lf 7822230218758660702340) (lf 94566926204972) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1080961229026328720) (lf 7896161313535881281566) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002018649834291348) (lf 963886874530332756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443416757) (lf 107761669537806) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129237069845) (lf 112159112249420) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389091373) (lf 963864884297777196) (lf 8389091373) (lf 8389091373)) (node (lf 138553297895628) (lf 1022425976594284558) (lf 138553297895628) (lf 138553297895628)) (node (lf 3195149) (lf 87971265249306) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3490135) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 1026916379263352860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118211393151171) (lf 1135006070466101300) (lf 118211393151171) (lf 118211393151171)) (node (lf 614443) (lf 1022435873809694758) (lf 614443) (lf 614443))) (node (node (lf 96217938911371) (lf 95666437472284) (lf 96217938911371) (lf 96217938911371)) (node (lf 792728653582860428) (lf 1080981565829988380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071970524325265550) (lf 9371909862027747311674) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194289) (lf 82472767504396) (lf 16175194289) (lf 16175194289))) (node (node (lf 963853893275631750) (lf 1026916381478387758) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825639461) (lf 9298239963929923944478) (lf 3825639461) (lf 3825639461)) (node (lf 972895731106496662) (lf 1144031961552732246) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577667257) (lf 84672327663636) (lf 16577667257) (lf 16577667257))) (node (node (lf 18144022454287) (lf 1080981567239487574) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341791) (lf 9372026947921477763116) (lf 4228341791) (lf 4228341791)) (node (lf 1810593) (lf 1022438071625023508) (lf 1810593) (lf 1810593)) (node (lf 3326231) (lf 101165807632416) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598041) (lf 3375461) (lf 598041) (lf 598041)) (node (lf 1035920284480454790) (lf 1144013269854748700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012103) (lf 1080977167783411766) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 1022438074040942648) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715087) (lf 125353386082332) (lf 10805715087) (lf 10805715087)) (node (lf 97318524510375) (lf 1144052852273938460) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107603027) (lf 927853679464792140) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 104463000387596) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 1026919677798285319) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930775) (lf 9371756731943835041836) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777879) (lf 9298240002412830916708) (lf 1777879) (lf 1777879)) (node (lf 2072827) (lf 990873288190951444) (lf 2072827) (lf 2072827))) (node (node (lf 52228882882575) (lf 1144039658604183652) (lf 52228882882575) (lf 52228882882575)) (node (lf 140200551866543) (lf 837765194242801710) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108474179749) (lf 1044959918186889238) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326245) (lf 11006623780) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1646761) (lf 3506539) (lf 1646761) (lf 1646761)) (node (lf 15637749927) (lf 102260621656092) (lf 15637749927) (lf 15637749927)) (node (lf 927853687049044106) (lf 1080989262411497526) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 16845930564) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 86870344810526) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 1026907583170396190) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 954876376740692046) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 84671925010446) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957989897477251090) (lf 138547525812278) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 3959840795) (lf 918828888023990316) (lf 3959840795) (lf 3959840795)) (node (lf 1810525) (lf 1130511268005314572) (lf 1810525) (lf 1810525)) (node (lf 140204511772910) (lf 7010555464011580047382) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 7010483411371519295630) (lf 918821190502694940) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1441185969377509408) (lf 8855473078959908634670) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 8781695141208057757862) (lf 1044959918455324698) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440955) (lf 8117423173124600873008) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155659) (lf 3350935) (lf 108863462883376) (lf 155659)) (node (lf 855771350710796430) (lf 1026907583170199580) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13624729795) (lf 98962086740020) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 1022421579755667488) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812062219) (lf 3457393) (lf 1812062219) (lf 1812062219)) (node (lf 15637815465) (lf 1144016568389681180) (lf 15637815465) (lf 15637815465)) (node (lf 12249124504285601153036) (lf 1144046255204073526) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211047) (lf 15235334214) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 1144001175697211422) (lf 14161240211) (lf 14161240211)) (node (lf 7583703087) (lf 7896044219945569435678) (lf 7583703087) (lf 7583703087)) (node (lf 121510599237781) (lf 9298122896727891165262) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852564533) (lf 87970459942926) (lf 7852564533) (lf 7852564533))) (node (node (lf 86871821664394) (lf 1026922978548154426) (lf 86871821664394) (lf 86871821664394)) (node (lf 1126004372998078618) (lf 7896134299634698403884) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398229021) (lf 1044959917515800588) (lf 51133398229021) (lf 51133398229021)) (node (lf 3195139) (lf 8117423158830949711894) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3490125) (lf 108864805060676) (lf 1597579)) (node (lf 8338730055520019054755) (lf 1080958476085461020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 9298086853637220974644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8855486620552901755048) (lf 1022438072698765348) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288703013) (lf 1144027563506122780) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 9371873833230728282170) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 5460875833932270125068) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447000599) (lf 1135001673158066220) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 8855401012569777553438) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1080980466318393428) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 120955809267726) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214830101) (lf 1135020364721520718) (lf 2214830101) (lf 2214830101)) (node (lf 368669) (lf 1026915279752085548) (lf 368669) (lf 368669)) (node (lf 52232909873183) (lf 15234875406) (lf 52232909873183) (lf 52232909873183)) (node (lf 3244303) (lf 104463939911706) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3359067) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 98959670804508) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 9298239976024551850036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 16845684774) (lf 1941707) (lf 1941707))) (node (node (lf 7600842263877932630150) (lf 102263507337244) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1062946280693858444) (lf 131948912263196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695889) (lf 1144016568389943354) (lf 1695889) (lf 1695889)) (node (lf 974965) (lf 84671790792716) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 1144009971924451374) (lf 2214797335) (lf 2214797335)) (node (lf 101716973740181) (lf 7895990184446622285868) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 9298239994716249522262) (lf 1777753) (lf 1777753)) (node (lf 135256306680024) (lf 87970862596116) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 52229017165847) (lf 1144031962157006934) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228243487) (lf 9297969756748374245422) (lf 4228243487) (lf 4228243487)) (node (lf 1876195) (lf 1022401787874983958) (lf 1876195) (lf 1876195)) (node (lf 3408159) (lf 891800693458386976) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1384583) (lf 3359079) (lf 1384583) (lf 1384583)) (node (lf 3288670247) (lf 117653515976732) (lf 3288670247) (lf 3288670247)) (node (lf 1908937) (lf 1135023662652096566) (lf 1908937) (lf 1908937)) (node (lf 7584194605) (lf 1022435875420307518) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187981) (lf 138547525812252) (lf 1187981) (lf 1187981)) (node (lf 105015240155279) (lf 774706003366477854) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 9298113888429124780108) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 5682272792713718054926) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 1144013270325116980) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123407855654) (lf 7822257251347178405932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777877) (lf 9372081028500401651824) (lf 1777877) (lf 1777877)) (node (lf 1139548161054703836) (lf 7010456384819777716246) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86441664369572064459407374) (lf 1144040758250029158) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139650796044446) (lf 8855355985369596788782) (lf 139650796044446) (lf 139650796044446)) (node (lf 9003074083391570215076) (lf 1022407285701640218) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359023) (lf 101166210285606) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548899) (lf 3227973) (lf 11811930160) (lf 548899)) (node (lf 2214846481) (lf 1144001175226662940) (lf 2214846481) (lf 2214846481)) (node (lf 1613893) (lf 8486340042399976734772) (lf 1613893) (lf 1613893)) (node (lf 132506789404901) (lf 1022438072430329888) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624254603) (lf 3391859) (lf 13624254603) (lf 13624254603)) (node (lf 3959791659) (lf 112156226453532) (lf 3959791659) (lf 3959791659)) (node (lf 112713566560397) (lf 7896125300132025040954) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 1044959922616074328) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980732527781374738436) (lf 810742499852582956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524526737) (lf 9297996769550045495326) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510330671253) (lf 1144027563506221134) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007253) (lf 7010555459613533536270) (lf 2007253) (lf 2007253))) (node (node (lf 837756402512576650) (lf 1080966174076698682) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 483381) (lf 9298086849239174463532) (lf 483381) (lf 483381)) (node (lf 68725718556701) (lf 1130488178395004942) (lf 68725718556701) (lf 68725718556701)) (node (lf 3383707) (lf 120956346138646) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 120959567364166) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 95661135872028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167501956) (lf 8855392017465150701620) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 892971) (lf 16845668388) (lf 892971) (lf 892971))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390292645) (lf 1035944469373550620) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920488879339945998) (lf 8855392020763685584954) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 5903624713299868942348) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546404981246148614) (lf 95666571755566) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170915) (lf 1080950779504443422) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038389123694614) (lf 9371972926716181774420) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023655) (lf 6789077440436839301140) (lf 2023655) (lf 2023655))) (node (node (lf 6241394717) (lf 1026937269984591879) (lf 6241394717) (lf 6241394717)) (node (lf 8389042221) (lf 8486529189186280128556) (lf 8389042221) (lf 8389042221)) (node (lf 69825364418591) (lf 1022405086275698708) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277077) (lf 10335535130) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3490139) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 954862082686615580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 1026922976333217846) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 1022438073504071728) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 113258757996572) (lf 1140973581) (lf 1140973581)) (node (lf 26941189316623) (lf 1135032458745249820) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679505) (lf 8855473085556978401338) (lf 1679505) (lf 1679505)) (node (lf 958515) (lf 720652912501719052) (lf 958515) (lf 958515))) (node (node (lf 3825410069) (lf 918833288956182580) (lf 3825410069) (lf 3825410069)) (node (lf 828761849185206420) (lf 9371729710346070769708) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12691760790363645214744) (lf 1135032458745249882) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 135255501242552) (lf 8117360107336654782484) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 17044242358287) (lf 138547391594586) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576148511) (lf 1080959575597170734) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 1022408384944848918) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 10738188320) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384581) (lf 3506535) (lf 1384581) (lf 1384581)) (node (lf 3825541157) (lf 131948911968284) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 1080981565829988406) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 138001460740158) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 783713205641134110) (lf 1204243) (lf 1204243)) (node (lf 131404458745999) (lf 6862972508620426952734) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132995625029) (lf 1026932871938129996) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056419) (lf 7010438366023221690382) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 117656670355510) (lf 1269787) (lf 1269787)) (node (lf 3825655861) (lf 8486340038001930223660) (lf 3825655861) (lf 3825655861)) (node (lf 1777817) (lf 1022401787203895308) (lf 1777817) (lf 1777817)) (node (lf 1139548161054703836) (lf 6493974572352735019030) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521357582479) (lf 1144052852743716988) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228325425) (lf 954858784554647598) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563297027211302) (lf 1130507970409906202) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522863) (lf 108862791794726) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 107764488110136) (lf 1335429)) (node (lf 10805829785) (lf 837764092583575580) (lf 10805829785) (lf 10805829785)) (node (lf 97926681115941660810297348) (lf 7896125296833490157620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404841) (lf 10738229280) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 12550774955) (lf 1144026463994478620) (lf 12550774955) (lf 12550774955)) (node (lf 13758931085) (lf 9298077849736501100602) (lf 13758931085) (lf 13758931085)) (node (lf 8523735087) (lf 124809334472796) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136316053) (lf 918828890909671468) (lf 117110136316053) (lf 117110136316053)) (node (lf 797232803100295312) (lf 927828390697353246) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9003002018649834406036) (lf 9371981930616901648462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980549813) (lf 101164599672846) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129505521691) (lf 954875280114745420) (lf 51129505521691) (lf 51129505521691)) (node (lf 3959857181) (lf 8412670155297269645356) (lf 3959857181) (lf 3959857181)) (node (lf 16980353237) (lf 1022418280012775438) (lf 16980353237) (lf 16980353237)) (node (lf 3260681) (lf 7969714100451206758426) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3490133) (lf 14764720220) (lf 565253)) (node (lf 125906229436579) (lf 954858784151683100) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 9298122882434240004148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 1130507971215212582) (lf 909355) (lf 909355))) (node (node (lf 81604190059559036492267526) (lf 86870478536732) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304007577765) (lf 117653784674332) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 8486466146488078221370) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662138928) (lf 666609716973174796) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 118208171532435) (lf 963865986695086126) (lf 118208171532435) (lf 118208171532435)) (node (lf 837768498751226002) (lf 9298185920734395400222) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 118211661586583) (lf 9372081013107238862932) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 7969687075554907602964) (lf 16577781975) (lf 16577781975))) (node (node (lf 6241361933) (lf 1144030862511161428) (lf 6241361933) (lf 6241361933)) (node (lf 1564735) (lf 9298194935630231552044) (lf 1564735) (lf 1564735)) (node (lf 12913288357382577569822) (lf 1022424877485293588) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227927) (lf 792721501656055840) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204817) (lf 3318163) (lf 204817) (lf 204817)) (node (lf 127005338427555) (lf 1035926877187244060) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 1026932871938015286) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 16845766704) (lf 2056395) (lf 2056395))) (node (node (lf 3288473613) (lf 8926216220) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122169894) (lf 1144040757645852700) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080977173958426768) (lf 9372026955618059157562) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 811091) (lf 7231916387398939181068) (lf 811091) (lf 811091))) (node (node (lf 5973155865) (lf 963869285229969460) (lf 5973155865) (lf 5973155865)) (node (lf 1098977826827436180) (lf 8412526040109193527340) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441764553) (lf 1144046255204073562) (lf 119311441764553) (lf 119311441764553)) (node (lf 1040507) (lf 104463537258516) (lf 1040507) (lf 1040507))) (node (node (lf 52228882915343) (lf 1080989263820882020) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823216672799) (lf 7600896323561772761134) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076771388835266596) (lf 1022435872735952918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 7231952429390097743908) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646737) (lf 3359083) (lf 1646737) (lf 1646737)) (node (lf 11342766245) (lf 927843783054671900) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 131948912263222) (lf 13758980235) (lf 13758980235)) (node (lf 16175177933) (lf 1022425980218163268) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 927828393717252126) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651726) (lf 810734800385507358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51133264076821) (lf 9298239989218691383372) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 5903651735997144842254) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 131950321729590) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716906541208) (lf 7600977387255553949740) (lf 101716906541208) (lf 101716906541208)) (node (lf 104576584825608357357895706) (lf 1022413881831981068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902398014) (lf 720658410059857942) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 105014032031895) (lf 810734797835190300) (lf 105014032031895) (lf 105014032031895)) (node (lf 466977) (lf 1135002771931217966) (lf 466977) (lf 466977)) (node (lf 135805189808295) (lf 1130524463084568602) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309881) (lf 8117396151526836600880) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 107764890763326) (lf 1335431)) (node (lf 11208532131) (lf 963864884028997660) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 9371864822732938641460) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638241481) (lf 1022418281489170468) (lf 15638241481) (lf 15638241481))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 1026933971449659420) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 927843783860142138) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 127558583386206) (lf 16175194319) (lf 16175194319))) (node (node (lf 954862087049461892) (lf 1026915281966759980) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1080961229026295952) (lf 954849988461625374) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 9298122900026426048596) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 891790797853736974) (lf 2023543) (lf 2023543))) (node (node (lf 1946378253) (lf 1135019265209892940) (lf 1946378253) (lf 1946378253)) (node (lf 8389091357) (lf 8412679162496524402732) (lf 8389091357) (lf 8389091357)) (node (lf 52232909938767) (lf 1022435872199081998) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 8117360110635189665818) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3178841) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 1035923578652311580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486173379) (lf 1144013269855060020) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133264657432618) (lf 1022438072832983078) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113810124955787) (lf 95666571690012) (lf 113810124955787) (lf 113810124955787)) (node (lf 1062946280693907620) (lf 1135024762163740700) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695949) (lf 1026922976333479994) (lf 1695949) (lf 1695949)) (node (lf 16175177961) (lf 6493947545257412608012) (lf 16175177961) (lf 16175177961))) (node (node (lf 963857191877664902) (lf 1080959577006932014) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825639445) (lf 9372026940224896368670) (lf 3825639445) (lf 3825639445)) (node (lf 1108004270019068054) (lf 8486529212276024311894) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16443580633) (lf 6493974571253223391252) (lf 16443580633) (lf 16443580633))) (node (node (lf 34636831121435) (lf 1080981567373705302) (lf 34636831121435) (lf 34636831121435)) (node (lf 8523341883) (lf 9372080991117006307372) (lf 8523341883) (lf 8523341883)) (node (lf 1777825) (lf 124804502634516) (lf 1777825) (lf 1777825)) (node (lf 3162395) (lf 8117423164328507850784) (lf 3162395) (lf 3162395)))) (node (node (node (lf 79791760605869320014184452) (lf 3391845) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1035923583082487942) (lf 102258474139676) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646789) (lf 1135020364117164086) (lf 1646789) (lf 1646789)) (node (lf 1941613) (lf 124806918553656) (lf 1941613) (lf 1941613))) (node (node (lf 11879456911) (lf 126452897726492) (lf 11879456911) (lf 11879456911)) (node (lf 105015240155307) (lf 6420241643651337650206) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107619411) (lf 8412643151291691417676) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 120955675049996) (lf 2056437) (lf 2056437))) (node (node (lf 14563877015) (lf 1035926879268028468) (lf 14563877015) (lf 14563877015)) (node (lf 31339772698647) (lf 1026915279751790636) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 9372026978707803340900) (lf 14564384921) (lf 14564384921)) (node (lf 2089211) (lf 120956211920916) (lf 2089211) (lf 2089211))) (node (node (lf 52231030431767) (lf 1144039658738401380) (lf 52231030431767) (lf 52231030431767)) (node (lf 140200551866527) (lf 8486340039101441851438) (lf 140200551866527) (lf 140200551866527)) (node (lf 130307497435301) (lf 15234940950) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162407) (lf 8117360117232259432486) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7379454317793767374980) (lf 3285391) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879653541) (lf 1026922976333217820) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 1135032458745249846) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 1022435875957178438) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 86870479028254) (lf 10403111059) (lf 10403111059)) (node (lf 3288719405) (lf 1080950779504148510) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726246480931749908) (lf 9298113889528636407886) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566565) (lf 6493974567954688507918) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590957989897477251082) (lf 139647037456438) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 94905178124557991190806554) (lf 8412634126500250615852) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398294605) (lf 1022425976460066828) (lf 51133398294605) (lf 51133398294605)) (node (lf 1148555360443678910) (lf 8117360108436166410262) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 720663361889681550) (lf 927828389891653660) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4765294659) (lf 9298194936729743179822) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 16845586458) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473723) (lf 855780692532379696) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p28453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa493c31513b61bbc373864d0dbe1b143a49161050a03b44a6896500fe422402785fb124e278a010c0210b9e133426285b90ace268421489a9136a10442d2857f205125364a68965807a00fc7528e2f0ba239f24a6c0ed0dbe1b9c3a4828522c201fc844864d0dde1b9c2fd804f0ec2249c1ca898c924f3a9472385e91d1124561258e36862b276c37786e70c9a1b7c60683150c3a1b142f087490bc60a14076803f00fe249c3b083a9074a0e5448a823b1299249e3b0899307220e3c493823b12c90c564ed864d18820c5414286250d89276e37386df0c4626262328746862b303432c8761062a262466589d913b601fc07382c322c526263b08e57072a0fe44c489871c364566075807e862b30343b0831507520e545b68989130e456218acc0d0ec2332c4ec89db00fe0c548b1c3911765310637386df0e92398c1fa86c31cad303637387610dbe4584606874b1cc605a41fb8e1a981b18741ba8c0d19960e3c6204c0d86ea18741d283951819458637386df0e8e05ac3a44d058b421694682515f80be08bc8aec7d70f25456e2269156a2b30c5403f515780be1e5c43f88430aa5455619c8376a2a7012417d49df93ba277c03f515181c201fa0c5c16b00fd06260c580230311453e2d28d06a29b0c4435082f68a3b4104380862d0ec9145628a86e30a39452e20484010a25440e3af86ab220542c63ae90b0a293225c41c514790b620ba8a2c16b050a450e076807e9007202c4015141911221b289fc4410bf144f633390cea17b171485e513b8e421a3c3b9513981be031289bc4330bd544d630286b2a267118c03f505d8ec21dac3b686e520b944c63e687bf91321efa84dd09b00bd1fde42b87f6a25f137c29551218aaa4482896c6890f1d44ae3448772a25321ec31f51278d3a1df2892c7350ef9448e2199030913f1d5439187768f131e2444f50d58eb211bc33790d4a1df0a6c32e478f8eb222a43c790eea243138429f511f8dca1be428b48478ec20a6c1ee86ab070a1bb43c2478f908e1dcc3c786c7113a1d9288ec8ab108d43be3ac85770aea18d487747798eae1de288dc6950ef1446634e8782a22f1c943bb48a98eaa22a4456878f0f12227442485770aea18b43668764a22b03fc0a051138e2a145a2a1c4e309ca00ba18ec76107be1e1218cc31d00ea0c6229ec5430dd614f23bac6970eae1c941ea8774a2231a7c32e510f88f611e4017510d8eae1d943f7910b8eae1c843478774a21317142f751078b921a9422087370c01441623990daa2070f743bf510184fa09dc2f148798b92173412d48778f1e21dc31f484f8c7e0b5c43c88a10fd11e2e3c5884ea1ff162487d50fd8cde161487dc5a50eae43ec3b2889d0f1e211c4549056a1f7169423886950eae1b1c366877320be15ca23bc8a1109111d623b8475005d43e63b9905fa0be212287bc02b030d102e04c840b020e00ba87ac683057d43ce18486b2a1e3430c45750ef8da61dca876c5cb0b9a00ba875c7230b561dca874c8a5104b222441250e78b321a043b650e58cce11b404e8486a1c7227c4508882a1c340f444050df8cce42fc35990dd8fce22ac44050db8d0a423286cc46f0eae435286bc4dd0afe15ca86ac8ad0f122124454878f113a16143b286cd0ae5434e34490d18eae1dd2867c3090d6943362e387130cf6178a865cfc31eae069476e50c981820a6c1ed82f6a18f0a6c17b50a58b8e19fc84647efa14a22a23c6c78d0fdd42e63ab828d217143161fa8366a187225c43550c185220b5a85fc28d06020b5a85ec4330bdd42ee072831ea1730f2417f877b21460b5a85bc63f109a222443d50b585220ca41bf50b389b614a23b9c7570ee542c62cb876ea15f15cc24390aba156211a856c8a9215722ac41050a985220c1c16b50a7908e4296455889c8fdb22243f650a38fda222445850a18196032401180730275427e12c86a704b9427602682590d4e41ba84dc87f0f2d0d662008444869f00f413b821f048105fe1a786e506b105f644d87ce81fb05fc003817c81f703f407d86faa1330cb41c2509780761c3c3888120a12b00ec0b1807ea12717cc22e9080a123087c11f508f8e220d4a203c04f080e11cc221508d8ec20a5c32e508b8d4a11cc32e5081809a4202844c04d04f601fa843c0f9023142161f186ab07cd420e07c81630231420612e802d088d41fe0b3821aa0fb013c22e807ea0f71d841f350798b921d7c39986faa0ef1c441ab507581f20d2408c5073815202ac838c685057d02a601c80a88faf226c3eb506f84ee013410f825c902f226440b506d899201fa835c75d0cf61c4c3b450698eae1c941eb877aa0cf119c03f47fd9122225c3fe50658ace1702831c0f7023d21f6413863f0f1621f2830c6ad09791fe645587f8a0971d5c194872506fe412c3ba505f8f1222b282ec6490709416e1968356a0b3171c2f047a78f6e22543d350578eae1a5423887730da615ca404c78d101141562308746a0a705dc1bf50518252078a20ec41d005d413e11d904d8b8e10942f3504b915a1fee45087faa0931d5c42388490f1e1e2444e88ad0eca18a43b950478eae1ddc4568789109211bc33890450dae15ca822c7570d2e0a343ba90438c7e22b44508878a0831d6426e85810ae540fe20084570e1a1c3c215503d915622a23b7c7150edd40ee03980790641) (ReplayFast.packedGroup 6 0x460614980e101ce0bd483782c0a2ff1b843748746a2fb0254062517b8092013417a51798e1a45de2e385e30e920a048595175a2ea16ac2d88b28a2eb2c642d78d06a2e71c3430e8746a27f1cc434f85c90c2a44fa8b1d16322e3013c29e516fa0360fec7e7516d8e421c8c6a1516b9e360b3c7f545e18e1a41542f051698e6214fc371874aa2cf1cc438785590e95459609a856322c9458e398853d22c614fa8b2c7310a7a14fc22c916388121112717c59d0ea31c3c717474f8e9e1b743a8488f8ada223a80bd017152a339c2c18cf0a2c306440d28ec2a2bb057c0ae874aa29f1bb437290b38e8e1d240b58376a0f7158c29e501d803600740c35017a02e16342c38d28a02f2acc2bf8ac88ad71c3c2b587469fdb40f442e4e738b8a1a4c3948e729d2723142c7896c9ce7092c2f649279302162c4c1477f807600fc3bf482f8dc614c43a543158b92249a030c0610ea60c54417898a934f0f141df896893170ea41ca89128fe7225c3f98368905f3a4c0308315053620ba41cc3c512211dfe2b3851480c30c54010806110721ba44c5877f0dbe269c739498b8dd2449c1f2486d88e2410241cc0610caa0c54749882f807200f41d48fd9058a243a030c31500423a4c41c882f0ee2018400b806f134e09641f289271fd621b41ca893090db0e544c5824b12d120be41c803f0c7e018400b806f04b2249c41783c5079224b2417c06100de005c12c882f1fb224aa417c82f1fb2257a417c6970e42442c458888910da3f644ad8949049620ba7ecc03b007a3f4241ccfd910721b7a7ecc839007600f44b38fd18e22416a749c3a50629249e30a872f124d3a267a38ed103323e7273ec6151cc71a6c3624e4789be16842ba4e23911220b24d3c3c9077e24c243dc5a10ee521ae27c914e8fd70e844924315862a1d4c49283a112c621ec43587ea90f71c441d089628fd71d4c3f5892490d700ec01e905a8fd70e444c84753807200f4188829305810c5618a861513c225043498603007e18fc4ec85c3004221ec4bd8729049617b443588970fd6388c4d3892505fe1d4a711c94100d600e401e806f05fa0c5c16b828b058936e6192836f06cd1ff63fe86da90f70f2443d872d13dd1f9e45587e6934f00e401e82c6862b0c5401e8e2d062a00fc31f89d91cf6174475142e185c20b9c1c640a380be398c051487b876e0f244f7877f8d3a1dfa18ac97b062a00fc31f887b13b1249e34d85fa90f71c444b1806d007a00fc037836f06ee40747ec85d1202d0c56010831513de20e63969126862b0c5426289a6905f170c01e803f1fa217b42e88fec8ea70a3416b4315862a16ac4e085ef8e6215743a343158d2a1d5c01f863f13b2170c18a869b0d4227844a0872107921dec45888af1112225c43688390bde1d1c2ae87531b7117be493897b049617ba18ac6950eae13344cf846d10f612b4415882f112e216c41c88b31b721d1c38f83150ef536e62a3855d0ace27044d98723216521ee21889270e8e17e42ae887a924f1cbc398887b93c21d4e21989c08c7f171c31f46f390d6225c415463f8e1a18742f04315878a25ea010c659062a249c010803d00721b0c16084cd0c7d1b7e1ca89948c7f00ec01f86150b861d7c3a986f10ec21b7c6dc866b0de6273c4f7899113c22494237828f0d1e18fc43d8889109a131471789a71366169486b4d7d8ab214ea379c03b007e1bc43b086df0de638bc6be48639112218a6dcc981133e0e7448b4d7d93060e7448c46f3807600e401e803f0de61b7c2088d7d1b72388c156834306ae243a717c5670a3137863af876105ce0fa26e2c68f0bd51e5644a879500bd276e02f915d045925964308897114525360ae807e92732594326874a925f20fc3d9c8990f65223e2b7807e8f2f4504426464d82ce2532136c8a1111e1b6a010c3150042249c312860313b61b0c49784d504da24e437386df0e961bfc33485c30ea61bc484a85190a2e103c2be85d310c2225c451876484db1b9c36f892f0e961b0c30a86250b9e395c749893900fe42540a1837502ce05746e28e1b1bc200cc06c80431c8e193412e834f005a38bc215826d1cfa114427c805f0f2e21fc421907a8c9b010c72b80d90ebe1964326876105ea0bcc1f381b903f237fc75081910a4624543e8c2150fa21eda723c75f0ec20f941f98e7492733a4c72b86f10dce1964326804b009201340278de11b52391c17a8e890a820b3c2928938a29f41ec08788410f5b226c3d6507b88a2154a731c98d0f2524be3618745125e03ac731907b1cad24be3a286c30c4a398c72b892f00fe05a483dc3fb1c3524be32680490cb2013417a804b1cc6395c6f08da91c8e0d7c167892e922b03c40964021924e189418a89db0ebe1b9c36f89150e96008475250298ebe41ea3cec15f027105f60be879c9d4b15bc71bc4d500fd00864e8802113e126d61b488af12fb225c3f94915924e1d144be86150c4a276c26a891502ba13144da8ea098830e8c1d38b5a936b1bc4373853f136924563af86590c9a01fc844804913e20bd448a4c0d8e0e224644b88910db51e8e3e688990f451f4644a87d0936b1d7c4d08d591a36167c6a549a19342453c69d49a18b4216ac686497d8d86249a4a1c3bf078a314a48ac75f0ec20f944f1894312fa0f2448a47ffa2821ffa4c6c89b0f3925960b4894d81d2)) (q (ReplayFast.packedGroup 6 0x103c2088c7d0cf641622b1c71320b10f6639880790ac61d3c8c1874a8677320c57f83d92336321c19d813f18de16bc8918f9118ee44ec456847709be470429290350ace319443391c6a3a3165421284e10aaa1c64289433b867631da857c7130cf642ba8e7cc850e16437e86f84df0af62234237857d18b247363408766a397024406251c98b8203ac26b51c7897e31628cdc6ab231d0cee3ac8c830b8a466c39891670aba321c632874f231a1d2c39084dd0c0610c437e87110e161c344498c09190a31f4434866910b60cec13651c5a342160c53751c38ace1d3a8e0c727116222bc8a09149112614a430191bf8a8e1d3a19dc33b0ba946f63559124a24731746418c6f0892448a8ddc6ab0f0546e686f8574a36f19bc3b251b58cfa1c648d3c42520b10f6657f83d9234e31748d8d1b12367465464351b18b36436686c8c6ea34f469c57f51af8cf642c28d6c66f0b0a42fc8538764a357038406450b58d021da22cdc6a9224912c6340859b0ecd0f665e78aff0962321c1ec90b4a17f137c2c2882d88de15ca258cbcf19062bfc396919b217e31bc3938693016a10cc258882b218620b42f551a998ba469e2d38c76a34b2f3c57f877d0d52317405a8f290192032c06e802301223f3c09c8faf03763e42122c27f0489468e1438626a34313748cfc4710ae5467627e88331095466e39a855d0efa46348b486a9233311148cbc02b027146562d48c76a32703fc09c518d8a7a14ec2748138a3071c3431351818e0a459620885d2a2c31aa48c7482d8c0620b289bc82b229214a2894c5810a39445e1468860a1bf05cc53750d98b4631da86bc401088d42fe62e90b98d521df2857d0af0ecd42d61f59024a15f16648588c5918ca31dc433c46f10cd028e01880a2a1431d64857507580924632839c30f2301415e03291649d4b134c752451d8eaa1472829c30121bd412e01c90728bc3171c2f04e478e4e44da6e2c6972171245633190d89157169482b48a18eb6414a44dc3d1209522662e29182905f1bac417489783524582170c76105c122560218914912717146e2464d850a1932446c7571c8d22260ae8376910f1a3485f487f809642821e6c3cd216921d63ab911690cf1d6486b485f82c641d22e9c5c30ba50436019810c8bd717142f5422f806a08ba118c035046108b601a822c882b00dc20a4413806e104a20bc037082d027e018809e814300c4050412f808604ba096c043025904c602181308257010c09541118066044205bc041016d02e602080b8849f0114127424d808a0932089c0330225106601b841884a30114128410f8066043a21bc047086d10e60238438886b011c21a47778eae1dda2f6c5c50bd9208e450882290b7228442f479991561e6240dc8ab10cd204643f88108fc721fc3f147d990fe1f623d0c87f0f411ea643f87a8901f21fc40d480b912a203a3dbc8950f6d1fd640587f48f97202c3e5483d90b620f241bc85b106d209e42d88268f93216c3e44861911244a242cc889110d20ce44b883290af225c4304807900e2162429c80710a520564038814908b201c422481f900e207a42ac85710e91f9642b87e48fb7215c3ed401191360042406c89b10191f0644d87c08fbf226442a479b91321f7a36dc8930db51e6644686da80bf1e6c02f47938f32017a3c8c79300bd1e1e3c8805e80231e1c0085191882219ac382848901360b1411485d6909322b445088490af5446e3ab911a86ff1d6c1bf47658eaa1d923bdc7570ef515de3ac85768af71d642bd45738eb215ca2bac7590ae915e63ac85788bab170c2ea45d78b86175a3cec04b0f3944e6024913880431d74010514d8526453288cc75f2231449e3af9126a24b1d7c892509d84ee427284fc04d213d1dbe3ae876ea203171c8804359809e0d6287ac29721e9432635690c8a22b012c88a50e78eba439a875c69521d542663b09098a12309dc84850838076420a849c27d2125421e01d908684b3013412c425b809a096a12ec04d04b909860268260888f013c2234445809e1112221c04f0885112602784488f031d7c3c047838ebe1e0a3bec75f0ef91e163af878484bf013412f423f807a08fa1c6c76107191dae3ae876a815f00e405740ab807202aa113c5cd044d10362e5840c823f00ec08f411b8076046a08cc03b0231031e02480c68197012406546018b921802831c03b20c504ee025813a827b012c09e41418096050209fc04b027d032602480c88187012406140c580920312056c039015902c601c80b0823b00ec08e4139809604e2090c03b0241178e2e385e28bcb171c2f245ff8b9217fa2fec5c90bf917ee2e485fa8bf317242fc423d807a08f2122c03d0489090601e8240848700f41214429807e10a2213c03f084d10b601f842c885700fc215442f807e10ba1c2c76107090e1e3b0838687131d841c4438b8ec20e2a2f3c5c70bcd1db63ae876c8ed31d743b447678eba1d9a8bec04922f918fe339863e8ea719e43a94879809a21e281fc03f207d20ee15582a71da520b63968c6f0e9e1d242a3870f18ca136c294883b111220b4259847118ed463e3af872d0ef946360618093012b025432e518ba3160c1c1848b4ca317300417f8bbaa313111c2e584090df5461e32a82a1053e1bec8c2c4e709d200ba435c151006e21aa8c1c68f0bd945f607084b522f9) (ReplayFast.packedGroup 6 0x150c28c52a78c524342952c08701714a8e73f8e3d0bd23a3a950c4f7021d4a7e8c2853e91271c8488590f111254a76084802ea1af115c86b529b843a08b294cc2b5047d4a5e1c783a10746285a94ac2e701be0c5a7d4c38b1f520e1a949c6550df54a4614b928924994a3e0b28120a51b0a5c1c4528b875a2e82944c6e507154a1e19a838aa50b038c058528382b604fa940c10d24ff1eb43da527d8116061a93dc091030d49e606d80b09e03073c78052778e2e0cb43b48649071549d61d38ba8a4c30f0c930521b864a486a939c38d066a0502917c66b245d49c63d087aea4df082c1f38f94a4db289c9278a58a4d701cc18f5269881213aa566c6111599499e08584fea4bf426c92f526582de0e2a931c10709d6009c0c3526182521cac92a525f9086153a92ec70b0e8d461e8c38384a4b71c2c3b452598796494a92bc0ff027549561b7832506d1494e45988a70ef21ddc31486c70ec94946328838ca49f1c5c926c6830ed147de2a391f6a4971c7437d52498d4a1cdc22085f8a48f08ac38385d4a48b0f5c43a52438c7a0dfa920c6970ef148fe38b8768a47b1c2c3a5523b85260b0a91cc29305ed48de149865ca46b13742ba52338e5a48c62b38746a45f10442eb522d84760d5a915c36d06d1475e38d91d68fdf1d943f78776a4531c6c82c51b98e1a46e28f4c6390ae521fe8b3855910fe47a2913c72d0f014896397860097fb1a5c5fe522382b204e2910c32d0715487e11d85e2a43b092c16b521b8b8a1ca44485219865a0e1a90bc33304b14856454877690ff01c443f51178d32445a909c6030bf5413e38c904ea423196c161512f82521cac897520f82be04fa906c7cb10a1482e13d825e96b32d641d883ad17752d6662383b316b1482627085168837106c2895207865a0d4a902c5b1240947f60ad8138a3e308ec8ecc67f0bcd474e3168764a3931ab432e5195852e0e128c0c32d0df544062e386fa9f530a6c1f54c878f1622cc3bb4c77915a1e243b24c6f8cd21bfc3b24c65852e426262ec29f15ff0a842a14979811a02a219dcaff06764804643919518ee25e48fe8afe92f30cec9008c8715fe46544bc4c5984660afa628c4dd190525e663b9181190a0cec9008c8715fe0f2c4bc8c5d1f52227c6378c5118ca160488049798e5e473c9008c8712f225dc23890fd223631644568477208231942b385950e8e1d2c2e0861b01d647160b3807ea307161c2bb518186762bfc63b872f239e25e44bb91c50d4a460463285970ace17043a3874b098e059c30d807ea3031cbc85a8c5909ba219c426884b10c645248c08747230617e42a3855d0862476463786c70a51471639791cf216a48046438c5d238a31942cb85672391471634a872f216a31648e284dd109a1e2c43188b323021d1c8c1854723b21b1c8e951b98e5e47c239fc6a50dc61b7422085f90e7e14ea8c0c611230219ac63e51018e5e137464191b90e4631f46378611088244028d3c611234d48161e5911aa407101421352018e661a8c3be51fd8e1e1c2c3868c65190a31f42c091b8a0931c244484c838e02160428e90490ae622b48fe4c5189c20cec39b844115fe320c2ac91670ec21504628815d02ee04e407f8dfea3ff40f42b991fd8c6a1dca8fdc84d10c6174a8dcc70509ba19a43b2889d223a46e28fcc7470bf2151c2188528a303180c308918118f947de3018746866f009419b4c838e5e172422084e122ce156464151f58c0610c42fc51f18c2244062fc85ff0c821a9c88091f104b147ce35385f8a3e3087c2f151ef8802110a8f6c825106947ae2cb876aa39f15b430c8746a38f138428951b384fa09628d2c8a70ec9437e07d83470231320e37d854102022f3a40ac4f91ec10cee57f8c770676317486f833b18ba31dc6418aff102a31bc8b08c87227622b47d48477239d0cee63b8aff0b4e0cec641881518de10cc22c9030a24711dc2b950df8b4616a4637859b190d205619d856d00f61cc48c6845d0e8e1c443858c09190a0ec4537405f8826205402f50d98cf61c4c3b345e18c3e1782211c67d0846416243fc7310ada01f403d807709c215ac83e84630a8221fc3a850af85360bea2b1c67b0ac53f1e20891d89f1b0244061487f81ee04e219dcc8315fe3e3419d8c6f10fe321c89d88ad08ee3f1c642870b21be31da7e3cc8322763f1c891433b9f1a0cec64187310aba46948f48c87227622b423b8fc7190a1c2c85791e30e8d3f1e63b8fa9a1aa471a7c6caff21b20cec57f855d236647a278fc0ff179f057409c487f98de320c57f9161233631742248bcf086602d478f887f019203748d88f8d1f8e06ec7d451e98e62458c0ae813923cf46348f2c02b088946963988aff22c246f462e8bcf234a02d403980c91e51478e144862690df0a5c1c54869850a0dda41ec47109be21a44378477228e20f42bd84b3039e14ba8f0ce230959477e1358794a3bb058c08c51db85360e128d8c0910195469e33e91a6a35303ec08c433b95fe46a48d8833aa367166c8d9516fa2de403a19dcc8306760f646378727235215bc8b0874f206a321c301868f227622c48a085eb0a4a3e440ad8159222a3f3c7b08faf032229ba8b2c66b22c947662bf919d10cd475e11d8350a3ab22b423b8866a3530cec57f91a907b2448a8e9c3cb0ef54706208902a8a3b11dc3c4851ca307))) (q (q (ReplayFast.packedGroup 6 0x485c42686630eb21714343886105160e2c1c2910107be28bc88a89f50252377a90bc7610af641040b78a3707161c3c94951a5865a28b415383a51485440639687590c421d8437d838b0e2205bc516857b145e486c425487f86c2291439a8a3b0c4221bc1ef89f52172480443f8a35146e169c153922b2342290c641c78b0cc64692437c7350f01182613886088e7f057409f436186c228ea1bec3a914210d861538a4306fa1884331836119061d921b0c73f0d1222f445f8761113a40f443d8a3906c21be4375886f147e442c1db918690df1a241538a43113a40f443d8a3906fa229442c8663263e49221b0c689113a40f443d8a3906fa1cfc3b08361147e172422092490d4a1cdc30086fb04fa485a1b0c86f146e1374344889d207a21ec51c88a52282228c39f87570c421d842e287212216224419183610c0a28f4398910090df0df4344889d207a21ec51c8555225221bc51f512988821cdc29d486f90de442a641c585097e28ca43dc72310f50df61538a430cc628d498e9129147643ec9158a3709c228e439190eb09b2188464190fd14660df451b5129946a4c74344912925f61dca894d321146e0a9c521931d115a11dc3c4912914754c862b382a71486198c9919320a64b19fc1615323854e290c2be90fb14754c861538a430cc61cfc98e86890ec2145c9908a3f0b921cbc37d80fb145e0cb439291dd0ee61d34458860310b21ac2990c73f0a26145c1538a430cc64c743448761227622c471188590d624c843018605147a1d342e386fb01f60cb48ee53218d62181451e8731084a28e4519843308da12b298fc6030d611cfe97d873f0e1e28da98ec5a514751cfe98e82a71486198c3448621263e1d9445288a3113a450481e90d11476168426e90fb147228d499083610e7e28fa1b0c7570c42171444c889106c228ba990c603249228fc302870d14794c7e9158a3aa63b0a9c52192fb074a28b438e8a3b18a228da845c5c92115205681688152069413638c904ca6371c441968350a6330f1486853178c0a1a1c879531594724c4e2d08a3aa62309fc18b522b8b0247ee52182a78e160a9a8f5c0ed062d478639b85f8a1e7199c87951258d3a4492153c2a70ed141569018427080214ea449c5a10b3e29148b08a34854f42d4519876b147611bc8f58a3709ba15f4310865f0cf619d451e8a4108220a9c39687310e5e291451c8a3f0b4218148fd857290cb218c42642a7a3d628dc85a8a330cf628f420886750d0628443b5865f147611bc2be862111260c6480182a70556175c43284888ba7174c48ac48310cb209c4324893885e118c82a46cd8a26145437584e523ba1d2a310c6fd0c4228f437f8705148647ac51b46c98dd6138c3a384630851188637e88bd117e1b24519867d0d9a290c3808703146e28b42b38595084a144c2f3851509ca08dc31046cd8d9228cc37e90b48d931b248358a428d931b2451d46cb886643ac2d591e111611b263808a370dfa1b24520861d2466131452290fd14691b262c2846f0e0228dc2b3866f0d9e1b1c36686fd1126291439692330e96180c3088a2f06da28fc34386c90ae645843c08a35076e167c3588a39110a138429f897d02460da2364c703145a1b2c364884d10b22184359828b07520bf49818a1091271b1c87e8689146a24543808a370ace1b3c36386fd0b4228e439884e10a7614fc2188441024628bc51f83c521a2224c457860312fa48ac3a6530f8d9e1b1c36686fd12fa45241b4852b06da151c3a5530d904e222a985c60305fa1aca97ac4250c7d21be1e28a2e86fb22b423b88af0eaa22f445f84d90df2138451c8a3b0e4616ac238857b02de21bc5168aff14624bd41be904f1122170c51e4aff8df24b8457f838a90df0e641d78a3110de2842827c685209d4c261eb9050a5fb180c868830925fa22c2983c32d260d188608b84750c414c1e82d835102c6046a982c5dd0a314c0e11d867f057d216e42d88829fdb3fb42e95301a07a434248ac9150ee5188633e84a520b2039c310861f00fd4bfe1d28a2ca5fb216435952fb8e4a28ba97cd0e10ee54bde2f49038a5eb28c41ce8a10a43f19fc90f52f38e021d92978c62500c201fa94fc029004604cc94f52ef81f64b7a976c34104594bae0ae87430e7a4ba609e92e78206040437d52e58112036c05480ab2562030c971c4730d5a457a912d2250c4d128e25184910cb94b86199829f07154b7e0b0811aa5bb1f6c40952db8bd2093a000c00101414b662ec849508511afe014802503191aee35f86bb0cb94b5e0d2810e98ab0d2408e481f903e1ef23eac3c907760f0462a4609808a00d410e8609049e1e6c3ea87870c1608ba96ac46708ca01f403d83770e221d1a935c07924d54b4e18f8285050e1d3a968c45d08914b3e36e86eb0a2d4b3635583e10f05457e34292368c1300d4304860522bd4b2e947811b0e2203ea964c07d063d4b1e34187170ecd1276246849d0cb9142628085090df5041608286faa58b03c408752c3821e49fc44a52c1844209022edc5db04814afe13b8258a57b142c08d52bb8a6604f295cc70d0bc54ade07c811aa56b157409e52b3811602aa3d2c98d0f491f0e086927f0259141e283811a8f6f03d40bd812d0f6e1f0a958c08901b60312957c27f04814ab6140823ea26700fc89952ab87ca03041f352a98e3a) (ReplayFast.packedGroup 6 0x1fa25ac4b5097619729b9c6a90f094dc6202842ca02f405c9b893730b1e162c5475373a6e22aac2c88ce4a6e316242c0858515154dbe292812ca6db03cc1a0810ca6d701dc03a842b005a09029b4c0f3033a054427b9063a0c6043a283c1650a0d4d9e01280c2a6cb099410e8230a6c70a2414085e2a6c313842ac870f0a314b0e0a280f103a60674961527fa4fe043a833c0ed20cd4d7e01b845121354d761a68511243d3ab60d381951d594d6e38b871304814d6634186e10ed14d5e0d581951add4d5615f82c501ca02aa9a9c5251bb94d0e04890ec9c3f4d0c70f83431b694d460a280f102554d3e42c884ca69b036c04480c2a69706ac6bc5349807a00e41625347810a027a957c5c70b9a4aba9a2c15901ee046a9a1c33f067a36c26dbc49b0155276e10e89da9b5b069c0ca8dac806700cc01b8db6a683037c173831e84eb069c13a533f8036018c0554e5186924202721c089018d09d60d58d6a84cf09d472882671c8509d613a826b1c614cf63dc812ca6771b0c8f153399d2e065c6fc53378b7a1d9a99ac15b03e2086a999c6e10dd21d2a998c5711bb14cbe0b08120a65b052c291932b825a24be497854aa65303e408f405382b2014a0bec17d042942062e385cd21014c9e01180aaa64712e42225321828e04b298ec0470086375298ac4fb0352293a989c6e90dea14fa97fc63d0af14bee73d84f91d214bae2e385c923c6468c74648c19182230c03f52bb88be10a2189c31305121b12934c35f1b9517ce01d85f2a43f058c0904d358b8e17246978d350c0a34c2849c5c70b9201a403386269cbb39746c181a51b7939760d481ad1ad5393e29c874c9313383c72e83fb1c9d17d674c81970be91e6e37486e108ce26223c3c79b0f0d420614082409d1b386473083fb1ca928e67418e8d0a4a376a4aac3110d8917de14483768beb37f474c81a9035a37046c385f381f2022c87645398b8e172429bc07b00f2189a20bc71b243d000e02180031de90156320864905ed000e6d48da7008e01147908f0d00aa17cc2fb80030e8e1d2429992ea80ab011478680471e4236a46d3805504ba00a411280030a6e420409e40038e1e000a088c15f257501560238f2100fa01e402a8f230a66111c015813c80ab0114786827b04fa46fa029c0f70231000e29c80471e42000c81f8f1c800728e477280471e4217d42998f230a3e14e40228f0d09f2000c4aa84170b9e0d3c78485d106823cac3a08f16800713e428f800300a6015419c811120c71ec4422854a947314e43889062935f10042154417800a014c02a854b082e257640888428beb14e40228f0d008e3c848498f2b12ba3c8c4d7807b00fa04f401480f70bea09724d7c95d1e46011c79080451e1a424c79589af25fe04f24d7c539008e3c84015802901ee111c2facee5008e3c840228f0d0bea1b74388903f0e1a28e478e8f0909f217444d7495d808e3c840228f0d21263cac29c815f027a03dc388903f0e861c347728f1d1e2e0d3c78483410ba2257229cc0451e1a011c7908da91b4e14e40af853308b604f401592e70bee111a29cc5391e0e011478680471e4247ac0228f0d008e3c846d48da724d200ac014810104ba14dc03e8446a4d3056c0228f0d008e3c846d48da7027a04e429b81f1044a3c6c12e827904f63c4c1f78f168a73011478680471e4236a46d393130a6e4bec2fb92e724d21bea29bc5370a721bea989c0451e1a4c4c0238f21044a47ac12e531384f209ec78983fb1e2d4bee0228f0d008e4bec790508180f601e484052fba1264bec97fc15d0e9d4bee09e909300521d3c949c27b04b9492e07b8159027947ae2f985f70e8d46ce10f823c89631c542584a3984820d3c14185fa86670ccc14f8384946b18048d985f89467179c14190588d831a14162462182ca421a260c0dd1f190df636086bd0cb9081e0258049040d0d861538a432496291451783c50c4228cc97d8875115a47ac51c8a3b09be11dc1b08a4106fa05bc2bd8471098228d2310c66f0c42161451d4621a3d628e4391862125254bee8f59314a5274c4c3f7524d89be15ea925c361148248ae39691268ba710442e951eb86c229048f584c5146947ae8f58a45054e290c1b08a41147643f42668a32a42f1c9486851eb86c2449452051a5805209028bbc67524b5440618a8e7d04f247aa723c70b24993176339870d0c3a45da3e2c7a90f8928de33a923e945b138492548bf87be4462449c57b0f1622cc875437d91260a5c1be489387160cb497f487f8b8a391a1b0ca3b117e224c43f86f909b20d8452286210ca21aa451a84710b3e169c51c89f509c20f7c1538a37071a290c915816f0cc61d94508d0a70af122fe43f86eb06c21df4522489390fe1bac1b08a451126284444e911d114645244528859054e290c331887f0dd61be426c8361148a22f445f868b08e215ec820816f146e138462e8a39071a0f7c51789f50e5604a42978431086628fc351931f0bf128461538a430cc621fc1b08a450c421d941d483a50b0228445168a37052e426427084e507be28e4517814113ea04a47c850798eca429c8cf431d8d520c726efc85921e521fe51d8361148a1cb443f8471112742e451a487f86c229141538a43147621fc51c8893234a377c51f90790e224bfa6efca3b10fe28e426f82a714860d84522872d234a)) (q (ReplayFast.packedGroup 6 0x6c47968f4503ba3b8a754cecf1d52077475d543d82c64adaa1dc3a315f1488614b9220a87313742d384710af550de34586b489430e9c57542378e3608da247c48f09421972a15c705082250aca1ac4dd285d50ce398853ea86349aca09519190c620948c8542f88de15e2a16c08d01554d569aa808b0589216e42d86b2a85721942eb542981ca02c2a13c46108554c26984838aa84b5064a11c3a707462d72a10c68d0d65507e308941d8e5e17ea11eca33047a109a87bc02721ed506e1ed9400a8332974a0bc3a11455300e2c18d58977b01dc03d821a969f300c5a78bbc84b709ec12d53c781ce4f1aa0ac6051ac9206e40d8880a82703a410d4c0386120bfc6014cf38b1a160c6794d5389ba15e26a2c04b0092081268bc0ed06412d3e1838b4e8bc7354c6a2859f1a2d08f6519807d08c608f42f154118d2210cc41e9108a81f009c275540d8eb21374136441d8182080a11bc67d20b24ae411b841c9467179c519823c913f0f2c2d7889ea8170f14209540985360f6c1c65407879616a43bc512390f6137c2d091231159501604580ae90ef43cc43b8880a55b0cb4a0280f920b64ab41a95405865a4c1c11f80790502046c1a954039fb60ab476e4c59852a3162a00c29b21314ffe78b873f1de9024e8d880cb01260e2a09dc0f702754ff633486ff0ba94dbe346936ea7f70a6c1968257044f08cc113506d899e41b29fcd38725c14f5e1d183a114394eee14986790cb94e4e22e8442a26b0c1c89a5387804a00a40c34e3789a638da9aec6051ce54c161449304a5e3188c97851878ec2461a63bc66318ed25760b1935c8d9311444ae411d82c60472280c5010d9120f62d3883ca313013c8c450a188de42829b7c66327ad4a7e07a93ba8fa303d43e850698b5e41a2911c06d253d485e07b92228d971a543654fc78e0a3f1a1ecc07b07b1414e3469052946b1a8c51a44138d12485a0a7c4550825044e0a78112a2b3012c8ac536d829e4db221bc453086d46ce22b91b2a5db052c9b743138cf20c4a96bc14d25ad4b6e13592da84df09bc97651cf8e5e473a28ec5810a391536072854c8a93057c2a452d988ce4b6225bc45d096d125622f84948bb70a0c2ed52a9822a4aa29bbc281270d4af60ac9392a537059495e529984ca4a6a62ac16318a921fe348887ea3e309fc94c51a78e1a469a44cc721113122560a28894879b1d6c1e6485f8076217a518c361146147be04493768083058495b40038082000a4d7c457135d390e06d8e42a13b1c6c8f8464588ae47ba010c6450041087e10f909c86b3115c1ac5091807a42429fbc6ad01820bea51ac73314693c560e181c71e2931de63b92168bbf0cc42ef506382a2418a9fac31124754fce2d28576a7e3417c3bd418b850a062a2fec6a70bf94fbe21480270159153613f82b50641152629a813c86cf09b43f88366869b058c090834d069501762a4805d0a994fb607380b0a7d31c642f252dd88a6174405580a908fe0a8c20c92dd27d14d769ae834aa7d707d48e55229847a48a411f53e984d6174410e822e8d3f1a7c18f52a18aba14f2405c0f302a20674950441382ae154a002c03710161e540028412a7cf03949e341138682044a9f2c0e709364aca9f1c0e1018d419e1439066812f026404b865c8be3026423e44b78be212dc22253b581ce4ed22efc32f005d125624a85df08514afe10f92bea7c31a7c23986770cb94f7e337846f0b0a120a8acc15b22b125764ae8412a3031d848c053dd8d560f843c253db81be41d29ecc46d09054f5e18386b29a1f1b8c375874a905f14f4398882f0a7534262e585c90dea1ba429d8b2b88b2111258dcd0916562c6c2cf8b329a13343c68485a71a79343e2d685a31a1d4f560b0821a85f319d485842f185f2194417853d38d1a0b629e8c70b0ed54c263248766a0d34c243e588b520d149162d79244a79f172c2e3842aa79b1c9453853cb81ba472a922d24526121f2445953c981c64f1e04580a8a78b0a4444d52c5828a4b12083c443011e111a082c10702094f0e04193c2a09b19f482653c3819e0282159c2b30cb9003e007822ea78301e403a821aa77f087412653bd893a02aa9ddc0d10fa1005600e801502ca119403f417d82fa02829dcc45b00fd4ede22c84b9088517e639785f8a76b125c0554db78372086a3e9d09b0fa60852163c0e71b6d0af615e8649058d4aa6011801d002a00a495453b38e761bea9d8c81f08714c163a282410bb64c122a7c5250a9d4ebe0f592e4a75b008c054495d92ba152a9d5c46308554ea622e8446a74f038c05553a58802115c21353738e6a4dca3e8c14703761f4409653a3851201fa9d0c27b06ed495e0f49256a73f020c06780b8a73b187433986c4a737116c221539981fe04f29cbc08901b602aa9cac3ff0a4e10d29c9c0f703f604ea484c28320f9241e484890700fd1aa63548782a723149c961504b8116412a9c7c015003a01fa9c6c013003601fa84bd09702350d2e07d811a868b0d2c1a286faa717120405053898232425e84b80faa70f0d14120411d823a0d1c1a686faa70b131c44751b38802435c221808f8d4a17ea046c08d011e197213bc27723654e0e0e792a4886f0ffc2f48436a70307e47c652bd81f24af29bfc59726fb1c543b5537b82be495a9bcc9ff140a1694507537781b602a29bac03901c6) (ReplayFast.packedGroup 6 0x1b6c42553db864a1c241364fc5aa023f1298cd12527b53f166498ca1098a208a4aec7252631208e667866505bb515ca84875d199e0b7439887150e1615748739507195a1d1c3a58c931502330423784dd0512180c2de84670d62415431388830b8e11dc411895d0af2121c0c98fc4aa13515c2be95078e621c2c2ae90d90e8e1d2c23391e2a8af515c66854798b0233029edcccf2a02324ca828cd10cca51e45ef83070e6a42e4650846d286e220c66088230f121614241840f27b5541639a95038efa190492d5501a8ae439c66854ff8b122a029edc3a918de0e945b78cc9213a303a16ec2dd199e1a243468cd328f22f7a16ec2dd17be1a5c8928cd285bb51e46698695098a3282111c27904460b7412c47158aaa13842cb87150e6243648b387470a7611648f149db87962a1a34fc26513b502de04180b681bf037c9ed869f019153f609f81390e624b9a7e4d0091ea213e48014fc59f8a3f2427c8f46a9f7058484343f387e6404aa7cc3a315b953de057940505420e2aa7ac02300e604628e4c29b2391229e3c588a6a9e7137c2cf919ea9e30e4c1c88a2aa9df14542718428a9db11bc43050cda19a09dc2fd5499904a4f7a877c76121dd10562298414a87f0e54a1f522380ca488a7adc7231eb51c6e2e3871aa45f1c1491751d38e42474a9bbc701293148de3ae9236a2cb1c148b24cf58cc633d2923c66d248d48ce3879232844308849bb476f8d061dbaa75d4eb0afe163452954eb9832160c52554e99a76160c55f4c0398062b72842c77d210a1e02a71c07b29c5539e26e84db1a7951d633d9474a9cb0304830487d88da21f2a71c07309ad538634386b0a657021c99554df881e180c2b147c381e21f0aa1bc665286d53761c9839515b9536e515924f14b9536633a876ca9af00ac08d54d587260e3c52954cd87260e3c52d5243880210a23fdc7fb08ee490a4aac6790d422552995c1cf0f6d4c2e34486b0a607052c995471d882e4c2c98144218e3a144c28b84212999490e921857aa9a7193c25254d18e2e1daaa5cc75d297147568ea877aa91752f42d2948aa99f012c09a8e36a99b045c03f54cb8d5a48e2a64c5af1a75200e14986a106220bca400c803116a20043c584df0b421dec31a857aa98f14fc39b8358a98b1a8417a54c386b21462a17c587285d530634a8c24a97b1a542d2877a9eb71a542d5877a89e31a5ca5e44ef89e213bc7ad42b785260bd2157c2af056e1972a5fc19f1da152f634a8bec89fb170c20884fca78b1a5c9e25325852e4c92a5dc297062d18ae26e862aa9731ab491b51e18d4e4782980c40f27b11d9608081408eab19e4362460f8d36183a315c5810eaa18ac31893010ec917fe30185fea96f162c95354b58cc61d92a59c285212910f6196835701f24c1a206c43d081952c601f8039094947d623686b123ea12b2739d2e702811ffe2c792a6879b0f343ff8e72a5ff057409e460f8ce6183a953c68918ed3c560ba92ff06fd228684c8649247d1ff63ad828f08da3c5231cc63d0c721ff445047558eaa09b444888ad11464a9a31dc3cf065205dc31d54af8d2e52b644694aba0be21eaa54c68910f5529e04b818ca91f1d643b988af291e22b2a52c08b274d528e448884b0ae5528605982fa8c1f183c362545f88e2517aa4fc6510585527633c82c0a54f4a9c3b2549b8cf20b0a8e9c68f2211354e23b878923a6354aa4cc58b236d525e1f3820b1f85487614682ff2439525601e803b06ad04ee0ac813aa9270f24a464f7da3aa1dda787cfb31efa070c78748a7914e46da427c5c50d26092c42750f9a1f2219a815cf5f206613e481554918b4a4682a47c89123d311dc8f44c518b423142a46c69721a14c06980889ca917417c8cf50ef8d4243ba9ddc6a12775522622e853ca90f14fc29e84e7088952163af86ab21dd4b2603b92c8a9070c6480654819e323e1c0e18fbea8ff117c217528181e20514940547d87ba476a91bc68326b248daa10c307284151ee230842e90fb21f49ec54798e6a4f72a3bc3070d1a1ad2a3ac03f007a179aa39c7350a753f1e26e8fc6a8e31a841f5546f874a0eac52e542ba8561292a24c7010eaa136ca24417182ee05c4565486d8b3e21b2a36c3c1146110562e88414a56b15bc95a4d538b02354aa35c70d146551a61059050a8cf10449ec5465865a502220ec3db0839518e37286ed0e9951862c0858f1595517e34c8860a8bb01340278600a8b7196c16047e3849a1f8c3dc47878b02169c8d0471b8e364602195c36906d60cac0228787049d516604280d5032605f2940d2810255515e1d58a80a8931714a24545580e64c9a07dc0fb023d20de382866510b645922f6c2470bd91b6e41984fe89fb13f441b86daa8a74474a1a54518d161ac2a27c08b031951360ba9434a89707b410d5213820a0632599c1751665221e34687ed10b2221c90990f2a8931c9c44854478fda216416b86b32427091c9094227865e089aa22c6a30e6617ea31dc75b1096214444888030c760dfaa21c461084d50d62bf9434907b10cc41e887e844f0a541135441807a00e415e543f87260e44514418f804e063aa15c4c9085533d6332866119e9063e015818ea45b1c6c9164f838afe50aa796c07900e60c5a0f2c20b016a169c0f24f158ce22182776cb3d060e2bca771cf151f06072c7764ea99d52)))) (q (q (q (ReplayFast.packedGroup 6 0x24417a83ea817b1b843218769051200cc29c90932a9a44cc3a286f50ea237ac69b83ab156900ce99d86230e8a17242e6828904ba1bd42e385cb099a131426a84292a3602f44e390950ea200cc1818305049631a2182c5c70b96188c26684290dea0a2426a85c90b9a09743a284c52a3602f44e390950ea237ac69843038b8e172c31184cd08521bd414484d50b92173412e8745098a546c05e89c7212a1d44ab04033806638f47188e391c7636cc228804702a213e45f8855306060c1442149c78b92012c4bf89e7128e4c4c12589c71c7a373c2928e3a817b192c144864309aa19548bd80bd06ee28dc97840bd8b96188c32586f50512135432a917b212a17242e6825d05e60bd426286e90dee1b84036915d2ac60f9c0fc80bd2539558e32a86f707b6472c1c5533b8b8e1724233933aaac337ac5f84c699bd631a2aafd38d015155762e385cd25ad556e2f992fb871654926f5d2fb1b850aa66f38deb055235ba18bc06f00d60c5aaacc817086918b6238862caaaf125c21444478b92172c2998446aaab38742e88e38aaa7056c10d55518b2a10a2a0ad4151ac1553e2e385c915ae1814568554d8b8e172403bc07700ea189aa8dc5c90b96546aaa5c2790641552623093ce9a033484680859f1a554b5e13f823e9cf3389c2e88e78800f001c96b534381fe4d0aaa3ce591c920fec703525d8aba4972aa2c6490ca21b12aa1d5431f3a06847685543832e06b47635541aa823d1c0d68eb8aa8306a4aa0515188ca45427eecfdd201e0aa477051d38cc643ea89dd13b21e2474aaa0c1b31da154fe1e4830720013d2e115810b1e9554f61d783b3118154ee33f8611257154e62ac8746aa6f188c312807eaa6b184416e46cb88da1b2a399c6a30e6651728e6c70b239954ce2389122aa6318542fc54b1a29a02cc2574909807a2422a50c45b022214cc01584429b731c941e28db8a83f0f1488553b9a83e19fc30892bf25714a2629085251f2146de05580b10cf20232862c14b0f6d21c602793b88f1b1a6419483b90e56092c85e88710f1a1fd4860d0c52181460e32d864929611e5e12394a08c6f1e5c85e42db88de460a16ac2db0c6e0b521b3c3250e120dbc1b348018d060a5c94487668ff716148db437f8b42137c40087fb06fe22b431b877aaa5f442c8788898aa5b1164223552b8e4616bc3bd50bd8e4e42f2824c7210ef521de26e904888f711ec05f84bc8c5b169c2bb448b8cce21da242c48b0c5a12124b2d37712ca48ba519c3d1082509ee38892bf04b209ec1a844038ce60ccc87791db08061b9451950bd8d2242f29f9c47127e54a1e08f9329250d48b639285a92429475e910832d245a475c827943caa53022c0174c87990e15daa93c69707921deaa92d4dd150e0eac66c43558e2200f401d8354aa471c441a8834d06ad2b7e1848adea0e30a5c83855218b02163c55b551f9e2e3e140e18fbc8d3f011434f551d89be05dc2bd41e783ce15ea9ffc0b502524ffa0f3c8510f96079aa8dc45d0889543e2e1950ea7eb19e49fa55198cd241e2a8bd0030ba23f529e5c1eb279554560ad853eaa270f549534b1daa262c7c2d08b1caa2716a42d78d1c860b0c1484d51ffa23a47faa88d05f2289543e3369116aa1b0f2c1e289f89bbf377c458550b87562a2aa84c3cb0fdd21d61e28874a4830f24920525383124acc14b82c2a0831604820878b24a521f6208887c9e5b3cb409f550789ba10442bf84fea237169488d5501904a120a874c6610b161044874937698a31c8c62854ff8d121de283cc4dd0b0241e2a70c60510fd51e62d39078907b1c9c41e545782de15ea540ca81236d4fc607684d6a1d343a49ec53a38c0a22149b7534f8c0a5382853d435214e4dda6a9c5811aa54c66023804523a549c633b90eea28b1a542d287729f8b16849f8888c99a711c47e241e5878e0792667c3df0f01226e147889a9983159c387874a996f01ec03c86270e9d32b622d844699270c1ca1b4c0f8ce618749ce91730bc245143a440e981d20c82585d27125892a06871947685bb0b745858c0f19a63304540818902e6324c7d74ca188ce4e8a649c5a30b4e32dc2cd8ca0981f0b745858cc1150206242d481731f5d2f7e79481c31f2120862c3882096df161c89142dda8ae303c65682f9199e0b7465b8cc116de334c3449501192611bc891858715012dbe5b7916119412dbea2b8c0f195a0be466782dd196e4c6466990b1259a33043418bdf0b3e2dbc18c8301201d4c6616e8cb728ae303c65682f9199e43ac45888592a02324c38b8b6f0d0642c2607d457181e439c6494c0f998215fc23782dd196e303c667922b098a334c6508fc58d2a448a607c46f05ba32dc6078cd319a31a248914c0f85ba32dc966916117be328418394f3269e50da411c58d23812086338809d21411c5e18494368e2b1c8c89546db8b2a4192244c0c120c2130c22342dda8ae157439882dd1992439c649917310450b7666082dd19a219a498c8cd31f8a53fc87d42dd85ba0be438a42dda632334c7e28cad05ba1b6c38b90b5249e324c5408b6f08da19ac208858d013a1224410911d2922330236dc6db19590b7665682dd0db73344a3c86692632334c7e290fb19810b766078cad0e164c646698fc50db6197c33a82dc8db71c1485a8767192615f42088a811982042c2d2886709ba) (ReplayFast.packedGroup 6 0x117c6988e771aee0a241fd8d788487380473d845f014639dc1818e910b8e1724121862723c6098c0188d311cfe05542e385cb1cf6117c21493cf09da1724133804522ae113425f83591c95099e71883fb1c65090e73d845f0b8e172c266842882fb1344aa640a38b8e172c73d845f0852133c37086e91abe181c74886f50dc239ec22f93cf0a2e13b42e385cb0852380469886e90b92028c6c38d77147a115402480b323121d346c0909506e6014a051c2671a62380473f8e9102aa171c2e58e7b08be10a423f86f50dc24f3c28b84ed007e17242e6803102fa4c4c86b8bf125e21e44051898d054602849e18081010a2374876811501f2090c15448dd8b8e17340338049047e381a303ce911c02171c2e489471482012c0278d5b11be237446a82f31d1e14943038a3f1afd290637a86e11cf6117c9e785170dd252cc3a64a3f928e34c474881550b8e172c73d845f085211fc37a86e1279e145c2768e010b9200c406a817d2626435c5f892f10f22028c4c682a301424f0caae80851c0e0d546f9417d9a6203540aa8e7b007e03dc0ac8bfb027202040dc817c947b195432582fd05ea171c2e48d871ad235d41678a3d147e18142668a40a12713348495133851244ca957cad5155e16045624dfda5522aa26decdf5032236f26f9cdfd0b9237cc6f38dc7006a09c4021925f0a3e149486b8df097f7012c5fd4e4b9cb60fec7254d819ad236046b68d7f06aa14946b781bb253939fe06c80d51aed2fc65f88e7f08aa3a12703d2af263a36946cf8d931ad2362c6ce845502aa09c406a8e06a5e3011c0228e3aa55f00d40188d729d1f3a3c9a98e84a5535484a74529d81ea4c0a934c3bf05b934c66988e18a4af0a2484a51a38b8e172c23195512755462625c8358a2f7062c3a45153828a1f0a698ce7b0b8e172c22f93cf08523a34698508181d6086a839c5710a4e1eda746c6e90b8e172437084cd0b7e478c3a54e778b8e172436191a29c93136c27f4de39bc6067c6b84e398296381e292925e9c0b3814670858919b938162c385911a19380673d85c70b96117caab4dd78ace55226e8ce971d02149c6ec4a399472370e6e185210a4637526e1ce7f0a4e375a6dac15b24ad21e602580ff10f136666d78e0f036635c26afc8430e991e963d2809e9ab71ba437a8d358096013c2a04bfb81ee43b25e4c1ad028e08521aac04906a92ee62e485cb2a5921e62e685cb007254a2172c27905ca21e259dc0e31667059ca2549e581ba41fa4eec3d105b90d4e37b86e106a64aba4e3c2ad25310936134835f049925fe1e28bc8817b012402682fa806725fc05e803306b60fbc72289471ca902f605e897f8c861b843b48c89075629ca4a3c5c90b9a09e412e485b90b60134325865507b6454c42dc6f712fd0e6606e93d486ab00ec2e685cb012203e4017417182e22ccc507403380663982181c5c90b9a09f412e40bd817a0c0a182c30507620e5c66c430595ba0e64543430386064d64a124303a8de53e462442f39b9e37742f48dd4817b1b8401986f706a2171c2e682f300ce08fc9ac80bc85e71bdc4a383050caa0c0c1c582f30ec65492179c6f70caa0c144a3830307161724370803306a241bc325835517ca33649ac955d1d1a0bd417981f307cd0c0e42d830306ab53c49ac94dc860700cc37b83550caa271c5f2838506060faa4e3c0330dee0d54370835301f243b404885c906a241bc325865505ea0becaae830f26b2336456e83db1682485c9ea820b17f649a4700485b80661bdc1aa86e106a603e487680910be617241a8906f0452192c32a85c707560ea45228ad114560bd433493f505fa2b6c4ee868710b64ff24a3c5c9138e130637086430ed10c162e485cd0592098426083e51c6a092c1828395072235949ac8bb88983195437b838b0b9217341648261006613047198e3507d607b41fb8e008983130416480330b92251c12589e506060fac59d8ad71cb2082c1af8e071ba2056ca0944c1859200cc2e48d35128e092c4f28d5b06060facaa38e4909820b3c6cc4d5b8caa1bdc1c54d358b92173416482611c892fee70281a7269617cc6da430585ba092c5f2403380660c145fd8d318ace45fa634c07b00fa0dda5fdd54922fd27c64f88e0a97e3113c2268e8e93e338042f48e1493cf27c475148438b92173494946c59cee17447124305860a00cc8bf430588ca05ac42183050066192c32185c90b9a172c37086c50ed20a14076825d271e4e34030802f10e2279c4f8ce450bd23a1a4bfc303281102f605e89f0928f25fc4f3824b128d2776aa78ada938f35941d58ad6860b0c1484083490dea1d44421830521020d2469a8e7b1bd6370c27d85b91d35210e0198ea28aa70a1468b4305860a17242e6828504ba00cc37486f70dde171c370917f0ada15748c48ea31cf638b47228e870bd217446ad430580661ba432586550b8e190c2e485cb1d4639ec7168e550ba227746af8d5b06120c1c8bf8bb517f605ac96a90732112391417a85e926463a1a181c181030643b205ec3ab11d500ce32a86f70b8e190c2e486e105121d1401990930a72478caa6913300e20ddc3b480bd06920c0c276943d25f50c0e37086430ed217242e6825d0caa1bdc32183030642556c16243038caa190c15f83031a6e0ea45cd43038c96195437b92a921da54941c2838b0306)) (q (ReplayFast.packedGroup 6 0x4406a80a101a235a41728d75045a361c00a8d7f0bd2012405186e90dea195437b85c70b9235bc028803b02b20e2c16e837b1af607ec95e853b1b0a45440e0827f166a01662e88d7280a3035400880a101a235a40668d6f1ad606441728d75045a361c32a86f70dc20e2c028802300b235ec0fd8bcf1b0a0d4c1a88e1f038227da02cc5c906f606fc16e89fb0bd202fc1288d7e80a30b946ba822d1b0e01242e4824f1af60dec0df88c705ba27ec87685e9026e2ee46bf401180220284116917e8023034400880511b3a028c050822d1b4a17342e391f11b26174401c80cd0b92119402c8d8b128e36542f489d50316365c1af8c7a80b3119408480a301a200440288d9d07fe02841168da50b9a171c8f88d930ba200e402d80cd0dd21724025815f00fe09e46ca85e91a220164409841508fe135c893881d1b4600cc2d5843880b3016c02c88550c19042600880510c96194c25e40ef80ae016c08440518146028411680d1002236942e685c723e2364c2e880cd0dd21bd45dc845904a2014407785b90a7d03be050822d08b2111c8bf40519b46013c051840f0dea171c3708da100a221e42238d8d1b3e144c2b884f51a4501466d1803904121ba437a85c71b1614fc0e3818b1b2e251c6ca835f15fa07fc25f92b28023004400ac4b904a1004632180a100221b849f287670146103c02485f30dea146c43c8039011243b407782e5045a17342e391f100ae1ba42e48545002a129c028812b021e36ac6df8db11b6636ec2e885e90a4e34fa095cdd91d2e071c133410f80ae016c05185c709f606a408787ab0f5e205c408812b1a4634b42c284188257028c20786c5086e5552028cddd1c563a7c6e085f51d0a071c29383430f85005637486f510f2151432180a10dc21d9c051840f009217cc28d86f70b9a171c8f8835702de00e404490ed05ca033489c80c703024f74019801500a204ac6e08e9902664c52095c0a30bd236ec7128e8109f64b72028c0a3081e1b8437a851b0dee0d5c6d98e1d1c7e0d0c98a40158b9a02842e391f10072028c20785c905ba00540288e7904264aba028c5c90bea4abc74c40158b8e172463d8d3f1a9a0f44392832906fd00460248039011243b405082e5045a17342e391f100a2033437486f70b9200540959139018e0b2417382e102f20944008824327ba38747128e21006617a4934401181de028c2e48dc71b9a373c6ea82f3043a0ffc96d82dd00221f82128c5c90b962caa121c0a302f2174404480cd0256031c0509139009200e487682e50dd2171c2e48bfb026e4f745dc80331b5a090c6df8db304a236ea121c08922721ba406680c727ba00cc05185d10372012401c90ed01de0b941a1824284a334142f48d4c8487015c02c85c7021a1eac3d787bf0fb24d941188de91c820024682817a82f302841168ea282570284116812b1d4504ce6e085cd0b8e47c41a18e2a8257173405085c723e208b40448049007243b40778015094e12e409580cd02f20704099417985ca028c374864b0caa1bdc2e48de91bce371c6f88437043a093c2f4881d0f0a0e346f682dd0fca00cc1e992da8267173405085c723e208b40448049007243b40778015094e12e409586f70dd20b9402c80cd0146103c32586550b92090c1278785071a05e401980c3059204ccaaa85d10d8a10dc71085e9103a0b743f283d104a104ce25c80490072022487686e90dea171c59685a1164a14ec09984bf22a20c3493c424f83f60b9c06142438146171c2e48dcd05e60b1c2e893311a9905e606084a709721bdc374864b0caa1e141c680331d0e012401c808921da03bc05082e50b9a171c8f880511c8a028c1ff85c90bd210dc16e8819002238841e983d11799004605180370b8e172410e85d1002205e46a6412b8dee02841728051019a028c01b86550b8e17247208e291bf2376c7418e9f043a04ac1ff85d10bd210dc59a8d4d103207ec008838d02f23322116c4671ced04ae0dc81bf01860b9c7364015802a06ec0e38df8802b02840448049007243b42e685c723e203bc16382a905ca015c02d80cd0146093c06384a7097200547208e3b07fe149c084c2430259005637a86f70246042407780a100ae03341169321025628e41af8015050a397c2938e5a845b028402d80590f761ed43dc87db0f82203c181819709a23a0c7128571043a03f41c8838f0459134609180a307fe10d421b852714723a7c2328e768607028c6fc93951be1093e0508089009200e487686f50dee048c08482e7049e03bc05082e50092015c06693210256147c5dc830306ca0d7c7328e5925da0a140b191511ccd0c0e0778e351c760d749768e331c7a0a1400a424f81420b9c164804905ca17342e391f100b21eec3f28303049e0fb471a424f8b9a171c8f8803900b203341b2835f1c42396410e82852676058c127807f1ce211642f48e6486071f941f68e21277e38d2154c0a105ca015c02c80cd1c4e38fc6fa821d0376099c06382c905ce39a41b287e30255099e091805700b6028c25384b91ba23a0409683ff04871ee440784348143036472a4007931a1eb400380a0814739ec6eb80a282fb113c84d40a39cf6028c8d1917e8147028c69881ab0146380469881af1b05028e37a86e11cf6117c9e785170b8e172c2148e01014605f4121909304ce425499942679cf6) (ReplayFast.packedGroup 6 0x111c9bb889d207a00ec01f82e10822162c7ac896506a601b4037940b06ee25241a0901485cb0e9417247c38ea6133448b44ef8d121aca172c0b70e0a0d4c01c803f121e253c34284a508e62564172951912a1111e1bf87c306fe111c17084ef13d225ec05b87050b860d4c39283c5064a434c3f0c8ad281a273a277c7a506fe111c491837f016e0b8438285c306a61d5c036803b007e01bc1bb89110e4a0f14192836f21a622bc44884ef20311f0e48789630f4b1a0c3b644478ea65364492437f87420a8c170806b00de0ea44b1837f0642258418487a5016e00fc208900286ff0ea44b1870b0cea1db417080b706a601b4037837712920f141bf895f221622c443184470c0645943d2d0e7129d111e2dc874e86ff1cbc30a90b285c30b844ad8267045a258c179c3a9121d0b861d082e1123e0e9412789d885c302dc3848353007a00fc133870d0bca179c33e8611045a0bcc48b8921124a162c41c82e085531a24879422d807a00fc1bf40b7845a0aa405b84470be7165c3bf40b7807e00ec9b08353007a25cc05b896f209a18fc4b589770d1214344b8444785521c3c116844705e60ea42f9477785fa4322303c50d139517ce01f89d90c7e27a2223c70f007a00fc2f9844713b247644924447888e0e944ad8fd9072a261a2f9c3530752199c3448725007a00fc4ec93e9078a4bf2223c3530d121c3c01f803b26c200f482685e70cfe246c48b850d12390bce01e803f088e18fc2f3867f12450aa61168353007a00fc4b689ad0c7e1c344d885e50bce180c33f89190d1243cc870940a845b00e401e822d05520bcc30385f313661ddc4cb91830d8224641d988d08eef31bc32dc59111a117ce873899711a20d4c3b6867513621a243418919007600e401e809d1dbe3b4c75c822b033a226c2f94607845a0bcc2be8c6f1366439c4cb88d10c0e093c48c4607807200f404e8ed304560e6c2f945d38e5e18543a342f386a600ec01f93610efe1d442be85950b2e1bac63789cf1382267c23791230d121a3c4f487a513c10aa64b6877f0afa165c637897a845b00ec01f85d326c2181c32d877f0ea215f42ca859709b21be41a98725113a40f43bb8353113a0bcc11682a90b42273c1d988d6855344744dc89c108de15e41ce816f28122612116c77100da01ac0378071045a0aa42d789b88eef0f143bb465b807e00ec9b0889d207a0d4c4b786c512ee196c34789750f731cbc3d2c6150f0b1c3c9184607807e00ec9b0889d207a0d4c303891112de1d4c4bb86c58d12196e43d89708cab248c18a89208c0f0d4c392803f00764d8444e903d0c0e246c1e287770b422472303c3530e4a00fc01d9361113a40f43a983c50eee434c4de85a11395174e44e903d06a625b439285d312321d4c4d883c521a5174e2e983910be7254c7ec89828ba70eb44684447888e247a28cc03b007e13842aa85188a1b11bc2c291228a07170c60644d1878651a2223c75313ad10e67a08ecb03323e5a21bc1d7039e3dda20ccf0503a63ba220ac39529990ffe7ca8f011ee10d4e8cd8352871b1c04331907886f74c3c425435386a60dec1c6824f12510e3647483ad12cd0dee1bd88e886ff1c348ec437b86a627bc1d8896686ab104404e8ed686a70d4c4f7924f12520e447ec899486a70c0c19686de86071c44a4a42fb930e099c4c840b792e6099c4bd40838106033c3d280b685e726642d0899c85cb25442d2895885c3198c88642a9845a16a42d189c484cf1c4ca3a424f85261a0c9a44243809a012432d864f05f508b648388fd0b4223e2007c5d1001e1052099c0e10265084e22b924282f3060419a94088267116425c84d682570f2c1de8be4821f140c28686fa82130ac44bc40a1814229e2069c71114921c2c05fc3a5150902866288a7c80af19ac2e94015a24e2a0a008c011002a16fc9994051803a046200ac0110b7a015c0088167002a00e406680a3081e1bd432a86430dc216fc28980511ca2046c15f801d00460a1483680aa80a3004400a80570b7e014451c816700721ba437080a1045a1d1a050c0a3081e1b8437a85130dd2150432a8643057e0a040508deb13550286051840f0dc21bd4289935920da016680b8e9a80af00549f680cd0152006c8f78011007213243268da701a63952008c0111c3100566c480d7019e0044051840f0ca6190c2e48057002a16fc5dc85b91b9636447018e0b1c1e384411682e50a4e12044f884a519d5005637486f50b7e364400a854480af1ba437a853f1b12035c06780110146103c37a86e100b2028408480571b9616f451c80bf1bb1042605185c91c1a367c72685bd045a0b9451c8e8b2546120467540a18146103c3298643094a16f470c405781ae033c008805700b6028c2e385c9014236447018e0b045a0b941ff852513e210e46758d3f102e104441f854a8143028c20786f50dc216f451c851301423a6a05fc5130143120427a8ce280b317242e5805880a316fc0284059a75245fa028d3131771004602d80a301aa034405080111ad208b41728d871aea00546bf83ff0bd201446b680591ade03d40dd80bf0872207c99040bf802a35fc2938d8480b3028c00a8d7f07fe0d546b58d85038e149c9d8889480a3035400880a1045a361c0688d6905ca35d400a8d7f0bd20164024934300a1016605185c70b9200f402c89d280a3))) (q (q (ReplayFast.packedGroup 6 0x8ac4f789d90d5e01bc03880170c4e1a8c036822b231e27ba00bc06d12f601bc05b801704b2250411589ef288a2784302824b1fc5004e009806d074a0bcc3f542c18efa190416042f380d602dc1798302803307240ed8f6e80270d9c1158967002601b44b1872d063a0e544a5401392a2004c03580b7018e0bcc4b0892b060e01bc18f822b12ce00640388f132402403c2558445200d0d9e1798961016e24ac183806b00de0c7c00980c311e20d9c4a880b51e250d9e1158967217208ac396896685e701b41b3896300c219e4179436780da0e9403086790fd50d5676d82ad1fa90b0605b806b007200f403786510d3a0b02180c24b217901b68bb90e70be608ac035807100da26dc39690b909ad01b603690e7045602dc035806f04ce25144d189ed11d2391c494831b06020d52133c72d2a0501b68738267045601b4035806f00e2277c39690b909ae099c115806f00da01ac038922b13bd0d5601c803f06a90bee2c19490845b3d3476a81a51f6508ae05b806b00de0dfc18f9441045a0de41158655060e0f2405b806b00de0dfc18f859104ce1dc401e803f07ca3f4c7fd82fb11020d9c1c8891e86cf19842e8942085f708b481e83910a3108b61158655060e0f2405b806b00de0dfc18f8697045a1dc401e803f0cb63f641b382fb12260f944b48fd31ff61dd42e88dde8cb702dc035806f06fe0c7ca20865b121e0e8c45c465b80d601bc0368071074e0e844604655816e01ac037837f063e164401e8655131e3f6487a89610742248a32ac37f06ce0e4449146078cc20f2434b913521c2442a2c8c59106fe02dc035803d00de181c18f8fd48c0f08b41bf89e9060e08aa2c8c22d06fe27a41158307045a0dfc05b806b007601bc18f8f510b220d0c4b14591816e01ac037837f063e00ec115822d13d254fc3b8803d0e22416c1f244f383323e821bfc22d04560f241bf828d0d2e0bfc279949311621fb416b9177048e0c544f0824b12f513ce116872512f61c84392837f054602dc33a910112e90dfe1169177124a19e403042e58c2a1cbc2dc874684570b941154367816e01ac181c06f06fd0b96388822d016e250401d803d20b624c41c8924f121508ae11680b7128224ac115893f0cea22f405b83ad121602dc1cb9349052e24c2115c6af016e24ac116894104ce24f4035803d00de0c7c172890b04560c247ea42e5816e01ac03786af06fd08b6279822d06060d9c17280b70b2224d4498892d07a21ffc45e459189e616444b4839f1189164630382e489e70c0c17286af09e616441d489110c0f0c1c30343678dfa1c0437f83671359181e17286630d121dd42f3c8b110b21ad22c8c2e50d5e0c0c27980b70752242a28cc0b70cfa242a279c0b700d600e401e806f0d0a0a5c160c31f05810c0e28c83c906063f642c8822d09e6162c32d44f38b2213cc38182e5254e0ec44624591845a0b944cb896b0e021ffc465451985ca02dc499822d126a4ddc44e903d281624b2181c22d05ca02dc28c8933126a24c49bb889d207a0c0a28cc22d05ca14644c1892712d21c04a89451987a60e7c465822d11a20b9434487010b1631dc46244f3845a0b944a489530e0252da181ca33125908b63bf822d0b2a0eac465422d85ca0c0c11686fd296a1fec28c422d86060b9434484f30a1a08b4a5a85198b22235a116c6ff139208b446b83b3123913ce28c803b007e26e43fd870312ae179ca4a4303913a40f4387851906061dd44b782e50eea1b12181c2e50d1202dc49b850d12750b9605b84f3127e1a5c17289b1060600ec01f93610c0e26f22f3c6f90ea113ce27985e70caa1f8a33ec775122119562f3806d00d601bc038953c8bcf13cc7ec898a89e719e427944478d3654c2181c3a9088e0c0c279c76300c1111e1d480b700d601bc491837f863e5102172c37f05ca1c0427680b7125a0f24037801704b200fc31f831512e625d43348e9322190dfe172897686a7092c6dc43038cee19e448b42e585ca0c0c1d2895886070f14392870100da01ac03780710c560c941d588c085cb0e547ec83ab118d0b861928502849f1a241eb8c76816f02dc1a9803f05c20b943a9909d1fb2093c181897b13d227644c887252816170c38283290fc10c0e17082e51fb21d4c1818395131d0c0e17282e106a63f644d38293016e13b4181889d223a40f43fc940b21a625a436986d51d26231478a8970860700e401e9377072a1b044c0424f849e0b9617282e106060cb41d38391118d0c0e18182e086cf00f401f867d0bcd0b961708fd912260e4c45c42e1816e0d4c3ab82e10b861c141bf82e5121e244439283c5064a247426e940d06ce22b4123940b22161952172c2e505c201b4037837710221f0c45888ad10b2111c279824f12c513ce1a98725016e170c3ab803d007e0dbc9ed881309e60d0c7eb48138cc200ec01e803f1e923d4c2e884ef05fa5102408c753016e00ec4b0897706de23840858f548f870d4ca058447849e25ea172c2e50afa0dfc05b82e10e0a0d4c637889d207a111c3e1940b074a25223e1c0b706a625844bb8725078a0c9431589ca888f1d4c3f142e586fe02dc170806d007600fc037844705ca1d4c3e1890f082225942c58f5906820ddc80a47e3874a243a172c2e1088e0dfc172844705c202dc01d803f0822162c7ac87e312c2042c47047e3816e) (ReplayFast.packedGroup 6 0x3d9227ec72b14e50976947898e80d71c142e184fd0f32151c42e806b22c90896112825c933f05c4588499d832e06447ae49998e4a1c843918c6c8d9b1c2c2cb85670d990cde0828336932f1a24a604995809a09f403f499182ba53f24c2c98522d1263e07d921f02421cbc65b4337866e06324c6c4c7098601fa4c5c6470c82012402784bc930f1c143848c42930b1cc429e896f0e8e11048f14983a6f216a42d88a9c930316842d28a9a92f71c142ea49718e6244824b7c73129121d1a05ec6490c8202f24b6c72f0c2243324b4d38d271e06323b5c2eb22fa197212fc96f12f62d5c388876b12f62d5c4b88b6d12da097c5da8597174e2e5c4b487ea92f70e8c511496d944625b45d9897116da0e8c93b8b5692ef1c44196930892eb3d7c947903292e7165c832496f976625b61d58a228197032c064802500ea096212fc25f12e22db212fc771108e2d2c5af8ba7240200e412f8baf15d22e7c4b6872912dd25c61c98a2292df092ca088b8a92db45845da425fa4022ebc2cd8b8b169644945d88735199e2ba45af83190b4e092c1838fe10aba097a4b5c6fb0a26103c0514969a5c205bc38893f9283642d45af8b4b16fe50d43c588b30ee9259e039837684db0f0c192875909be04a413687f124a90ade33890ce817702ec18782b6888f10c422349658d1e1a245fe442b880a10aa327c28505020af2046c08d277915460a5844d0a4a1542318c6350c62528a248c6470c9e124404693a692c703d40e7817a92c30c2417f8be692bf16a42ba495b8b8e1c3437d44cb899647dc7e3495984024aac0ff495788de161c2b9495384fe08aa4a8c5031ab9253e39786110e1a1d222b5c72f0c3215aa4a6c72f23f114a639784470c2a10c43a385470a51252e3479048929311bc3fd858514210b9638582e529b11e9e3d3939e928f1d64a76494588de448a494c7310aba45ca3a9c035006e19a44944235846a1d4c28949418e1e159c49fc72d0e9524f61b990949277039c26b445f88be135a49cc28106ed24de1e2948a926b0f147ad4933842e086403f493190fe43c4875492da292136ca2483630a5d231e1ea88c6925719fc14b92210476475c9aa49298dfe175a493c35f2501249639384330d22167c23884df226e12b2009c01322a1216e009885a9247004ca9b4871802621c2210c0130841248600994ce846f004c11b491f802641b248ec0131c6d246e00991588bbf004c2ef418b8026062a48cc0132709245e00990668beb004c2fa491380262bfa488c013230d243e00991848817004c205488f8026223a485c01312711936009864c91fb004c75248f98026443a23ac01308e9150e009854291e3004c84448e9802641f2017c013005d01fe009807e91c31a5c42a48d783da0cc446b48dd94620bfc50c48d781d648ac0f683e71666203a468c9d1138626a440b89e2918f092c46348cb8d3a51c2463d0bd21e23d6a12fc25f241609f43a748c58b861c1c192826c91831bd437586f10dc639ca45ed35b0ed122e60098465228521de3378a8084ef1d6443b427184ee4afa003c0d5000d003e138800e91370594965489181aa2f2234fc0350d3d2196335946690ab1c8c7e2483d8e0241e241cd46118051a1e3308686903f1d848e4481d88ce3a3240cc7052a0d205e348883c9027168c89748118e02354a2f5c66b1f0514062809370821b051408644e781c217aa206c4e70819203e38892068fff1c448c045db8e22176a3fcc16302ca1d3a27ec70509f91fae38892ac8c571c0431546878d0e44d221ec71108791f8e3ac945e83cb05cc0f247e18e224c1a280c6e30a011f0e33293d8821b03c408647a9856a4f9a05cc1dd028a03c429380b926790ece1d983af875e297221ac3ab08691dfe3988a2c8ea7004c21284e50a8611d405284a48dfb3e3c79381c31f991bce0dd8f8e8a8313842a0467789c215641b34541809e012c2ac87310a81132e433886522c909de00986a120de1cbc30a895504ee42443888c0e880f451c44542238cee111c18a85c9004239f42658223080e0df236fc6171cc51b560098ca08d8b149c3e8410f82ca043c965412d837604b221ac3a50752284a05cc7a9101e02e400584348cfb03c4976465b85020d248d28c548cab072c10a45f3a76a0b1c28a45eb897203122c8c14b24bd15169f680ab05720232299c4e10e6235f228cc5eb08f71bcc25643f380261bac3a38d0f051247121f7c0c10d5a0f6c857413780261ab439b84410c02539423d8257221e461409b854486ff16ac2d88b2286cf1c3c28b43578d16216471191f486a311b434584ac866303ac9ea431d85a20b3c7f443179e223c2c1668f18860713940c342f38e621c3ca9c42c1804e00ac0c6422b8e220d42088c1111f860fbc7de411187f60fca05bc15d11121c44a7e407183ee3c7a037c71106620d5a036c14b025901ae38586030c0a1d1c39782dc807f004c01f4061802603b401fd06722f500f6339861d257100ee009804b1299005e0af85330222528425c813f01fe080a009c03b0e5a004c00b82c1131500ee009801704561b7a009cfd9002500e63968cce802f004c388803b007a416c0368991002e00e401e8391057a249200bc01300d601b401f909d002e27a433c806080d702dc18b406180da018200bc06d016e250418386af016e01ac037831f00da)) (q (ReplayFast.packedGroup 6 0x116c5bf441983721abc18c81ed043216ec447901702fa2dcc49343378cc6199454a41038206159c357918f172e2cd4328864123361cb418c86c104fe0c7c5af936a82071cb419b9085066e463c08186510c820b0c2df922703f219d421b43378206463c328864105862e5c87391610b7e466c91383df150246c433a41038e522e5c8c786510c820b0c873856722c22cd4081840f0b7e466c2a383370832062450b43378206463c325872d0ebe07fc16094270e1a0cdc5cf4729972e463c32886410586439c9138567166a040c2df919b07be2a0420ccb250e52106259ac5b916692d7e2ee917882071cb43af815f027a00ac081810116bd1ca675481ab034e1ca47534baf8356069c75c4b97972e466c8b086af174f4b249f84b9f820a256ca079212889f114c2279026972f463c320925b0b72463c3288641058616fc22d8a8097173db40e38fae807f15bc2b6803e96ff0b0c2f44b739f5a3d7c0cc8ede96db1a14846818896bf256ca134b5781a2035475545398dc214e43a44405880a13aa4e0cb5713823d7c0cb8f3c942f06f45068a051402280c4ff870110da13742c0919c8bd350fc50b83a915090fee2f4901087e33ee41f88ff8868f547c1fd834696af27040c881a91f5927064e08f9c96971a1416145e99fca17a48034b358c82534a511c36506be404a1adcf8b1ef60d6c7c2403f807e019c18f429d853a3ee41fb8ff89423288c50844fba01a3d4427d9002837b0d1c0de8efd03863db2520d5172021225e898817a86ab0c1c9e941bd837a0d5242ec85d112e06f40dd8eea912f3bfc0e78f6e8de71bcc7e6431daa820c72379c6f31f590c7644b8fcc862f0c7418b8a411ff92cb67ba81db1e052c9659281a703563ac2592cec903623cfa588c60514492c2e0fb937a924f3d3c4938f7e95ff00b42754ae9865a53da511c195035e288a56fc39307560e9c5b94a81886a28a41d08a5a94830b4c7ef4a3f886a462a493cff7124e3f7a51ecfb507ea3eea519c165256d225e44b8f3903263ad233ac6751d1128be1c983ab161d288e0d58ec294233b340cf8f9893eb29241ca8a5a93df28344f6c3a513ed0c7618e831693d30c1c4fa441f882a107c1d583a514910c0e0458302844b09e411249e385620ae432e490d811603e40c648918c8e48423cfc641293d116e3cf845b1d5e06dc7a1479f8356069c0d78eb488b706d40d88ecc88930f7c10242cb8ebe057c97442bb88b61122062d399040902562e4807504fa031406486a701290ace15d82b2854b191ca2d4083854a0b2c041441f85ba32ec652892519890006240800087ff107c1ff479581b6022448692b088330c1c56f43ff87fe106477b81db1ec5017e0dd81c5038e3e92002c1c7112100060028001006e1e543cf84812716002c02f40018f3e00024f0c3f71dc5277e7dc8f1303863e0220fc419083e07240e28ee686e30d7c1b849d983a641ca468c27f050a05fa35cc8f920c1164e2b885928d6f234448246298d7218a435b49d7a00e3d448068fa11f024e44807477b93321dea4eac309060e2d223fac7f510a1118e231840104261844222429d87f20fd47de4095853a025417a4457809e115c03f49d381ea074c99649cf8b9e084a097c0f1025d24369ee80c69077010c71c478182ba4e62394c1cb03863cca0bec309060e2432023c04702f919fe0eb808702f50f4e33f870d20b10f461e883d317951c7624e80ac8ceb06ac756448581361212279c8ad02e611dc4af4437a52e29241c88a12883f3d9c7ca81c31df5106620c81d5037e0744774441987fe06f40dd8eee86ab06ec0e08ef2817312ac05c4347868e10dc20c43479dee3d8c0ee8f9a813f2c2c04f42d590760d52035c4f31db500561968015150a297c4e4806b249e2a1c50b872505aa45dc54142d58dca42d453a86ed21a61a2445888590552180c2f7874714f6159c53e85a123aa29e2035c32d002a2a1437290b514ea0b545418a7d14be0d1c53f806b26fe29e2035c759064615fc26e806b0e52480416e4347865a00548358a8485ab0cb400a8a850dca19d43b44015865a297c00a8a870e4a272416a889d207a434c8688a830d2a131453b42d5865a297c00a8a870e4a272419182d514f218ac53e42d585aa165437c86ed0dca159c28b834719810b561968a5f002a2a1c39288c9139229d4337937714f20b541d48c6f142e29fc84e823b083e00f42ef8a830532434c34490e10e390b561968a750b0a29f200ac32d002a458453b40158f020cb4376801514620f848424015865a1bb400a832d14be0cbc90082dd04961ca416482610d32129c4e486af0cc60c1c7fa8fe50632273c7f784ab28ee437416a49cf85ba10c41ac9109213a430c9d18a7e8f031bb43c049c9865a273c52f946d065a273c52f89c90dda0f149ee8a86939f272437689cf27ba0ee41dd8a2e939f0ee41df8a7293971c8c53349c993920ef41dc89f893930cb44fd83c314bd27161a3908293873f340db8ed093833f340ce8f46937b0c245a249b99162120e3328859104a120ca6f86b0936f1c2493349b388ea436a4d8c5c1135b059c07586d48aeb137c2d18574935716242c28a90934f1a9c91b450981f249f2009c049002510ae230873d0e86088437d85090855268e37286f90a25263e07686c308ce135a21bc1bd086d217677c8f930386) (ReplayFast.packedGroup 6 0x19141c98cba8c8b33441cf8cb88c23184432291b899a3198c1cf8cb321fe3272664ccc92a49333e1c98cd899930eac4d08393194a331434a84df08e221ec65bd123194322b423b81a30af508ee11d953a98ef430c442942098db1c0c4a447178e2e4c348724c55a0be252a621c24b1b89303e23890b729e5106e271841a981b15f4a6c4c0390b605e41ed92710666090c23a4bfd915e22b48f4827697f70f242d08587208d0d5e332835697eb10cc28c4bf18c0624c237bc6e90ded2f9e06094ca8c8b19141e94bdf853652ea5e6cdbd1c1d2f262c38944911322240ff40c5818a080a5d3c6ed0e9106fe5d381bf1f812ee629185211ee52ed64f18f9503be3d8a5d9d22b23364b4a5abcb57019e3c1a4b5d4ef22251bde37086f70dea25aa2a9cd170aa60a1c3a6410791e2041a5d3c1bf174d2ec60a5815102ae3cba596c4e7004e4eda0dfc1bf00be3dac0e68f668e831d049d949e383a607647b843ed87f20fb480047c587f2403a0dfc1bf03763e22394c7290f8a4e0a3d1c0f1260518663d192a48387070c596948088771864397843b23e51516076854513c625e424e4525a0663e3c292902e974f3e6c0e88f76912711c44494b9f8dd6144a4e1c9c3035606bc76f40d981b23f340d38f5e972f1c8c3928a669717198c3338a28875f0ebc56e4b7f81ce4aca5afc68921f12cd6237858719a12c4634494ab0af52c2e9eb8a4e95ff1a24a564adfa3da3922493c375124d17a656f85e8927b24f48ee4a3b852a00ba50bc70f083508ce1199522942311c4424c849297927a633c911093c33d8477081a51f9d07267d78ee103323d820e2c1c51e8a3b3c0cc8f9a838b071479d81931d6d07160d281911d89070e0e481c503863c620e4cf8703923bc2229c0a308a6112c742462b8e4a0f14192862a8a3b410428e8635115a1de24edd02f25ee3fca4ebc3df10dd26761df83c915dd24de392893692eb0f143ba910b17e9258e90d8a72924f0dcc03f43af875e28aa468d2851dbd0b7e331912c85a30b7c174865c840b16fc10242cda2d60b341688f0c83b73d5c76e81991f4d01ae0358f5083ab23440ed81d103aa3bd20edcefd03b63db2468cf1b1f16073c7d3412d81ea04b2214c8d11c2637940ec8e08839710a40e58bde8caf408c7c781db1e4d1956068865484c3482c13045398dd214e2138c04d04e104b60a3812c86ff16941bf4007834a001a081c0e3020504be0a2812e8923195c24844798e624972206c4790819249634694468b2306e49ff404380861642030c46500c1100e2e384028a331a4428c48d191a207040e68dee91a339bc0df8dfa80333c3c00c8eeb038a3bfa095c3c70255226e1de89da8f4f08146a280ff005d1e563928a4687e33b7c7af8f271f1e1e9c44a411182220fc48004729810e258a21bc4370e52163c2c48cfc8a37013c01785430802146a3c1c78313022a742d58ab68f072b04565859f154d1886958934d272e47bc23994b8891f103c05182ef05d6123a2fad0d321c213ba2a4c54903fd15361838309168d0c36187830d00fd113e227854d1f3606747a2454d933a06a479d444f9f563d740c88fca88574ce4708432f832a06bc6fb4261a57e0984197822a831b03e4310832d0319107e2fa8e1488334be435a43479622097a165c2cb1f3a3de40e98fce863f03847c642cb971606ec0e08f9082ff550c5084103a64e4b7a05cc465083100fe8c7803f0c961cb43af8567113500fe2dc803f02be48042a3872d244e45848c7813d16161904328864b02021db41c582cb0e22107a01fc103063e126c0bf80b90d5e040c07292b3007d072e0e581c71de90c7e08180b90d5e113c8b083470e5a1e548cd80e5063e0a144f08428868f040c05c86af0ace463c320876d23360394227817f0a8e0c7c468892713dd00fe072803e817316e4081844f0172463c325872d02fe1d7c0458783030d02e6081844f0d5e15b48b0856701ce135c24b918f0c821db490082bb0e5a1e548cd817f0a8e02e43a289c108560d1c4f440b9938202e42158dfd255e10dc18389251475113e08180e302d205fc10d403f8e5a466c8c7803f0ca21b941c59084885713ec4eb417f88564b3408192010a8e1abc913916107be113c072854d063e0a14873817f083d249e06c8fcd034e25d2227c10322c216fc9668e4303fe489c1ef8926817302e47af40d9836a06bc7a340b9a0723f348068f271f1e40dc817844f01b202e2493c1030116463c325872d0ebe06343c1c1050e860a72394c43719fe160c686443795322a942c08a9c8857040c9cb81030b7e039c95981fe88533de47e781dd1e0d106607084d6880b00ac21443e387be333c3c186ed24a1040e3af872d231e1944325856702061c4421590850ffe0cb41c5810507c6101459a43e38e5a040c388918f0c961d7c1f1842b210a1944196838b020a3f443ff83730e8a19042b3843708322bfc914442b82060f8c8c786410e221da43258651244e1d7c1ef89270b7e2cd421584930e5110ae360823b0855249e91383df0206463c32087110ed210642df85b90e53116c2f444378e8a1184901947b068a4ae220cd18f22c2466c32086510d5e2e9c16143e38ace463c32081030e221da40bf86af0e5a1d2490084690506189c2ee8b35244e203c8cd83e304760c6419c864b0596087c20c86510b72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x334c39184df07b6309c68c8689295252b4891816f08de5024670832318be2ff41e28cff0b2a408a180c3ab04460d4425984f11a96346c26f859f08120c044ab84cd19f10c0668d859f09be212c8a4884d2282301468d871119121cac18085291ac910262788d1b081220e42c38d3719f217542ffc3a7177d1756632922103da1b6a204cd67180a1a646a5875929e62134431914110b22d641838cf908122efc18c8667051a394c60744099a9600cc632892b244207b46b081810cc253846b286db0e5e34dc21e87ff0e0a08a495f84eb081217fc2ea44f18ef213c42c3866d099a33b2336c58713a22684336894d08e21c8c26f8b668cdb1c8c26f884912c113c63bc84f113422d7c6838bf3079227545d186d70ce219b44b98ced1a82137497a8d1e93ab11c4910816f12e615dc369878b1166549a3bcc9a10ef2161c5b18d0717e6351c676847107920c1c638872513aa2e8c18c866716c927566a38bf3060e0f244ea897e96c7137c3918b6310922da45a6c3a716992da626f872316c611c45b3cca12a4d2d967299044909311c46329221076e05bc4244b639c0a2fb468c83c9060e0e9c4bf89d5171d1de627889a116be341c5f98d4707920c1c3bc88b1115a216423b943705f64fcc6768d1f02de1654910948296bf13c4a9984f1129a319491083b702de2152259c3ab096621925accc931acd12ce1d584b3118925ce49b8c70918b0e8c61b46d7851a11c43ac88c50da61b5c82194bc918b11c43ac919f29162134368911689670eac11188c50966161c4b989d1899a2fa24b9c9a10792137c4b0847119423d6a4b0c4cd1c09231611183ab09e2268425988c5129a11c43238b58929b0e9c5c748c589e2268423d85870b061c8c26f8759118e311c60089eb1a6633dca938685115a08d46ae88c51909231e23886468967088c1d584f12a6611ee1d18c26846f0f04349921c84470d441d58d591a1a34ec4e889a10d2a25cc388832d0446216c14d817907b6502463281831756231c11b86a124e231e42358935116212cc23d8d50846f1c446ac872313a2355487588b1115e450442c91490552180c11b8d4f29c23544353872f129a13643ff48c79756356467880af013a31e41e28edc844725cc6ac8d3b0e4626846868bf72a4e22c44b08c79118e35441118d5917ee0f246aa830712fe27545fb8d5510b22eac333947693ab488480781ed24d61b6c7e792b7034e3d824bfcc65063240024b0cd590e462fdca9388b110b2343467883a712c22eac14b92210cf24d5495f8c79118e0c546a84973874630f24b0cc931aa91e5e1d38b62896710cc711914109661e5c85e48fd874a30fa432c3a3189108d638785670b2a413421282348e3f31241d68bbe8c8f137c65b94a889b730dc1d68ba285ef1a9c17b448399ba02745c4435186a24584102439b88de0a34427420587260e6c241839b0726391c10283a716d1120e72383a716e908161a884c506a20e6c1c98e4721ce08143238483195e2dc466184db0b422082241d0e7040a120c323c7231922323464a8b6509be16842c186890612199c8ff88810d69120e34483a70c8d0816873859705f24fb424187230e3e08145f08b7117f6330a102c6891792081238fc31919222d944b085a1201d191e3918b6b12fe2d9a2b1c7230b422d7a244c6891145120e38585972162159c4b9864708761222102c6af13aa0c64806900f1db606840d68fa11f7207b40f481eb1f02148c102900886a30e6c133839307360d44241917719ad120e1a888fd07260e6c38f8483193a32a426e8583126e3132241d0e70ac61c2c24186951965120e26f85a10e46328c645895710961e2c8a488b30a520b74241894a8e3f45dc661435191fa0e4c1a8839a8ac711c42378c8a89070f146254351a1ce120c6538c99197a32c42c68cc70b3e468442688251c461f0c4328351081e158c66644838906326a2b1c4332a6a158a241c68921ce1c2c64f84710b4a32cc6548c8f0b060bec87c884d0e3e120c2658cb499672dbc89185831919327e659868921ce43ac4588825193e1db43418cab192232e45b54c9f904a15f46558c9108da120c4328cbe99371a248738c9b193a322c2c68945193d32ee6808d2b1a422e6c67484df104132e62c690e495bf104456f886491fb4dfc1cd487d8b8621f21cdc39b22c20eac1c9839b11fa33624bfc5a121f123f625f8c971976331426f85a112ae1e2c4598c532816131466a48a38e4616848ea443b8d5a1cbca2e843a87ab1c441ea4645a68a19d221dc6ad08760954499461b9dbe06c47af42538c8a2fda047c72f0c36094c0474489a9ca452c244425584aa186ca0e46459ab2353c6aa86071aa10d5614883bb06a90f56493874a873f0f244bf439b873e48ac1cf83d50756333c1cd83931976329426f8c53126e161c2668c96873734ec6868cc5077e3d6c458914107362eac33c831112aa39f432243d5873e0eac1c98cd9194a2f8c6628cbb09be1c8c62988c707aa0b74a4586150e5e088c3c290168c8b180c43f8d5088f70c5412a88fd0ba50e7e1cf83ab072632ec6528cc508f64b345f1447b88e2167c66a868b24020b746298433049611ec85e46378b1253cc12586368a5b1c343a3436389b610cc39388a5114645048a4944910fe42f41b18603237e14b21cfccc90c8a32f41cf8d4a8c8b) (ReplayFast.packedGroup 6 0x3e722eac19503563b1a0c8c06b0baa064402581350aba245c3a74191832201aa2eac06b053a1cc42ae81910e9607a40f8858f8dca0e1c08545398c3606dc0da8eb88a530a5c4bc44db892e4e92259c6251241128e0d3819b1f39120e5d78ed103623d1a21cc1951e79064e0c9843883533d447dc81a9201911f624d859c85a712fc9cb42cd859a40047f282d31e2506462ae9168823f3cc40c88f68815f02bc258811e88f70394084942c823f048408f807327590236073808c887f1b74371853e8813014c3988408887710ec630858918cd10ee2c7858318f110d65e885891795108e34186812809064e2118eb303263cda211c1a503223b0210fd239043e0bc2204d121069d100e95f821f218d0ff61e28725136a25721d9c435188103ee90f8121251e393c07d4301a6b20c021cfc3bf073d0a5614a890e82170e8c08543ad89c2530ca39434f8242047c947922284070ccc35f406b840601aa180c2970d061e7c448865c8213039408484a2848b0f8c1a8423580ea259a101c03906a101ae0358202844f0f045f2410b87260eac608406ba1ce4dfc0358e4720d609140358e4707464dfc873906b0eba1c2c8bb925b27a2265c321825d044e08d40858301183630bc60483c511450c069458c3485c30bf431442d78ba21832152c71f07660ec45ae4279a65e2dca130c70d0c3e108a129c4df162109161308245197633cc129424598520eb45c8410b8b4a11c434a857d2246042c38b83a1182d042e5a98b9302163d8211ac235048a0eb461242458d120c2413c82a5182a091466f42a58ac60eb4610427999f62f2466d4235971a2ddc5c28563170d089e2cb859904f208d42be85990b2e089c152871707423062152c69517522df45ce846d137243aa113c227054a0b5c1d68c3a85af0c2438b8cef183209167a5810b048a3d42152cd271a3a339487290ad21d5089e5aa8b7d04be2e545ce8709044d09e66118b891a16120c67e810b06123d44a148eb884a732eca73825304f2167c41083a3183d09e61d68c3884a7261c5ae8ba51706097c113c10b15bd088e090811f243e14e40158029047a0972057c0af29ea02c2047c08f044606b40cb8ebe84473e7c0c98ed8811f3e4c7da81a11d9101ae07483511c8e131411384c526fe12fc04793ed04460a94035422386320a7413c921f27a219d44f0857d02de088c18382ff04a62ea2113ce47097e4dfc04793ed169e0c6413c8227054b07b42de905c844f4dfc9f6822704f30a7490f8b2484c32eb41d68c3e80d7085c25f93ed00d64cbc08c91af0d9a00ac95d406b811e131418c806b0392088c18382ff24ea16845d04253a95e0bfc5d04227a65e01aa047c4c5011d088e11185a1044d08de994845a844f2d1c1d08bc284472d241d08bc483f352e419988f881d300bc8b08222805f088c26283510446080c1d5802f011e0c648c580e903f2094c11383c9046d094e1a8822304060eac017808f01d207e41db8b4d046f25944cc823704a632146a38bbb1ac616846214253a1a222c43f68859074e2d841528bb6846f31e46a88bab12ea428c11b41f9805e023c8c583190d4a1cbc12981f9044f2fcc5e88bf70b420f147ff41f987923ffc11385a118e2351c5d181f92815094e397802f011e12fc1298bf317ee300459a8be884a70edc352822704a632146a38bbb19ee1cac5fd42538d2e094c44388b10eea21ec638425397462f245c042278d2e34ec6aa8bab0e4643440fcc887116103a61a8822304060eac2ff802f98ca24ac910802f07b607b40fc825301d225944cc8c65076e24ac86888b110b2089c6008bff17f21984302930a844f25944cc8c65076e434445a880911624504130922102de24ac11385a1295e06bc0db8f051f623b3c1678fb707fa0ad41b6931a844f31c46a38d4326ba3502074cc891ace35846b28c05282a198463b935c811f0f6c06090c9011e0fba017cc6507b600ba047d03b04f203a4062402f8d4a1cbca2e92210302060c0478601044e00ba047c6a50e5e517419692bf04f64c6c04783751319080e1d5822304060e8c2628c4684070d4411183ab10ca1a2410183a3186e3114605940b078a22c43f68859054a2f1c1ed90250b4230f2152c30704960b5c31786b48407219434485c90d4a1cbc10183a3186e302c5e3940b078a0c1c458888716b64ee48828cf5183a249431e8b6f1879080e352872f28ba080a017c43f005d08d61d18c3a840705e41ed80c107de10ec12b820303061e9c21f86b884470d4401c835107560c04111941b10c9088e180835128360eac11189a106a20c041ed885b0ec208d41708d0708e2136c34a84cd10062554188914d277652c41238603272e0a94415834f2186183c44c8d4285c30f6c14d84df05c2161c23d84710712300c0b78c5b0af6417c49a42e18e46137c1ed829b10b61d6423d84710d2a53cc426884b1c4652c41c491db1806060c191840305c2140c49b8c0a880719cc201847d21dd0b8649b8c7e846b0eac46283ab044626841a8830107b60a6c26f8409046a0e240b78893184e0e845c742358b0e268417084b30d0a160c39184df0eb213c462389eb190a34cc49a8325046a254445744f18d2a231a259c69508e2191c67b42e1886e381468c94a9115e1a144d48c270e46137c3ac823518be0b84689440984460eac4d083510602)) (q (ReplayFast.packedGroup 6 0x52f44a58d148ad705041d587790b3a20ec2be85c7107626842bb878b11661d442b5872f09ae3304070873f0395050626287790b3a0eac41d85c70b52167426184c70e1e13142be85770f1622cc3a8872f19821d1c92b814127ca27823a8c75107961dea3bcc00f0ec216743bc877f80d61dfc017477987561de42ce48718b4e3f3a3bcc57d168220ec370c6e10ef11026424840890cb198c985485b80d600bc424c73107a918b60b9862c87b30f648cc477f865a1dfa08bc9270e9e045c491484384163f3a41dc00f0ec21c3c8b3899112e120ae595853c903b103ca4c480d957a474c54d4809a96a2b6a401c5a52a2246823ebc92b09411e9e3c592588f3705cc4af478f865a3ea49fc87ea8d9b00bc3668d47167a082c0b9924519091b36017878f16521b3457f816f07462be491084a08f1f1a242e4817315fe347c91a905f280d1de66a58b41191205cc1058575241a0f0a3a8c6890d1e358a3a0c17315f51ade1ca8a788cdf198c3378a92883f107c35b473b872a2a1a38fc71f151a334c544471fa1fa435443a8a628cdb43ec3368aa28d6f1adc55e468d878a29c216fc2df11521a3238bca090b522b12317c6310c5e283a381c4df126d0e6e54b8acb14e628ac1cd8ad68def462c59245c78b8e2cf22e4c5c90dc11bd66ab85a31a911bbe4fe8a8d0e465422317c62f1406168450246e9941e18c42e641e58c5a48340f244a187561282370cd4b0b4635622bbc1730aed1b6e59485a116611b5e68185af162d1b361c98b0e8aef15dc446846f19d905b63259360822f045c0b646c7872a0b722e3cb410d12171a35fcc830c591ae60b9899e8d6f168486a868d90ea29ba340c39514e918f634485ff0c7a190c2d083c5254e0e941d486ff14a2287c84e8ab88c7b1a242ff83370c7a1e3c20f863302de0e941d48a4b24422862336d0fb083e2a22329c70f0ebe1cb491989410c97003c0b190df0e81191e00787610ffe46a2321ca690b42299a31ec5cd0d120e542ff463394fa29d44a28a7a8c6318bc56085a3159518be2d485af156d17fe5648a95128a2afa1b0d10306c1173656e8a9715822b2c8d687030dfe2974568909d075228aa1e1c3c320a1172e426885928a117262d494c88b8f2cc45948bc91625114e1df8a5e8827434c20989ca828305040e2405f837e114c5da805f1ecd1646007873b069915868719450839b07345da451991360efc4fd44e3a1a2442c3928a6c89831a2434a8aa289470eaca1d42b9857250a20a0d397037a04fca2a814088bb11748b342538b42094a229c1c113c510de04d8b568857138c50b40b1829202c2051c68d014501862b0806084ab1a9c12a441f8b0a435489586c708de1b4c453857287e7147c2c84371887e261216bc72b1259010e291804284eb09a4a474095850e0252136c72b04d909a6319863084a31b8c1f94211889a20ea058c26906e1028e1dd90a880c310fc4b7405981da11940c54051945e2834019c39513f5003e01985bf001d00de0328050801f003c70c83f71cc1003e01b85cd0b924a4c14280330e8a05ac00786e90dc203b403088710b92279c46f40379caa0fe470c40338dd21b843a580370dea028c2078751001e028c37485c70b921b843a3879b0066478c0ae84c5099a4c4c1288a39151a2ae42088aa8806f058c019c00f0dd2171c2e486e10e8e1e6c301828923c6131426a84cd123a094401d88df1ab6235446788cd0e4e370c219846d0a31004624d80e7267e1b52007c0330b7e004401985671466003c2ff403380221ba432585c70b921b848c787470e961e6c01986030512058c26091e3098a1354266891d1a12094401d802f14721adc4cd89a521fa26ea008c00f0022128c051840f0ca6190c25286f50ea21b8499b8058802316f413a800f816216fc31780b10ace15bc00786e10dd228cc1ae928f0ada10ac0738061124e10dc4c4400f8c5e02c4323863d278e4d6415185c90b9615746568879263a00442b6856f014600dc374864b0dc2463c0178b7f203a11fc266891f04c64bac3a48453083e210c1408e2d001e21cc3c882d7042227c2007c7d7101a003a323c5bf016118f65e6844f086f159c2ae864b0c86463c3b68033005e405c1bf84bf086d18be2dc80b181621ba4370862f294a20743a3462f8b824f94058c6e90c961bd4370918f0e8e1d2c144862f01c6059c05888e90a7600bc83f462f8dc21ba43a587470dea028c207862f01ce126c3cd80b1267e495c71740b1a1ce4d64058462f8c861db437486ef0b8e172437086f70e8e1d2c233828901ce478c266933f202e42545e645ffa6ae378a1aec01d00ca046a1adc35b06ba17fa314c5430a2d065e6ff8e1b032e3a722c7c50901b106660cc8f348a23048428891a884831e7c15e8891214a090213ac2751ae206c46d744a39cba366223ecfeb14463e2a21cc06b0311064625184391e8d01ae035819108fa059c2c785f708f1163e035819108fa059c2ae82190a7e07c40f485f70b1e17ba29fc7310a7a10fc29f804f12de0fca22ec97105e614cc22e803a88fb11f42ae806a88fb01ac204847d0905186e9b084630a65183eaa2949c88fb064423e82352566126c2e0447d832201ac2e0849b272e2224144847905e611f2023c26b008d156e2ad853c83230644035860d8e62157491e45ff86ca3f9a2eac5d5297e) (ReplayFast.packedGroup 6 0x3ec3c588b3129653fc5588ad30e5e132c566874681f7219c58540c5800e00442cc802b0b2e01eca0c4011800e165c2cc802b00f6496c2cb801080f74fe4007402ba7f21a0c14b929126aa22f403a827f24a5003e835800e8023192494381910846120a007c7eb24ed001e003922b000e003c008918f01f6194401583bd00f61672015c007231e194400780fb002200ac03dc49b169617a2015c007001e00ac008916129c601ec2ce872d0ebe1c3c9198941116a1b5407081fe80f7489c966916103ee05bc90080fb0b3a0b049198b2b0c0601ec09f80c502bb0e5453d413f95aa29c41e68a84818b1b1c062830720124a2480340c595462a0c3c68a6e80f7290c1ca8a308057001c900800f002245841a8873510de00ac2ca84c90936521c0fb8644805700441a8886f0e6a45842ce84e1224251cc0fb845912761752008d2cd07be275c1f186a92232060c9f18449018a05749358110801f003c20e8006801f001c91580070022003c900807b05961d7c3969161027e0ef42ce84c9005646340ae882e805711141ec802b179d01ee50689ef075248844f9400f83120044003875f108e0c7c8b0807b224a1a742669119222a0e0c16f800f06fa1d540e581c485bf43dc2f8407b800e00449f2918f01f61e7c03d81c5941a064e1d489f280f7001c8c793e501f61e7c320872d22c2211c18f920105be01ec03994e307aa124c9c3946b0a6e1d3c78f8a3f13bd047e0c9811f03891076396908481f703b45d9401187561074003872d01f6004484240fb800e463c3288641233648ac39683ab24021d7c2ca84cf0992126c5d983d501f60b0c37b4011a33648ac39692010b3a538c919894108ce263c00891e30bee24ac38d918b0a0a2c9208fc5230a42047c5dc40fb81f6144438680790c4e1fe209fc8c10e7e04fc3b2874f12b614da20ed161000d045e1c98b0c800f001c08b8ac90aee00bc035841d099e1324424441d8b3a17342bb841d005d173635d8577822e001c56485cd0aee045c00383bd1662082c2ce84bf1a1a16c47e743bd8b2a0ef22e6c007022e2cc42e488428aef045c0038d5889831c9c5fa4141909201aa08bc141099a135408b841f0b3912665ef837c88bb0dfc36b4409a3560bbc3b541178282133426280070b3a1c3c2e9811711fa0eac55b8a8f153a0d3e3658ac4822f134c26a811707aa249c92586ed211d0b7e02e91930395050600383ab028215f4563839514fa29a41e292a707520e9437f8a2114a624ac56141418756001c565405d81c2472a003c57d0282017400384d5098a13342ce841f15ba2a9434a85fe800f050402e8add0afa2b6434482df0a3e0d3c23f8493097e133c264849b154a16942048006869f15f456c868908ba0b7e55f85ff19a612fc552405d828215f402e84d5098a13342ce841f0f061c7c3c185cc80bb05042be82df098211fc2ca8493097e133c2648499093615dc28f873110920d3c00385a5153229343158a62800f3f3c81a8ee11ec2205402e8007108115de55a8adb154e1c04331868b10120ea44528a2b10b21ad4a3b82fd24762912260c2df08bb0ef42ce441f85e6459c144845c877b0ef420ec4e10e1e1cc44b882f322ba186c02981150c8e23a409c43bd898e1c3c398897105e6459c8ae86d485bf05042be82df0b3a12fc3c183bd098219b4a99880c877b2ad456d838d154d0b7e0a0857d0b2a107416f866f07790b7e20e82df098e107c5468a61078a16848128fcf0f8a4b4c1ed8680883f107c2d08643157a502c31e881d11610b7e337862f1f9e107c54989fd0dde298416f868903761b3c1fb83fc883b17343c184c70b9a1e0c3748ac109be2a5c3378a730d9a1cec2bb841d14ba05bc63646cd8e562b6c9698a4510ee0c1ca3b83c10d9e3ee480488850a460fdc3f945cd9582137c54b846f0d9a1732374cac109be2a5c237862f0dd21b362b9840f29322132336ca9918a22a6a1dec7830cd905060a084cd0992133c25f85950756216c24d83bd0d9a21c43988849069e2782438c5a90dc3169458c46cd9682346c1058870877b15f436686e1168105062ce8141077a01ac01786bb11d31c442f7916712e2119c259898f0c360d242f4893b05791aee017806b0986131c42443bd82820eac0c486bb077a1aec4a188df87ce3e9a1deccd916820ef493746bb82e605d4587400f801e1aea046c00f0119144600785108213003c084447b801e11ea2a2c00f0a8908ce0078232918f003c4f442d1801e0b42462c00f16d922d600792e88567003c15948a9801e26ca38ec00f0e391dae007876a84bb003c12e48a7801e529a248c00f092102de00780b69133003c9d7481f801e207a157c00f055d043e007810e9127003c8db40df801e037a448c00f2209025e0078096911b003ca424889801e4b8a443c00f27750d36007834c90f7003c9f047ff801e1ffa25ac00f096921e60079388820b003c082434b801e0d2a1a2c00f06890476007811c90eb003c84b437d801e0df2439c00f14591dfe00792e68ef7003c9724779801e4bba3a8c00f22bd1276007849c8e07003c83a46fb801e423232ec00f0cb9171e00786fa8283003c2ce87610efe05022bbc3db07de4324632954a8ad70f2c4a5414182821de42ce83ab0afa1c3c41d856b0ba615dc5948b190e062c022bbd16d134215dc3c583cb1166))) (q (q (ReplayFast.packedGroup 6 0x7bc17885bd038a405c18b40c58aba04e43a7839b02ce1cc426984c509aa23c418a80c4873f162c8e0439b8aba1cc409c85ef0dc634d415b4139873e188c1be86250c2a44942ae80210736536409c801087370e6c266859d0aba131431186250c2a170448d9162877334a41d58aaa8273131409c439f86fa189430a84c520ae24721cdc9290e6213340108cc102da084c299416d89c21c3c398816c86ff15f4a6c84cd202d0df62ae82a68273458c05b815b02724794417427589ee152a122c24504e90c7e786835f1de90b7e2ae85c0858b1dfc3ce42c18d0a127416242b98aba00fa15bc0070b81042623d810905710a9e025917084eb08f4017426d9c8e48fc33d937f28361e3a134ca8d04d20e8c60b426984d233b49278b7b074e2a32134c3ab151908b6398870f09c2171a0e2c22d146104fe3ea813e837f07140df8b3e847b01ac4bb8204845b0e548fd413f873e04fa113c299147507de2708555259e14ea0f2c14b01e2225427b927e818f07fc10083e1018d05c60b88a870d72331a0e6c5a115e906fe0df86f4838b06fc59385af0b422cba0dfc5a90b5e34e202fc1bf039a017a0bacb1b02ea11720c0c5b9000d05d658d837f0b4216a458a414182460ff209fcbd307722f9209ac88722fa453207dd2d7045503168c684591656465ca4340558da6321a01dc5a910ce1e2c45994fe80571cc448787fe800f001c1338011800e45dc00880070b3201545658ac714d22a3c3448e471442502c4588859056d004600382670afa001c2cc8011005603ec01d8597018a13141728175028204d426e813f09ba26641df948b15122a8434791d4827f29dc49b8a5e826b29e454c8aaf15520efc39084df291503165438a97156a131455382e502ea2b5c56087830b8a1a44a7980c5109a1ff4a6d403b827e03ec0158011000e16642cb857d0eba079426e81350c1a1cc423c859125aa415401d94e327e217dc92781c5102a3f242d28309143500ee306873125aa11e4144875d098e2634206803b20f6488c1b88959096e19ec453413589ba2e5c09a8a7514c22a3419485a104ea1c148358a90826b2e5c26e818114de2af40e28a830772168426388a3026a1a3c52c84c315a61cbc1ea41818d12158c3198391143e493c1c7818083cb2ac45458a650d121994237940b224622c45548859263e11e209fc007005603ec09f418194b2158c52840fb800e45dc07d41358e120f1409a417585ca11e426984c50966458a09ac325026905062628980826b137413491d481f700ac00880071c8e16642cb857d02820c7c2be85970b3205040ba81351c8e2c2c0c08abd14de16841e280fa8303158c52883a1143d05d62be85970b3205047239418826b183423c8c69046a17dc26b813520d60dc20a0ce4706f248fc4509277001e41aca0d865f076e05bc0c0843d03ee00b421682a7063208a40a08a8b11ba0a74a1e8fc8828311bc0a0873106e21ffc26c8579109a21640ba9477038b29bc49b8aa282eb2ad42f58ad082831d6427587ff0e5e05044708aa90bd62ae20a0cb4f073500ae00880070b32165c3ae806b0e2200ac927920127da00e41a891250e6a21bc2cd94e3069619d416081f7105500ae008802b040a015426a84d302810156008800700aa493c0354055802200ac102806b0e22001c2cc85970eba1cc423c860d27da154c2338591124e038402a820500d61c44398855307ca05d41cf90ca82eb2d3c3cb822d0726089a02ad23f00aa0edc0ba4177860e26f20bac20508f2119c306806b0e22496c83586752196190432491e303ee0f9495091eb05e900ae008806b000e506c51b85990b2e391c93b906b06322ba421e829d0cb6120a008c011083a001c00885990b2e00ac03d884703ca44940ba81c5005605dc1d38ae682ef00ac9f6807b02ee0e8c60c4177805601ec1d1820b16aa301c5e28c3305fe02740948ebb1e5a3b220bac0070b2e1664015807b02ea0b7c003801102ea079489285970b3200ac03d857d02ee137411e8a4b14c22a3438485a324c209b48f487f0847b15f400385970b320044015807b03ca44940ba8847054e05dc11e83a1142a287c2d192610fea219a11ec46f078e1d645098a47051a0bfc338884f2402295a0bbca8b149e299455484df0b4649843fa882c82eb001c008859903ca165c2be8177224a00ac03d8175074e05cc11e8851286a15d45bd423d841605cc3e583a316a22d4c2d183c283cb1664015859700f61c2c8b0893f046a31a426b4177874e00ac03d83a315c105d61d3817322c2211c5c281e5168900460089177000d045e87b9387047903161728ad70e1213743ac886712c6212a008c0070022031408b8519000e05d44fd839113e6493c1c789f682eb165c2cc818902ea29f41c88a21249e53520bac17515060e3c1c8926c82eb16a4a7f88ad08ee05d40bb8fae82eb29d44338a78822f03141be811707262c2208bc0c506fa045c062837d077a06241e683bf02ea237a1e6c1890b32165c3ae8b030ac62c1c398860d069a06421dec59707262c121bec3cb292d0316062813f950e0e3c1c894da818b031492783a30726304a062c3a707262dd2008c011000e16642cb802b00f6031409f831f94320e84525413f8b2e1664015807b027e0b7e4f981cb874227da09fc13f038b28841d08a52827f0f2c2d480fb8e16) (ReplayFast.packedGroup 6 0x2c80680051f0236d47d0819d101603cc2b887ab0f7e1cfc0dc81ef02f6021c789402780164034013880b1f4200d400280091f0100d600585470b81009e2a3800b0b823fe40138edb0016403427b87b1108a053c80887af0fb200147c0815b01c600d4233891b132a098c1418fe51faa01141a0936526be4a642e790030546125c9f740359ff2009c76d80051f02002c80684f70f62211442987ab0f7e016c13a851f1b6a3e840ce80f30016403480785710b2611fc9cb867f1e25009e005900d09ee1ec4422814f0f5a1f3c3d787a1000a3e04013805b01aa033c13a8fb91e26147c0f78b2d201e14848034027a022119c005900d036600147c0800d1f72246c00482831f423f541569346801b044c10a400b801616e4804400b800a3e0402585470b7a001a004c0ff03d247f2002c0091f7200142dc800b000e006c16381ab1db5002e00480050b7240248078523000e0a9c46a400981d616fc2de900f201240340a58523004e400c27a84510012274c7a88fa100164c0c00686c908fe1204a528eda804f403c2df90090a4616f48068e57006a10040138f5109ee4b0c0048fa108aa01b48088edb25b212dc0d9809703ca06e40ee84e71e25009e01a84010b7e402480785bd01d6048c0b084570082009c8c493b71f42033439b89d3224211544d786132021010680785bf2012148c0a585bd201a3c4c0208fa10ae2068c9954041806a03ac0b0845704c6100402785bd0b7e40248078e57008253ec276806d1db600c4067804308aa40444d892d9121212dc04b85df045501b624b94a4806b403c2df90090a46052c2de900d01d6401c22680091ea2002c01a8041004e13b478993030a9612ac0069559107d00d6075900f0b7e40242de900d200e11340048f510016048c29e85231f4203d42b8929d00da1ef440385b516461dc455b823d2551009e07c81eb24f5002e0dc93d48013148c72b84f701e24da406190631f4207740d98f1311323b6a002cfb9022617040388fa101ea3ee409d900d201e15c40048edb000a021444b4009a01a3e8480785711f7204ec0918e570012002c26684bf00262cbc01f8174802708040ff8e4305d60bbc24e400b9f7204ec7d0900d201e15c400480e708ca051c00584c5002602b40138081273627648034013a01a3ee409d8fa108ca403c00585710012039c00980350d8a401c027888e806b3ee406893971e25004e33c84c5201e3e847dc812300261b7c10082bb2562401c78980d10d89002e2b8893b094e002c3628729200e12e4789400b81ea051c0688f130266401c29389d9001603ba009d00f098a19e436f82bb200e1b1429380d1012a09a478980350ea90026073900f028e395c28f855f0fa204b494f87b700261eec3da87bd1e26020400487e50f82201c07e85b30b6a129c1df93e320020b2417582ed05de3f9424e871d049a02e41898ff8819b13b4806851f201213d480180cd268a3e0480785c10a7a010426d8fa11db615c40d08085218903360dc80cd242e3e02066c1131f7201047d081d3201d030e27b87a281233e84038c0c3077a01c47a88567287901c61de900f00e202447c080ff25690246083809080e305341de84650186063c09d811300e21e047c09153021a149c3d690070f9e013c10a80cd124d01c63888e570a3e454c7c080710a6214d480089c90b8d004e06880131e25063e19c80c3031e02447c080ff077a157497f4091a002030c8418f510276044c0788091112a4d4428f8365046a31a47f288f102d6402433e886b200e400c81f91eb21ad02467a8814d027640343da87b30f5a1f3496284fb201e19540028f131db602449da418f8672403c083c0c300e23e048418f510276044c72b823518d2063c44a851f0a46149c804900702d61d143a1873d274224e408291b3020e13ec2f28a41004e00b428d8aac831f030c0388f811ea2053409d900d1cae1ed43d987ad0f9a4b1432a800509f63c4c76d9397091e4e0209dc1af2019044e0898f81038e403a089c1b9201e07047d080ff179e030e104829c812b034478984bb05de390a03acc65121900d623f8287006a400c2408112806b0a1c23f813b00fa01d404a85cf085e13b4061850b006a402209dc1ad02274e5c76d4035850e0a247fc815305063f5401a827d1fca011413193971db606b406a813b012a273c80340c388fe0a1c1448ff902a60a0c7ea803504fa3f9410e804504c608242be81a91ea201d4089826f0f5a0a8c93c8edb01aa08bc3c8407584fa0a1c7f2804505123fe472b82831faa098c03a807d0afa1f643d782310bb20ef41e68f510682044c9b6810d09da3e847c0842701224fac0fa818f096a0a6c06143cd80f2142ca6b9442877b08242e042318fb21ebc3ee884502a600d4217821309da401c0898f510a160ef4804805b0a961484807422f850e01f404a85cf085e084c803844d0ace402204ac28705123fe40a982831faa09f47f2821d008a098c03c8075045e08c41518339068249e47a88edb0242421c04a8fa0877b13b4285813b2011025606a82631cae00c4276850b201204ec04a90068277113410887d324be3e040dc851f0275025620084b923124b6404a86170372117c23f945887374f7c85590be862f0d0c40c40c5818a04e62ae81390bde0e6c3a781670e220bcc23c84cd00d610fc9d0886903e2)) (q (ReplayFast.packedGroup 6 0xd742ce83f081cf006407940d9815221bc3998019009a241405486a9237603c2026c0bd0152039c001806500c6013c025806700d201ac6a282070b7e14f44b4802f18ca013418d817d000902f607380191206000c4f580a9009e012c6a285bf0b7a14f44e689bf0b1202f2054c0a9203a03f405480e70006018c034806b0e2203bc07a84d7216a00bc15385410b720d7406c40f5800601ac388804f0096262c07f85b90ed203d207fc01b0006018c25f80ab131601ac3888065003a1d9c22d802f0a82046a07ec0a900ca018ca2540a980060194031804f009602a42df85bd0a7a091410d40a98152006400180fd0756241207ec049009607fa054c049009603f40ff8065003a023c07f85970235023e00c80e71206000c031801b00ce4b1c054832111da0c2404740fd80ca007408c80fc81ff000c00d82c70ce903f600186751382126c99f401981fa006c00e81b9030e006207ec06500c636da07ac53d005d03ce001858911fd039e00183ab01cd03c600188f3120223ec47b88ef0c6e23fa077c06500c6007400d80490096019c0348187089225a2073d1770006039c1c9899281cf45dc032806301ce086c45f80630006019410d804f009600bc2df853c81cf039c80e9177000601240258449027200ba073d1770092012c00c81ff12090356344841881a319849a740cfa06a4a2481840cd8f8a3f3a060c477249901361ee804c817b013c0258524809b090c05e888c803f22c47ad40038006239c723800311ce018c00d801f00ce22ec054906b047e45dc19082d48033012c02481bc80070194031801d0036012402580670182238c02688b704360e94461800307fe061463288bb06420c2400c4003800601341f3804d203a0304471804d116e0e94461806300ca086c024804b00ce488445d832106122172026c00311d6013c02588d9009a168495088d4809b030400188e311d601340e283c9060e1a2433185e729fd0136066816f072a232446c80c111c6198c00188eb00ca018c027804d003a012403383ef07b6233c17885a508e243ec190883d04a615f463288d311aa04640fb40cd872a232406088e3074a230c910946501870c6404a80048183131446788d9000623ac87e84cd1199000e00183951191000e8b088cf0e5a01241b08039116e02d400140b9a59e482428a853b0e32084a058c5b10b4e356202dc0b500b502b61c988211685025e17f8a26812b0c1c0e240918e22177c2e34087888246e2040c6850cba0a6414a4075a6ba206c343407194d21614530406d882a01b40858a8480db042c1d283951491016e64984070d1611b425740478a7a10fc27094c7238d010e287849f0205002e33d87130eba439c86c90b10016088c08b903b28260642020c319000900de1628535241d009e2ac803e80471b745cf400380ca01a403380630006557c00d80ab004e3c5c6d48023249e00dc4738395119248842948c6516763c1c1fc8005056a0b04246849905d242ea01bc0630006006c05580371e0e06bc24d8f26806f00dc772835d00460194034806700c6000caaf801b0156009c78b85951e4e068c77e8b3b00e900de011806500d2019c03180032abe009c78b81a703363c1c77e8b3b18ca25a2011c06500ce009c1bb8f1680073aac0138f1700ca019c8aa8031004e3c5c0278f21009a3c340258ef5003a000c0118ee523ba0d741a480411e1209944e387dd0fb6211401b8f07086e051c3c94037809e3c841ae804109da012c77a8037029616fc7914037809e3c840258ef50b7e153c7914023804e3c5c0278f2100963bd40318145006e04343d587af0f621ecc422804320fe06e40118894808700c40138f17009e3c840268f0d00963bd421b80471e561d142a88f22806f06cc0d28f270b7a3c1a013c04d1e1a012c77a831f004e00dc0218ee5025e1eec3fb80b0808b0fd40024043809e3c841ae84ed0082010c013804d00960c7c77a814900ca018c10d85bf03723c8c497813080870fdc78340418896113478e850b1e4500de01b833f1dc900de19c8036804f012c77a804f1e42008e2938f28802f260c9bc8acb0b4e2a9a006c04523bd00160028f81001a050c00b900902a23d4407b813d0046002c00b80051f02012c006900902ae3fe44d882f2804700147c0800d002e40240a893451ea1005e00680051f02395c2df8fb902a605347fc8f5101ee005c00685bf1f7200147c0814d1ea203dc0a1813c802f155429a85310239003600580411f72024400580411f7204ec08980051f02403480785710046010c789805b03f6400400b80c100da00343e687bf0fbe03f41e885b6802f016c0208fb90226002c09d80272012403c0118043002e3c4a036cfb901aa0b4c76d405b80823ee4089800b0276403c80685711409010e06886190ca9008e005900d201e15c40208fb90276044c50284a7004e402402180178aba00147c0800b004e4024020900f201a15c400b81fb20020384232815f009604f401193e3259a05e408886d511e20fec2fe8c7513ba178a00bc1fb002d010e25380272012403c0028f811e2612aca5090068083009c2df9008806b30cc2d78c3e804f00147c080271ea2492c01a80eb000a3e040138f51083e4d12013c54700161704013800b201a151c0028f810096403c4d8901108aa010428f93691f4203fc0f48bce8083) (ReplayFast.packedGroup 6 0x57c0a28057150e01ac4db817128a620c202bc1470afe104426e81450e0e015c426884b10c620cc917834309fd015e0ab81470afe11bc26e8057028a219ca1a816d02ee01ac1d28e4715b905de14b8411006626dc1d8883516821a0c8c8416d8c0606e40b980170c62492456b8605018a2b6a0a3c1470289057e02b814502be17440b6883102ee33a454b84dd0b0626da0bbc16d1062057c0a2831702ed05b60bd814506f20c140a2816d223a0c9c38385c30eb213743cc944d09fa015c560817d8c0611e20bdc14502ef0e5c55a416d872e2a5a0afc145072e2a5c0a2839708de19ac55a84110afe24549174157828a508ca0b41538b4654720a5c145156a0e9469b800b029505462ae912880af051402b8151074a34da0a8c057028a002c55a814b872e32c202bc14500ae051e1d18a9680af05142bf846f0e0e015a0a2cc1f18620514426943514ba01ac3a04145986219ac2bf841108de540209ccbbd0ace43644b5407b846a41fa02ac4e5066a171a014d27700d5003e9bf800b801645dc7238ab1074e2e62005ce470016211c03d400b801e00a4005825f074230b2005c139028e003c35790e7028a2c2c03580550015051e5cd8147001f41ac014800f1a5d00a6014826717360e9c55a4147874230c203dc6af028d00a62e786af02721d7438590e7028a003c12e802900ab11bc3448309143a161c0358ae30b520f2c0a5817300a900a63578005207650a4585806b2826116c00389e10aba2c72007d0e70d121dc4357813904da01ec00788a129a249dc574831900520edc0f6857d02de001c42a855d0a0e15345928aa8806b054401a8af682a316a40e6414f82e60b6a0a6c5170a021452095c0e320fd02b642887cb09a101063578309008101860568061029a04ac5f190e70e161d7405680610e62157423c860d01fe165c00381c50ef20864035853f249e07a40f89285027e076a0a6c205038904ae1d581c4815b01841f48be502562bbc5ee85a920490186030916117ad018691584a70ebe2f8415c806117b248cc4a080ad09c205b4a39920106b102b60308bd9246625045f082b9015a2f542ca80fe815b2f745ed859f17c201845ec937f17c6198c91986030b9642fa030cbe105722f74056889d223a01845f190e72a0a2f545ed859f10cd01862538bdd0e5a21b43c38bdb15de21bc900813103e20184a4340ad97ba13745f0814d178202b45f186630b024bca056cbdd21ce54149278bd517b607142cf80ac829b0e941338be2829713cca03412b8256267205dc6ad0175052642c88250cca121c35a809b05fa48ea041c665214250dc0418946828f05dc0204145828a2de41d38a8a828b542c7238ce6827304e46558e4707222e5209ec13919560e4c555413982722aaa09dc11b2a8904e609e8139249e04ec5f7813922ee349c1838040827704ec4238d2a82772aac09d8b1f283601aa09dcc6103722aac0a38d2727f2082c1d3940b172a22c409d885919ca04f43329221125605bc69192451a3a00ac04c81450d0604e20a3caab22ee04e20a2c6fb103e1a9c67e8d250c0a514209ec3a3185504ee87383b882730eac69440758ca219240708702806704f4505813b141a00cc44e903d00ea04e4507413d828a04f4504813b141a00cc4528e2300ea283c26684c513fa27fc2368695088e12b209ec13b141a00cc44e903d00ea04f4507414580ea13149bc413daa1a442a09dce4713e6072c09d924f13e504ee03a839113f609b41f588a08273502c4fc403393da064c019813913fa24ac50386ff0ff6281209cc075141e1d8c09c813d140e0ea44f7805113e61d843428297027627fc239887b103e422c50581c50c0e282209dca070cd21bfc2be813b0ec20cb49108711140e050c1148239028a08b4501414582de1a1403a8a0f21d616ac45888ad10c611dc2eb840f028a1294235924d1409051605383030a2615942b4801882870a5c9108fd10a121b0209ec19313da04e4827813b9402160450241398ec60ea463789ed13e6281c495805081231cc404882f2826f01243a84133860e0012048c4e10e1e459c325867680eb01d49158a0a80eb1abc1338a0d13f24804504841d108e07141d2830700ea27dc0028a0712560c62001c0030121020600180808263000c15b412f8006089a015c003005500460018010800f000c003412d8006060202cc00300b1047e0018848823b000c1ea411b800626b208cc0030c51045e00181f88227000c4994111800624f2086c003124d041e001830c8207000c45440ff800626c207ec003226503d6001825081e7000c45c40f1800604da077c0031245039e001842081b3000c48f40bd80062472054c0030bbd023e001818a80ff000c9ba406980062462033c00312250196001891080c7000c487404f8006102a026c0031215012e001864c8093000c23a401d8006150a00dc0032129006603f800386fa019403180a90436012c054804900ca007400d81870006023c08c400380320194033806300d20134054890711f623fc2d0801b000600740c3844f0097006405488fb0092000c027801d0036012c2de82c70b72165c0c3835d023d02a602480a9000601ac4508350809b02a49134049809a006448280e7017a0194033806300d2036448386890006006c024804b11fe474c47b84bf015623d45e488fb0a82)))) (q (q (q (ReplayFast.packedGroup 6 0x492c0ac9345028e01f400c8e4326e604fa03ec07d0aae039a044c1951f45004e0ae91ef0112036c0bc806b03e607ec91080c707ca05749cb801302f207cc8f7806b0d0a0b9c17582bf13820d240ca8a3c82f340a43bd401382ba022406d8df70ef607cc0fd8013018f4584063401382ba37dc3bd81f303f647bc0359221272e2564009415d82ba3eb20afc4bb0ed601d425a415d833e3b7a0a4c55d0a7d051e37584e10695041e035921906a1023e06e81ef2aa5020e234808e80b708d410d40578d7a224c246854480a7157490740478e62138433b87ff00a5006608382930d0a2d2c15f80a704720062013c027008e016c0438083008e015c0a3847f115a11dc3c49377202e52445644083808e015c0a38ab321fa2aaa02dc057028e199456e8ab521d24ddc0af858b07522b4445286031456209498083d2808f009c0088057004e016c56e85670e1e051c236868b029206e402391c70a262b04565878309b2161485f8e950105011e56e840f008e2b0456587830735011e2b3847f0e62138402387ff2a490526357847f0ace0572041c84d1c46216404184ae80b7009c008805b0a6611fc0a3846d00ae009c0bc90fd0ace1c3c8e3804708c6084c20b814882f305e42d28ac882f31a2c0bc88b11c4612b4218853282f34f343b9405b80ae051c0bd805b157e43ac36588b115aa216439783570d4e05e20bdc0270f05016e0a390fd00b61cbc1a78ab680b743f455b90fd21d61b2c4588ac510b22194301868b08da388c256843123e605e2013c05b004e05b20bccc93038905b64a0923301fe16f4003405b80ae05b402d415f8cca15849bb415d8b82538c840405b80ae016c3968ab30ebe051c23f82b9202e1a2c332847f0d5e538c43a902b081e51fc9ec870d104e1d1c445931e80b7051c345866500b6162c9bb88a5104a21643e186b1081e180c3af872d05721d3c1a6902a80b72aac0a3815f0066169c02d815c82bf00e435b405782be015c3b6415f84ce004202bc641231e4f440a3857d0cf61a0c320846d0cca165c0a48057145616940af40578eb219ec341868b0cca02dc5688ab500ae21f4147828d150e09b40e240118b7200420bbc60517e9057e3458a2b010e22c47118859095a4c2c21886030bf20d1a0a4ca21016e2b2a0a3c147154a05241338aa682bb1cb40e286ab0ef905260a38aa50cca1a2405b8087143622c4457868310b225f4a3b86b1038a180c0ae8aa10d4e269ca0e8a6308d6091c6dc8a4d258e15f40a4415d8cca1a240a38aa5010e22c442c86b10c061ad417e9477038a209405b8a1b0d061c2c9a78a9f20b2103c341876d247615f42424147828e05745538087074a22c452688590e22219430185ee828f05745538689028e2a6a0aec15d0d5e0ae4900815f02ee1c3c2708653075905de3b1816d88fe16720afc47f0b8203ac29f8a9d083e117c9a2858520562a620aec72d08fe1abc01f918f0c82055c2e080eb08be135c23385e124662a7c1cf8a9882af16f409641478a1a2a7208bc89d0f1240f40a34087a81602dc50a808714be0e541c78a71249e291a043c0b7281628540a38477010e071408b8a63240a00cc1ed8a6918ca451423885a51156291c369857b0afa0e940b7880114e1045e04381c5281602dc50a868902ae138c1db950d18ca05e45238117074a1a320abc087038a502c0ae868901e205b2043d40b02ba02dc50a868907920c1c271815714c6021c35292490882224453586030a66298441b8a6482af4904a0585a514d1051ea0580b7110628540a381c528ee198c7238a70828f502c0a3815d016e285414b888310521a240ab872114da057c0b6c033280e29a20afc68907b603c45348a6308e2169425684af086202cc8f082f70c060b820abc7610d1243443b983b72a1a05e453485a514c62224864811705fa0cdc35a414782be055c3f4940b0d12114c0a39407006605b452f910701e2091c05181c482db1a24271415fa816051c0af940b0b4a298a0afc45329fd051ea058a68816f1a240a380b680830a8c02040b7816e055ea05815c828f055c45840b7816e180c344847902ae22c4a05814682af216489e4147875229c205bc66706120a8c2778391110a220c440885708ee40f4a058147016e297c53491451156169423886d30e4215f42bd83a914da05bc53886a712ee25b4523924714d502de0a38667061213bc440903d2816221486183910d1202dc1e5803302ae057653394a914d1055e53180f114be29b41f787210bd902de0a38667061213bc440903d28161abc2fa910b0e460ea4533855d14e229b453180870eba183412a80f1016e0dc20a3c667061213bc0a38881207a07141e4949320a6091c3f38689051a0b6492087570da2122c254940b02ae138a0a3c881207a0714a498723028d055e8838a628297055c0a582671581052e0a58abd22ee055a0a5ca7b02ba052c09b8abf073a287a0aeca7b071e294209bc15d18ca0edc09b88b1082504de42c815d02be493c55f886512562ae437f922102de1d84388860515761a9c39793fb0ffe041426c813704d2252455b415f82ba24ac55c866128ee07120aec14b02af057455f414b94f6493c1c88a1e828f502c53340b985c65072023c4e1008e014c05c40118b7a00420a2c3110526527202bc05721ce0a941d740578296051c2bf841109ba) (ReplayFast.packedGroup 6 0x105c07e909c82333d5c1a18fda800311440004117894200ca08ac7d7027d044e02b874e820f16f410b8edf0226058408380328227056c75e81d31dc1037e6f0929526820b9c33c80de82170684083c19d1d71016e083806b04362ef49e0807f00b6504c3a7810b0e1641ac8bb874b0e5e01da085c3b300d2042a083c06b177a4f0403f8567024216ec29c405b80d6016a057c3330481022603480e3052e1d849468c65232a022c44c904b066a087c201818700d60b340e24069820e0a5c5a580af0226159c2ce855d01d2022408a81170c9e01a43c14117a02e011480c4089815e0a5c5a581070ace16740444113852e0af49928115015e044c2df829d0c9e01a2089c1130aba05d2089c113022e0012089c76104421cf43a1838b0b8e15742b39262815f044c3a782bd264a0a5c09880eb044202bc1c24113857a0a5ca4d93250506119c313872f0262119c141811b02261d2c9fc85da822f0fd480d41158e5a1e7c3be40fb82ca421c101818d01f503be56e8a85278a29c2065c5c90db62d0202bc4c500ad02ae062917701d1015e09885bd09aa5364098816700421334062821b01d248ac065889301561a8434d8025038a096c3c184cd272e006c0108ff11e4a015c167900a819704c40b380cb050a02f2065c13102ce03bca6c80c5043603a426980bd021a0a043078a80815f2ccc1c5401b815e0dfc2b3857d0042133426a84d30036032a088c15522b5006e387867322e64d8c00d92ce81970434387814d02c621e40888405004502be1bf8cc10ace15f496791c30c4a02f40b0829d06fe1b0c8e140a7a2ee159c266859c806b02bc69d862f1a7a0e8c01a924f074e029a057c3ab0c5d029e05380af0b5216bc5ce40af975a168c5d240a795da2b9c2d08ae4812f025c2668a26812f029c04b8a2b007e05b2053c097145615740b64097812e46d430184bf234e286c512893123a2287a04bd0e71452097c2e184cd144e2e2c04b80a708e2045406581c5010e02bc458828b0fc5045687385e88197025c23884cd144e0a6c057c761074a019c196822d022e287a053c4bf1435029630285f4812f28841d484b115910076388841b0d0a1c4462c801d053204bc08a8118803b1a1462c82bf058608e405280a7003a039a033c067149e032c04b82f914b2009c8738a4a812f003c4fa406794a6019c2c0813929d5019e529809714ba032c52687951005003e033813900ce025c52e8a53019629342d280af14b2198c8e9883d0afa293c2b3870f001e1bb437c911f1346291c3238163081e1094392946314aa451430186ff1fd9003e52980af14b2025c52e80cb149a1694331883d149e003c0e2829b0ec211c41168a51022f499412940af899a019e0658a4b004e296405780cb1496009c52c8a53149a11c404b8a5d0d2a43f48918c0d14b5003e52980cb149a025c52e800f14b6019c8e98a5908e21a5489180af818a2942033c00f14b6294c2c08a4f0b0a292c2be809714ba032c52685a508e20f2488d88b1115a216423b80af14b24dbc30191b514aa18142b3870f14ae1cbc02a874d23ba0d9c26c945700cd02be529800f14b61614057400f812e2974007857d022e293c3b78a13016e536452c411781962934529809714ba0f2488d88ad08ee003c2be88b10b4a11c43ab84dd0af605bc4008a132a1e436452a400f812e29741e480cb149a294c88d88ad08ee524400740cb8196025c00840cb812e29742628a590196296c05b8e471425032e52980cb022e161425f8a4a8197032c52484c514b2025c52e868914a61c0452784bf149614345288047808e25c208bc4c514b2025c52e81172969032e2628a59012e29741ca8a5b016e1e9450940af899a292a04bc15d245629648b08027149602bc528813d006629342d691cd14b6198c04b8a4f107a294a04bd22b14b245840138a4b02ba473452d872d149a04f401980af007e29444a092330856294c1b68603102e0e5452b8a490d46025c423836101960fcc523415da45629648b08027149602bc528813d006629342d685990b2a296c527838d14a504f609e9161149904f60578a51259a480452381c514ae1e3401c8a48815f166c8928a59004e292c0578139a1ce296a057d12514b246f40e2830710de0e540028a4924d60f7c2ae94130261027654a802715b1026e396852c812f18049c985fa80171e9423f800b041253449be8097046e05fa04bd4d1280a02bc4e0400b8016161c2c6937d0279002e04b809b1f9a002ca68937d04f1002e7e6809702ba5344035809d08fe04e486c8bbd085e097c411800a82bb534421c4139a9a253ec0358138812f11fc4688fcc812b0c6400281c5012a025a0acc6e5174d00d63b88034828f1b8c0a3405781da015a040c6f1010104fe03584a2820f1d8418040758cb201d202ac76100a9036e924910704fa11042ae86a5097a0bb412c8737231a01cc9b340c7a0260cf47ed40a986b611f2044d017206d01f67d3819b1ead018e76e81b11ead000e054800310e608cc031401382ba47bc009928d00fa1dec310875f1bee39ac0b883cb145d01f60ae807d01124e5c25f8e4280fb065c03e408982ba4e5c8f78013011e085c035801908b2156c083407d811201ac0ae91ef00264a347df807d13810226035815d23de004c9468209065e2704044807d84021c448f780db272e)) (q (ReplayFast.packedGroup 6 0x2f40ed87110afa00cc2b38131204a07c408d80cf0e5e435c011404d807a009c2ae80c50e6208f40e087110d1217bc3a581eb06da03fc19483fd02ba048c890403fa44e157412640218e5a007e26284cd004e007c1ca81c6803f0084062814b004e00f40e5846d02ca170c335801f038a00fc91581a8807f11b434a85ab077e3d6c45887fd03de255430186150982073200fc75b05221a641dd922b10c2007c0d440218e1a008201ec395004d008626680210c7e00f430e917308c21e143a48c5d24060d12013c057150e48ac02b8a870e5a01340f282591506009c01f8179099e132408e83a500cd015e02b804d0296028439782dd04b229dc2198a5f0b56079406c80a715061c54498913b115e180c16b91c314f10366026814b0e5e0b7452f825914ee07944528363228229e42b3811e814f028400d872f05ba09640f280a718de29fa050c057009a052c0f28cc10141015e12c8a77009a052c0f290eb115a1e2402b8a83004e0e940bc806706e6034e1ba80d880af0794266805714ea159c9bb8a78809b0134068c12d05bd0136069804d150e489c396815524562a0c01f811a809b013410b82190226043c2df825914ee1a540698a5f12ba22c48a08859021a473c16e811f00ae03f454180d114fd047e12c8a7701a61d2c3a787310c0621fc0a5410d84b229dc08e810d023e1cbc3a7814b17e20b72026c03304b229dc9e08bbd009a2a1c44d85b104b50136069872d233648ac02681c502662a0a12dc3e7204909668b08a8701a6079426284c709862a0c12c814b0aba1cc41d2808700ce22c408688590e9a180c4324259a2c22a1c2628a830d12079425f8a750a1a29f212ac72d06c1094651081ef0b02161401441118b521c9409490691026137c088852e806f1c4401b40af8c9e02ba126c155026105162c48af0811b1a8433c8293011a0512001c76100050916122805900cd09161d281a8814f006c31f803d014e18741ac906f13b505e653a83ab02f1060e56581218756060a039c06b00b604845de807301e9073e7d78f91039e3ca20eecf6d03ba3bf2085c10b16e5046e3a5811b0e8d090e388811d25aa1d2a0a4c219029103de05b81ee816303dc05840ef81ee03ba065c0f70195045607b8114848303dc540423f81ee45d208bc0f7022d027607b809c847b03dc20a406d81ee01b209fc0f7027d03a607b80e8846f03dc19b405181ee0142119c0f7076508c607b843a845f03dc21a402f81ee00ba115c0f7255d089e07b9524844703dc41c422181ee3bb210fc0f72315087607b9016842b03dc472421381ee314a104c0f718f1081e07b8c70840b03dc5fb420381ee2ca20ffc0f717e507ee07b8ca483f303dc58c41f781ee2bca0fac0f7160107ce07b8ac883df03dc51441eb81ee29c20f4c0f7157d079607b8a8483b703dc55941cd81ee2b520e5c0f71549071e07b8a94838303dc56c41bf81ee2cc20d9c0f7198906c607b8b20835b03dc5a041a981ee2b720d2c0f717a1068607b8c5e833f03dc644419d81ee2ce20cdc0f71679065e07b8bec832703dc6a3419181ee32120c7c0f71a31063607b8c00831703dc6b3418581ee33520c1c0f71ab1060607b8d5482ff03dc57c417d81ee2c4a0bdc0f718b505e607b8c9682db03dc575416b81ee2cda0b2c0f7159d058e07b8cca82bf03dc633415d81ee167205fc0f700ce1054540928d017d05560aa855d2402166c39a8bbd02ba521c03991e723f905765de9335290d05562ae81f1043214fa079c0f30b81053607b8beb0b122fb209ec58f1385042e0858f3d03663b1a01ac771006904be50a80f707562d82090c05b0abe5452089c0f70bd1043e07b806b00ce105405f402980522862081c15f081100b613f92c0804b48840c1802a800700b4012800281f70ca412586932181029639080a480830b2402040f784ce00449e840c38d5e030a053c61d014e044a06ac7230b56035201ac1b90b5e16a401a40db837e16c42d480db1a1503360538006816303340588d0d10e2346a066cb310dc22d0205ec15320be54aa04bc329079e137c31c815309be18ea02ec0d916fd00ee9c381028053025c50e400b98e629ac00583ab18fd002e00582671901002e8738c5700762bf4014800a8077017401d8c7c8053439c62b857d14d6165c6318029109a2164055806b18fa493c2b1825f18d605f4154402989ba50bca26879b02de313c0148afc8077439c62b83cb0016165c639803b18c5002e0058a6a80bb031400d84cd18d6315c2d78c7309be20b43c588b300ba31fc172856b18f501760628c6b0b5e133462b801b18e6137c3d3882c80b301741ba880f00b20584098405d817a0164312811280b30cb402c908f20ee05ac14080bc80b30cb40b28059027203ca02cc0f7065a1cf411582710e721cb406680592a8a0e2c46583eb05ea131402e40f7865a1d8408740cd865a1d8463290992802043c39e873904560484aa24059865a1d840668c65213248641508059021e4a6c39c863f2a8a1cf407d4059819a4264328833318ca0cb4847907700b20a049ce823e819b0cb423284d5025e059405e8139098a16fca0d8761021e03dc0664139850a254a07bc2a107064f8c2a480f703fd0336196846509aa04bc1c580cd0aaa28ca066c5bf07be28dc262802f0f060332097c10d211d0486076931081fb) (ReplayFast.packedGroup 6 0x1962949098804f01141f68fc302ce016c033804507da3f0c0b3805b071e0e84013808900c90116022901280ef45841f5407182aa489a032c00b03dd017601281ac80ab002c0b6404d83de02bc00c404b83de319400c40498b12060a01ecbc9037d00ae00581ad047e080c015803309e206fa01dc3a3006500ae01983ab03f100a606e853e804b48ac8cd8221037e48ac0cd82b9026245840fc803f040648040ce84330b3e00940b5809b0e1a187c968893f00964012012c59f08e21c9c0bb401d855e0acc03440159f1e40dc0e98fac801701241d283a907560e540078015001600cca0d81c5003a0f7c014838b03da00ac495803b030629a45618775115a1e24637857d003600940998ac680770eac01d800b006601241d483a5001e00741ef802b00062b0426f8395002a00a41c5816f12562b4437f8949152e07b4a0d81c5025a133456d8025026500ee02483a50756003c00580330056000c1d4801d072a0054014838b03da506c096805901461684012916f00d20dd41b9805c804b04e493580f280070094398800280570eac02483a5001e002c01983a9003a0f7c1ca801500520e2c0b783b7283607143b08a2104a204bc5158725291a52bc4568a1f102208b450e40298756002c019804907520e94007801d07be506c0e28297053e0a845108a2b00561a5c50f850d18a200a200ed41b038a4264199921918ca0a840b78a2104a204bc01583c1143e238401c8a2a80170eac1ca83a50092003c00a87610752007401d825124424654495816f076e2b0c005858113562ab41168ab9097e1cac2d184df02522a7c2388a1103ce2b4405a947d038900ee00e804903724fe41d58395074a003c00a87110ec200ec396947d0ffe071413d916109b20f1c01e9221125605bc0828ac300162a7c0c38471016a169c04581e7009a04a409682df157100f602483ab072a0e94007801528fa48ac04a403b83720eac1ca83a50092003c00a83a91f5205bc01e8a21025e28ac2d483c5007500f60dc8fa902de465449583b71586002c9168ad080771c9490a401d83720eac1ca83a50092003c00a876107521bfc01d801d007a28ac7d48183232a05bc1f58c6f048a227456d911d0d7e15d45538ac1111208b454b90a7156900f600e86ff0cd2173c02481b927f20eac1ca83a5001e005438887610e5a51f43ff827b22c2024c01e9221020a061c045804d025a0b7c88a86fc809b43dc8b0922727822ef40aa88d72862110c931879f244a48ca01ed161074a01241d5800f0e5a1ffc26c83a9144251e450d401d8076173c02481b927f20eac1ca83a5001e00541d482512442465400e872d28fa1ffc87b801b22c200fc93192330ace4e4c51a807704850076910857d27f21d840c1946107d6161455a8a970ace1a140a1801d04720b44187804f01cd00ee37f86690b9e01240dc93f907560e541d2800f002a1d841d4877107963ea487b803b221a15f4128803d045a00ac10e808b01321a14a15403d87520eac1e586ff0cd200ec886825100920e9400787710c6200f400d80a2807b0eac2e783cb0076442c4588863009a1bfc334910d00920e541d2800f002a06e43b88fa902de00f4534924507f2006c0528ac6807b06e43b883ab072a0e94024800f002a0ea4128919507d60f2c88588b122824c64457914912fa1a3c3908fa902de1d8462884df142200f4922812907ee083c1b58249022100f604b8070807701241d58395074a003c00a81b90ee23ea40b783cb0dfe19a438883a9010201943188b970fde09448ca83eb007a49145348a6d00e2314439786a714ca015401d406580920eac1ca83a5001e00540dc87711f520f2c2e793f90e221d841d4851f045a1cc401580a10f1e0194045809907d64fd401e87250ee21bfc33481b90fde093c06d871681030f2c3b886ff0cd206e41d58395074a01240078015075202040508725007a1fbc12780170c5e16a438b913f158d00f63b893f90ec2094400d919507d6028c1168731043a08ac3ff86a70079028e09b8abc81430f2c1d58395074a012400780150ec229a453385a9045a14745324081841a083c1fb804907560e541d2800f002a06e43b88fa902de0f2c37f86690b9e1d841d487230b5e227c3f788b1115e0944431897d2292465402683eb05920204534807109be284404bc88914c50206094836906d61b64297852b089a0cac34f826b27f9015e106812503c501363a988da80930eac00c403d89d2012404040238cc619840b2401f8b8617140b2894f03990066013801f047a1c4400c814b0aba1cc42f7874b0512034a00cc03d003e13340e080230352021c457897d11621fb4013823d0e220efc28f872303d600640e283e5060e03bc05183551cea00140b780fb048e02cc93592c9039a1cbc45a81d5015200cc02581fc803300f4013801f099a008c11e81c10352044c04388b122821c441df804d00ae059425f81cb29c2073439791cf0e221d2c1ba801880af098420b823b0c060734498952f0396091c05d88890dce0472026c56d0ade0062011c03d004e00fc0a581eb22c2072c8cd9201038a1e340e64021812e0dec0a9401f807a007c0d491610042027200fc04d007a071c0f9814b004e0efc01e846f09be168401181c1003e006c397857318aa0732011c14b0b4211bc01383bf007a1a24244823d2246))) (q (q (ReplayFast.packedGroup 6 0xdbc0a0401f810e22b423b855d004a071400c876101ee007c01388891076057200fc01d0796021c4568477115e00643b080f703e6025c0e5802903b650e40b781eb0e4a488403381eb12fa007c92a40298b2a024200fc1eb064a0ce400e943904ee06ec00f807b1c2d009e0f982970ec222240e3804703b650d40b7800128120f6c86493f701e20892010c50302c9005e033926103d500560318293011a016c044810301060082003c007003a0054356800b033e005c2d48208802f0074003819f079653fc456847703d600741c983a7042604bc448817b029e082200ac00b000e00740cf80b103d6068410483cb29fe0e4c0b98471115a084c00090251d42094c23b8381040e0bec116815e802706240004007801601f401c8213072607aa000c017003a00040e980070026009c019877b011e0e6406e821b020e06642dd802b00520052009c013004f000400b800727822ef400e81d303ae246c77a40138026000200ac01d0c6200d40b981208003001c000815b242e2ef49e0807f0392001c000815b2826001400a802701264a0a013c307038a0a6c8fe81010715005600c80070002485c5de815b278201fc0e440018002007400b8f9103a24092000c001039e0072000c00700661dec1cc81c902ae005c00380330ef6037410d8107010a00c401b89e507322ec49e080df003a406c0028f611f220054081827301ae13dc04f800104223f748168027206100de00385bf2069005e7d78017003a077400393c1177a246a00bc1570027001c1cc80330ef6005c009810b0055005e00380dd043605a41cc808f00661dec038853d0972042c00b4013803a18c4009801d019600d4024402b80560062019d0290ec21d7c00e80331cde37ec1e581708067001c00e803303b2075c0e98dd3011e366a019c007003a37bc0ef81e11b92023c6c74007803a001c3b0875f07ce10a2003c131003a001c02981bc800f001c90b8032800f0344003403385960072003c0070ef601b401e8033006e0b9c034802e806f038403b80c8806749cc0194007800e1704003877b063a0064910801d0ace483c379801b04a200ac05b8042800f00741658037000d00f614d8074807700e400c403380be080400e402b8e5a00e4037402585920134099401d801601740fa8725004a0f1400e802b036200cc04a817d037e032c7be4033803a024a015c01d012a00cc09f8051065a00cc00e876102fa0174116809904060674347803c803b007401d817e803b01443b0832d00820074012822d0056080c019805d0d1206fc5e4817d1112045a00ec05d03ea1c941e290d31162216443180a102d6198402881b1009601540ce801d0c060aa402740558cc24c5c302804f80aa25ec8b2822920e205f200ec04100a20cb40508025003a3ea2020c051004a0fac0fb8c65008205b200ec7610e5e1c44082832d0b8e1a9ca0e8257009e1fac00e87e080970144196802500ba07d439283c5014205ac33082fd009617d40ce8603014631948ed806081470fac17480b88143014408a80328043531401040398d5e00e2026c6af009902760668020811b0234010401b8036008204dc0ab0041016602c802081331ee401040978d5e027204ac4cd0041024e0628020811304d4010408384e20082040c955004101f6915802080e70c54010406fa24e0082032c6150041018e33c802080c31abc18c405b8622008201fc4c5004100e6423806122c2002c02d820500b6065c0e28771007201740d285a7041618b40b988510f960f0c01f81fe80c3458402d87710072211c01f8255045e0534030814500b90186030800b040901862c4817308e2169c0ff80ad2499016e164802105720c1c002804d81da4b4a025c661014901162d28a10805f08cc1204021801601140178021038215743988072808b00bc010855d0e621c4408d402f81a200860c880450042066c0178039031500be3b88021033600bc0e04045830a0e4c00c402183720114010818a808b06040c985af038205cc10584d120d21f1c31a80c080434584396818f03260cec0cd81810b5a489c1db812909be11c401083dd031a070405a817303cd00863ac81290e5600840c2404384462ad2016c1e9025207aa013c4010929003e021802700160064199804d008a3d5c0258241001e465408c833f0dca1bb437c827f005a404c85985dd046a020c982901f204213e40ed404b85fa012a026d219017d01160218019004e0bf4022901307ee3f0ca7d804ba80201644bf4045808a010c00c800b10be2714a01919503dd01160218019004e0394294806507120e1400787a9066a04648ee80c68087009c02280e500863f0c0ca81a7035e0fdc7d38f572046404ca1e85952565010e022804302c23d5c03e81b5294a126c8114043804e0114072805b00ca044c15a804300fa01bca2740438016011401380e500b601941c99413204a489c11381b30b4a07ec08982b1005e39d448681471f4e05440d1821305ba408ca0f84910212010c45888c70d5a42748a0818500c24d740b140459dba06ac0db8fc30b7a408a013c00b000a01141f68fc302ce009c025805b00c60d2415e81132132500409d821e809700140138edd05560114005804b0099009e01383ed1f86038c02280050016489c09580650032044c1138393204a06cc2d281fb098a06141838be700c1) (ReplayFast.packedGroup 4 0x1c8c26f85a1105a21343c591411166549c0e28081007e180c03281cb10fe0732002c7610029000e0058003003200e4003800507b6030c14b81c50ec207a40d48307001a1a1400781cd211618440e5802301a9003e00c80390352021c457897d000e00140f583db01860714303835302ca24ac033400d8006006401c81a9000e00141ed81c503d2071c01281f30ace158c0ed4005800e006401c8005001606a4344808711622164007800d046e508435987770389003e001800b03d207cc26f8019007206a407b8c6500ce021c45787230eae00140e584711262094c0e6816f070e0c8c3088020801b006401c800b035203dc3b08889038a0f2400740058016180c0018019007207a40d480f70e4602dc0438c65115e019c4be801f229e05640f58079050221a41e28db924aa3f6c002812706160c1c30440078006006401c801d001607a40d480f7010e22bc4be800718ca005a003c003003200e400581a9010e22bc4be801d03d2005c00c803907d6000c00c83790072002c0d480b7067203dc1da8805003a07a42d7808711661f241e5922102de015c4958165004622bc4be88b110b21c8c10a8007005a0f0c10783f907ee13bc1b5860b0019007e00c919523b6030a001c00b007606a4344855d01ee006400f80030262019c0a481eb064a)) (q (ReplayFast.packedGroup 3 0xcc4075907f278200049c38009007216fc0ab93c9011652942f984bf091a231407a943302ea427c81b8f9120363fd41af82308017001c00081570279001e00381310aba03a2003c06b0e2216fc08d873101d1000e005802b0352000c0f98093003607a439184df000e522c00b4007800e0074005802b03520f5c0f540078032000c049800b03e60034196802b0352001c0f7800303d21c8c2d0800f078a007c0e28dc5048e092c03981cc803f002c0f981e909be00ac0d48723000650240b78045002f00fc0e5400f801607aa006c0670016001c1d081ee800f002c0f980030036002c001807d0352024c04a81e9038e) (q (ReplayFast.packedGroup 2 0x2c04d801b0cae0072006c00d00160272006c00b0136000400680f924f6003490b801d0016006c37e400d8002002c00387610136025400d8093003a4454006845b0386501400a83ea801b002c04d87610ef6116a003c001000e0622000c0070001002e006800700160cc40ab8538801b002c0038013177a) (ReplayFast.packedGroup 1 0xc005800100fa0032000c0070016000402c802e8003001c000800903da002c03e800507d500260008009001601f4008803f2796)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28453 : (runProg 6 (evenMask 217) (s28453,get4 s28453 0) p28453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h91 h96 h104 h109 h111 h112 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28453 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R (R Z7659 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z754 u111 111),(R Z4741 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1689 65),Z5308,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z6298,Z2665,Z2665⟩⟩,⟨⟨Z175,Z3826,Z175,Z175⟩,⟨(R u68 Z1010 68),(R Z4821 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1942,(R Z5498 u91 91),Z1942,Z1942⟩,⟨(R u117 Z2787 117),Z6638,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4104,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1186,(R Z4964 u91 91),Z1186,Z1186⟩,⟨Z2164,Z5716,Z2164,Z2164⟩,⟨(R u57 Z2952 57),Z6937,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z637,Z4374,Z637,Z637⟩,⟨Z1485,Z5136,Z1485,Z1485⟩,⟨Z2354,Z6010,Z2354,Z2354⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7237 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3671,(R (R Z7790 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R Z4760 u78 78) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,Z5364,Z1749,Z1749⟩,⟨(R u124 Z2707 124),Z6366,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z250,Z3875,Z250,Z250⟩,⟨(R u117 Z1069 117),(R Z4854 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1969,Z5537,Z1969,Z1969⟩,⟨(R u117 Z2836 117),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z492 u78 78),Z4170,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1234 u96 96),Z5019,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2194,Z5760,Z2194,Z2194⟩,⟨(R u57 Z3010 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z661,Z4508,Z661,Z661⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5161,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2413,Z6086,Z2413,Z2413⟩,⟨Z3376,(R (R Z7342 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3726,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z914,(R Z4780 u78 78),Z914,Z914⟩,⟨Z1808,Z5406,Z1808,Z1808⟩,⟨(R u117 Z2737 117),(R Z6438 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z327,(R Z3986 u78 78),Z327,Z327⟩,⟨Z1125,(R Z4875 u78 78),Z1125,Z1125⟩,⟨(R u104 Z2059 104),(R Z5561 u109 109),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u104 Z2901 104),Z6774,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z545 u91 91),Z4246,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1302,Z5056,Z1302,Z1302⟩,⟨Z2239,Z5805,Z2239,Z2239⟩,⟨(R u124 Z3093 124),Z7077,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z709,Z4614,Z709,Z709⟩,⟨(R u32 Z1558 32),Z5194,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6162,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3443,(R Z7458 u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3778,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z969 u91 91),(R (R Z4801 u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1859 68),(R (R Z5465 u91 91) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4034 u78 78),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1158,Z4905,Z1158,Z1158⟩,⟨(R u121 Z2112 121),Z5661,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2932 121),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4298,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1352,(R Z5100 u91 91),Z1352,Z1352⟩,⟨(R u124 Z2276 124),Z5862,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z725,Z4702,Z725,Z725⟩,⟨Z1599,Z5231,Z1599,Z1599⟩,⟨Z2607,(R (R Z6232 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3500,(R Z7575 u111 111),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3619,(R (R Z7681 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z758,(R Z4746 u78 78),Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5323 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2672,Z6316,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z202 65),Z3830,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1016 68),(R Z4838 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,(R Z5508 u91 91),Z1949,Z1949⟩,⟨(R u53 Z2808 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z436,Z4120,Z436,Z436⟩,⟨(R u32 Z1197 32),(R Z4971 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2176,Z5724,Z2176,Z2176⟩,⟨(R u57 Z2956 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4400,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1497 u94 94),(R Z5140 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2358,(R (R Z6026 u64 64) u128 128),Z2358,Z2358⟩,⟨Z3331,(R Z7262 u111 111),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,(R Z7812 u111 111),(R u65 Z31 65)⟩,⟨Z864,(R Z4766 u78 78),Z864,Z864⟩,⟨Z1761,Z5372,Z1761,Z1761⟩,⟨(R u53 Z2721 53),(R Z6390 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3880,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1088,(R Z4859 u78 78),Z1088,Z1088⟩,⟨Z1992,Z5542,Z1992,Z1992⟩,⟨(R u117 Z2846 117),Z6716,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z512,Z4186,Z512,Z512⟩,⟨(R u57 Z1248 57),Z5027,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R Z5766 u109 109),Z2210,Z2210⟩,⟨(R u57 Z3014 57),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z665,Z4548,Z665,Z665⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5168 u109 109),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2417,(R (R Z6100 u64 64) u128 128),Z2417,Z2417⟩,⟨Z3386,(R Z7380 u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3735,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z926,(R Z4785 u78 78),Z926,Z926⟩,⟨Z1816,Z5417,Z1816,Z1816⟩,⟨(R u117 Z2741 117),Z6458,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z332,(R Z3996 u78 78),Z332,Z332⟩,⟨Z1129,(R (R Z4881 u78 78) u109 109),Z1129,Z1129⟩,⟨(R u112 (R u104 Z2067 104) 112),Z5572,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u57 Z2915 57),Z6781,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4254 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1328,(R Z5065 u109 109),Z1328,Z1328⟩,⟨(R (R Z2263 u48 48) u60 60),Z5813,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7084,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z713,(R Z4626 u109 109),Z713,Z713⟩,⟨(R u32 Z1562 32),(R Z5208 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6172,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3465,(R (R Z7482 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3786,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z978 4),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),(R Z5472 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),Z6586,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4046 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1164,Z4915,Z1164,Z1164⟩,⟨(R u121 Z2125 121),Z5671,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),Z6902,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4314 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1364,Z5106,Z1364,Z1364⟩,⟨(R u112 Z2281 112),Z5954,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7181,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z732,Z4714,Z732,Z732⟩,⟨(R Z1603 u96 96),Z5256,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2623,Z6242,Z2623,Z2623⟩,⟨Z3538,Z7601,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R (R Z7687 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u32 Z770 32),(R Z4751 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1729,Z5338,Z1729,Z1729⟩,⟨(R u124 Z2694 124),(R Z6338 u111 111),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3837,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1038 53),(R Z4843 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1959,(R Z5524 u109 109),Z1959,Z1959⟩,⟨(R u53 Z2818 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z464,(R Z4130 u91 91),Z464,Z464⟩,⟨Z1212,Z4978,Z1212,Z1212⟩,⟨Z2181,Z5738,Z2181,Z2181⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6978,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z653,Z4414,Z653,Z653⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5147,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2368,Z6042,Z2368,Z2368⟩,⟨Z3351,(R (R (R Z7291 u64 64) u111 111) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3707,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z888,(R Z4770 u78 78),Z888,Z888⟩,⟨Z1765,Z5381,Z1765,Z1765⟩,⟨(R u53 Z2726 53),Z6402,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3884,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1105,(R Z4864 u78 78),Z1105,Z1105⟩,⟨(R Z2002 u40 40),Z5550,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2880 u40 40) u64 64),Z6736,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z518,Z4198,Z518,Z518⟩,⟨(R u121 Z1271 121),(R Z5034 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,Z5782,Z2219,Z2219⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7046,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u30 Z669 30),Z4574,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u30 Z1519 30),Z5179,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2421,Z6114,Z2421,Z2421⟩,⟨Z3420,(R Z7420 u111 111),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3741,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z942,(R Z4790 u78 78),Z942,Z942⟩,⟨(R u4 Z1833 4),(R Z5427 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z6486,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4010 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1137,(R Z4893 u78 78),Z1137,Z1137⟩,⟨(R u104 Z2072 104),Z5579,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2920 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4270,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1336 u94 94),(R Z5073 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z5830 u109 109),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7117 u64 64) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z717,(R Z4644 u109 109),Z717,Z717⟩,⟨Z1566,(R Z5220 u91 91),Z1566,Z1566⟩,⟨Z2576,Z6198,Z2576,Z2576⟩,⟨Z3471,(R (R Z7500 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3792,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z986 4),(R (R Z4811 u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),(R Z5479 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),Z6594,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4058,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1176,(R Z4929 u109 109),Z1176,Z1176⟩,⟨Z2143,(R Z5685 u109 109),Z2143,Z2143⟩,⟨(R u121 Z2940 121),Z6913,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z602,(R (R Z4338 u91 91) u109 109),Z602,Z602⟩,⟨(R Z1418 u60 60),Z5111,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2299,Z5970,Z2299,Z2299⟩,⟨Z3211,Z7193,Z3211,Z3211⟩⟩,⟨⟨Z737,Z4732,Z737,Z737⟩,⟨(R u32 Z1612 32),Z5276,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2645,Z6266,Z2645,Z2645⟩,⟨Z3574,(R Z7627 u111 111),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R (R Z7729 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u112 Z793 112),(R Z4756 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1738,(R Z5355 u109 109),Z1738,Z1738⟩,⟨(R u124 Z2700 124),(R (R Z6346 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3866,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1059 117),(R Z4849 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 Z1964 104),Z5531,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u53 Z2822 53),Z6694,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4150,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1230 u96 96),Z5010,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2186,Z5748,Z2186,Z2186⟩,⟨(R u121 Z2980 121),Z7005,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z657,Z4478,Z657,Z657⟩,⟨(R u30 Z1507 30),Z5153,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u112 Z2388 112),Z6066,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3357,Z7303,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3719,(R (R Z7851 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z901,(R Z4775 u78 78),Z901,Z901⟩,⟨Z1789,Z5389,Z1789,Z1789⟩,⟨(R u53 Z2731 53),Z6418,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z303,(R Z3978 u78 78),Z303,Z303⟩,⟨Z1118,(R Z4870 u78 78),Z1118,Z1118⟩,⟨(R u104 Z2010 104),Z5555,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2885 u40 40) u64 64),(R (R Z6747 u64 64) u128 128),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),Z4220,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1288,Z5049,Z1288,Z1288⟩,⟨Z2235,(R Z5792 u109 109),Z2235,Z2235⟩,⟨(R u124 Z3086 124),Z7064,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z705,(R Z4590 u109 109),Z705,Z705⟩,⟨(R u32 Z1554 32),Z5186,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6140,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3427,(R (R Z7433 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3757,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z964 u91 91),(R Z4795 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5450 u91 91),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2750 117),Z6498,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4020 u78 78) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1153,(R Z4899 u78 78),Z1153,Z1153⟩,⟨Z2083,Z5586,Z2083,Z2083⟩,⟨(R u57 Z2928 57),Z6825,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4282 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1340 u94 94),Z5084,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u124 Z2271 124),(R Z5837 u109 109),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7148,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z721,Z4686,Z721,Z721⟩,⟨Z1573,Z5225,Z1573,Z1573⟩,⟨Z2598,Z6218,Z2598,Z2598⟩,⟨Z3493,(R (R Z7521 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3803,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1002 68),(R Z4816 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),(R (R Z5486 u91 91) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2783 117),Z6614,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4086,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1180,Z4950,Z1180,Z1180⟩,⟨Z2151,Z5707,Z2151,Z2151⟩,⟨(R u121 Z2944 121),Z6920,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z619,(R Z4356 u91 91),Z619,Z619⟩,⟨Z1447,Z5128,Z1447,Z1447⟩,⟨Z2320,Z5986,Z2320,Z2320⟩,⟨(R Z3235 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z745,(R (R Z4736 u78 78) u91 91),Z745,Z745⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5301,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2660,(R Z6282 u111 111),Z2660,Z2660⟩,⟨Z3589,(R (R Z7642 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R (R Z7666 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R Z755 u111 111),(R Z4742 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u65 Z1692 65),Z5309,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z6302,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z176 1),Z3827,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1012 68),(R Z4822 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1945 u40 40),(R Z5499 u91 91),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2788 117),(R Z6642 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4108,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1187 32),Z4967,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2166,(R Z5717 u109 109),Z2166,Z2166⟩,⟨(R u57 Z2953 57),Z6942,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z639,Z4382,Z639,Z639⟩,⟨Z1487,Z5137,Z1487,Z1487⟩,⟨Z2355,Z6014,Z2355,Z2355⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7245 u111 111),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R (R Z7793 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z4762 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,(R Z5365 u109 109),Z1750,Z1750⟩,⟨(R u124 Z2709 124),Z6372,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z254,Z3876,Z254,Z254⟩,⟨Z1076,(R Z4855 u78 78),Z1076,Z1076⟩,⟨Z1970,Z5538,Z1970,Z1970⟩,⟨(R u117 Z2843 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z493,Z4174,Z493,Z493⟩,⟨Z1235,(R Z5021 u109 109),Z1235,Z1235⟩,⟨Z2196,(R Z5762 u109 109),Z2196,Z2196⟩,⟨(R u57 Z3011 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u30 Z662 30),Z4510,(R u30 Z662 30),(R u30 Z662 30)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5163,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2414,(R Z6090 u111 111),Z2414,Z2414⟩,⟨Z3382,Z7366,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z915,(R Z4782 u78 78),Z915,Z915⟩,⟨Z1813,Z5407,Z1813,Z1813⟩,⟨(R u117 Z2738 117),Z6442,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z328,(R Z3988 u78 78),Z328,Z328⟩,⟨(R Z1126 u94 94),(R (R Z4877 u78 78) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z5562 u109 109),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u104 Z2904 104),Z6775,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z546,Z4248,Z546,Z546⟩,⟨(R u30 Z1305 30),Z5059,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2240 u111 111),Z5809,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3094 124),Z7078,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z710,Z4616,Z710,Z710⟩,⟨(R u32 Z1559 32),Z5199,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6166 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3445,(R (R Z7460 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3780,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z970,(R (R Z4802 u78 78) u91 91),Z970,Z970⟩,⟨(R u68 Z1860 68),(R Z5467 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4036 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1160,Z4911,Z1160,Z1160⟩,⟨(R u121 Z2117 121),Z5663,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2933 121),Z6886,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4306,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1355,(R Z5101 u91 91),Z1355,Z1355⟩,⟨(R u124 Z2278 124),Z5864,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3158,Z7173,Z3158,Z3158⟩⟩,⟨⟨Z728,Z4704,Z728,Z728⟩,⟨(R (R Z1600 u91 91) u96 96),Z5233,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2608,Z6234,Z2608,Z2608⟩,⟨Z3503,Z7576,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R Z7682 u111 111),(R u1 Z14 1)⟩,⟨(R u32 Z761 32),(R Z4747 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u65 Z1703 65),(R Z5325 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2678,Z6322,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z206 65),Z3831,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1023,(R Z4839 u78 78),Z1023,Z1023⟩,⟨(R Z1950 u40 40),Z5521,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u53 Z2809 53),Z6674,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z459,Z4122,Z459,Z459⟩,⟨(R u32 Z1202 32),Z4974,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2177,(R Z5728 u109 109),Z2177,Z2177⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6967,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4402,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1498 u94 94),Z5142,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2365,Z6034,Z2365,Z2365⟩,⟨Z3337,(R (R Z7264 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R (R Z7814 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z882,(R Z4767 u78 78),Z882,Z882⟩,⟨Z1762,(R Z5374 u109 109),Z1762,Z1762⟩,⟨(R u53 Z2722 53),Z6394,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3881,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u30 Z1090 30),(R (R Z4860 u78 78) u109 109),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1995,(R Z5543 u109 109),Z1995,Z1995⟩,⟨(R u117 Z2847 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z514,Z4190,Z514,Z514⟩,⟨(R u57 Z1250 57),Z5028,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2212,(R Z5767 u109 109),Z2212,Z2212⟩,⟨(R u57 Z3015 57),(R (R Z7036 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u30 Z666 30),Z4556,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5170 u109 109),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2418,Z6102,Z2418,Z2418⟩,⟨Z3412,(R Z7392 u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3737,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z935,(R Z4787 u78 78),Z935,Z935⟩,⟨(R u4 Z1822 4),(R Z5420 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),Z6466,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z333,(R Z4002 u78 78),Z333,Z333⟩,⟨Z1132,(R (R Z4882 u78 78) u109 109),Z1132,Z1132⟩,⟨(R u104 Z2068 104),Z5575,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z2916 57),Z6788,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4258,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1329,Z5067,Z1329,Z1329⟩,⟨(R Z2264 u48 48),Z5816,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7094 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z714,(R Z4634 u109 109),Z714,Z714⟩,⟨(R u32 Z1563 32),(R (R Z5214 u91 91) u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6174,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3467,(R Z7483 u111 111),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3787,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z980 4),(R (R Z4807 u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,(R Z5475 u91 91),Z1871,Z1871⟩,⟨(R u53 Z2759 53),Z6588,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4048 u78 78),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1169,Z4919,Z1169,Z1169⟩,⟨(R Z2131 u109 109),Z5675,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2937 121),Z6905,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4322 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1366,(R Z5107 u109 109),Z1366,Z1366⟩,⟨(R u124 Z2282 124),Z5958,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7185 u111 111),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z733,Z4716,Z733,Z733⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5260 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2634,Z6246,Z2634,Z2634⟩,⟨Z3539,(R (R Z7604 u64 64) u128 128),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R (R Z7704 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u32 Z772 32),(R Z4752 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1734,Z5339,Z1734,Z1734⟩,⟨Z2696,(R Z6340 u111 111),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z213 65),Z3840,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1053 117),(R Z4845 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 Z1961 104),Z5527,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2819 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z466,Z4134,Z466,Z466⟩,⟨Z1221,Z5000,Z1221,Z1221⟩,⟨Z2183,Z5741,Z2183,Z2183⟩,⟨(R u121 Z2977 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z654,Z4416,Z654,Z654⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5148,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R Z2370 u48 48),Z6046,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3352,Z7295,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3710,(R (R Z7845 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z895,(R Z4772 u78 78),Z895,Z895⟩,⟨Z1782,(R Z5382 u109 109),Z1782,Z1782⟩,⟨(R u53 Z2727 53),Z6406,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z281,Z3885,Z281,Z281⟩,⟨Z1108,(R Z4866 u78 78),Z1108,Z1108⟩,⟨Z2003,(R Z5551 u109 109),Z2003,Z2003⟩,⟨(R Z2881 u64 64),Z6743,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z523,Z4206,Z523,Z523⟩,⟨(R u121 Z1279 121),(R Z5035 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z5784,Z2224,Z2224⟩,⟨(R u121 Z3036 121),(R Z7050 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z670,Z4582,Z670,Z670⟩,⟨(R u30 Z1520 30),Z5181,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2423 u48 48),Z6118,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3422,Z7425,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3749,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z947,(R (R Z4791 u78 78) u109 109),Z947,Z947⟩,⟨(R u4 Z1834 4),(R Z5429 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4012 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1146,(R Z4894 u78 78),Z1146,Z1146⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5580,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u57 Z2921 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4274,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1337 u94 94),Z5079,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z5831 u109 109),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3105,Z7120,Z3105,Z3105⟩⟩,⟨⟨Z718,Z4674,Z718,Z718⟩,⟨Z1568,(R Z5221 u91 91),Z1568,Z1568⟩,⟨Z2581,Z6200,Z2581,Z2581⟩,⟨Z3472,Z7503,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3794,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z987 4),(R (R Z4812 u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),(R (R Z5482 u91 91) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2780 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4064 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1177,Z4935,Z1177,Z1177⟩,⟨Z2145,(R Z5686 u109 109),Z2145,Z2145⟩,⟨(R u121 Z2941 121),(R Z6914 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z603,(R Z4346 u91 91),Z603,Z603⟩,⟨(R u124 Z1435 124),Z5113,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2316,Z5974,Z2316,Z2316⟩,⟨(R Z3232 u64 64),Z7195,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z739,(R Z4733 u78 78),Z739,Z739⟩,⟨(R u32 Z1614 32),Z5283,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2649,Z6274,Z2649,Z2649⟩,⟨Z3575,(R (R Z7629 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u65 Z24 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4757 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1743,Z5359,Z1743,Z1743⟩,⟨(R u124 Z2701 124),(R (R Z6348 u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z228,Z3868,Z228,Z228⟩,⟨(R u117 Z1064 117),(R Z4850 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z1965 104),Z5532,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2833 117),(R (R Z6698 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z488 u78 78),Z4154,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1231,Z5011,Z1231,Z1231⟩,⟨Z2187,Z5752,Z2187,Z2187⟩,⟨(R u121 Z2981 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u30 Z658 30),Z4480,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u30 Z1508 30),Z5156,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2391,Z6068,Z2391,Z2391⟩,⟨Z3359,(R Z7304 u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3721,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z908,(R (R Z4776 u78 78) u109 109),Z908,Z908⟩,⟨Z1797,(R Z5393 u109 109),Z1797,Z1797⟩,⟨(R u53 Z2732 53),Z6422,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z317,(R Z3980 u78 78),Z317,Z317⟩,⟨Z1121,(R Z4871 u78 78),Z1121,Z1121⟩,⟨(R u104 Z2013 104),Z5557,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2891 104),Z6749,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z541,(R Z4222 u109 109),Z541,Z541⟩,⟨(R u30 Z1293 30),Z5050,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2236 u111 111),(R Z5794 u109 109),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3087 124),(R Z7065 u111 111),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z706,(R Z4592 u109 109),Z706,Z706⟩,⟨(R u32 Z1555 32),Z5188,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2493 112),Z6142,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3428,Z7440,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3763,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z966,(R Z4797 u78 78),Z966,Z966⟩,⟨(R u68 Z1853 68),(R Z5452 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),Z6506,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4025 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1154,(R Z4900 u78 78),Z1154,Z1154⟩,⟨(R u57 Z2086 57),Z5653,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2929 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4290,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1346,Z5086,Z1346,Z1346⟩,⟨(R u112 Z2273 112),Z5856,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7151 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z722,Z4688,Z722,Z722⟩,⟨Z1593,Z5226,Z1593,Z1593⟩,⟨Z2601,(R Z6222 u111 111),Z2601,Z2601⟩,⟨Z3495,(R (R Z7538 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3806,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1004 68),(R Z4817 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1913 117),(R Z5494 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2784 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4088,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1181,Z4951,Z1181,Z1181⟩,⟨Z2154,Z5708,Z2154,Z2154⟩,⟨(R u121 Z2945 121),Z6923,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z621,(R Z4362 u91 91),Z621,Z621⟩,⟨(R u30 Z1450 30),Z5129,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2321,Z5994,Z2321,Z2321⟩,⟨Z3237,(R (R Z7226 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z748,(R Z4737 u78 78),Z748,Z748⟩,⟨(R u32 Z1623 32),Z5302,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2661,(R Z6284 u111 111),Z2661,Z2661⟩,⟨Z3591,Z7652,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3601,(R Z7670 u111 111),(R u1 Z11 1)⟩,⟨(R Z756 u111 111),(R (R Z4743 u78 78) u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1694 65),Z5312,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,Z6306,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z180 1),Z3828,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1013 68),(R Z4824 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1946 u40 40),(R Z5504 u91 91),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u117 Z2789 117),Z6646,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4116,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1190 32),Z4969,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2169,Z5719,Z2169,Z2169⟩,⟨(R u57 Z2954 57),(R Z6943 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4386,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1495 u94 94),Z5138,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2356,(R Z6018 u111 111),Z2356,Z2356⟩,⟨(R Z3263 u111 111),(R (R Z7247 u64 64) u128 128),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R Z4763 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,Z5369,Z1755,Z1755⟩,⟨(R u124 Z2710 124),Z6374,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z264,Z3877,Z264,Z264⟩,⟨Z1079,(R Z4857 u78 78),Z1079,Z1079⟩,⟨Z1975,Z5540,Z1975,Z1975⟩,⟨(R u117 Z2844 117),(R (R Z6712 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z500,Z4182,Z500,Z500⟩,⟨(R u57 Z1239 57),Z5023,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R Z5763 u109 109),Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R Z7031 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z663,Z4520,Z663,Z663⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5164,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2415,Z6094,Z2415,Z2415⟩,⟨Z3384,(R Z7367 u111 111),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3732,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z916,(R Z4783 u78 78),Z916,Z916⟩,⟨Z1814,Z5410,Z1814,Z1814⟩,⟨(R u117 Z2739 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z329,(R (R Z3990 u78 78) u91 91),Z329,Z329⟩,⟨(R Z1127 u94 94),(R (R Z4878 u78 78) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z5564 u109 109),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R Z2907 u128 128),(R Z6776 u111 111),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4250,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1316,Z5063,Z1316,Z1316⟩,⟨(R Z2241 u111 111),Z5810,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3098 124),(R Z7079 u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z711,Z4618,Z711,Z711⟩,⟨(R u32 Z1560 32),(R Z5200 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6168 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3446,(R (R Z7467 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3782,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z973 4),(R (R Z4803 u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5469 u91 91),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2756 53),Z6574,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4041 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1161,Z4912,Z1161,Z1161⟩,⟨(R u121 Z2119 121),(R Z5664 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2934 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4308,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1358,Z5103,Z1358,Z1358⟩,⟨(R u112 Z2279 112),Z5868,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3179 u64 64),Z7176,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z729,Z4706,Z729,Z729⟩,⟨(R (R Z1601 u91 91) u96 96),Z5234,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2610,Z6236,Z2610,Z2610⟩,⟨Z3505,(R (R Z7577 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R (R Z7684 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u32 Z764 32),(R Z4749 u78 78),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1706,Z5334,Z1706,Z1706⟩,⟨(R Z2690 u60 60),Z6330,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z207 65),Z3833,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1027 53),(R Z4840 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 Z1954 104),Z5522,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2810 53),(R Z6678 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z461,Z4124,Z461,Z461⟩,⟨Z1209,Z4975,Z1209,Z1209⟩,⟨Z2178,(R Z5730 u109 109),Z2178,Z2178⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z6970 u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4404,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1499,Z5144,Z1499,Z1499⟩,⟨Z2366,Z6038,Z2366,Z2366⟩,⟨Z3339,(R Z7275 u111 111),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3684,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u65 Z33 65)⟩,⟨Z885,(R Z4768 u78 78),Z885,Z885⟩,⟨Z1763,Z5376,Z1763,Z1763⟩,⟨(R u53 Z2724 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨(R u30 Z1093 30),(R Z4862 u78 78),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z1998 u40 40),Z5546,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2848 117),Z6732,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z515,(R Z4194 u91 91),Z515,Z515⟩,⟨(R u121 Z1268 121),(R Z5030 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,Z5777,Z2213,Z2213⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7038,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z667,Z4566,Z667,Z667⟩,⟨(R u30 Z1517 30),(R Z5171 u109 109),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2419,Z6106,Z2419,Z2419⟩,⟨Z3413,(R (R Z7394 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z938,(R Z4788 u78 78),Z938,Z938⟩,⟨(R u4 Z1827 4),(R Z5422 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),Z6474,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z334,(R Z4004 u78 78),Z334,Z334⟩,⟨Z1134,(R Z4890 u78 78),Z1134,Z1134⟩,⟨(R u112 (R u104 Z2070 104) 112),Z5576,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u57 Z2917 57),Z6789,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4260,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1330,Z5071,Z1330,Z1330⟩,⟨(R (R Z2265 u48 48) u60 60),(R Z5823 u109 109),(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨(R u124 Z3102 124),Z7109,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z715,(R Z4636 u109 109),Z715,Z715⟩,⟨Z1564,(R Z5217 u91 91),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6178,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3469,(R (R Z7485 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3789,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z982 4),(R (R Z4808 u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),(R Z5476 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),(R Z6590 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4052,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1172,Z4920,Z1172,Z1172⟩,⟨Z2136,Z5678,Z2136,Z2136⟩,⟨(R u121 Z2938 121),Z6906,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z595,(R Z4330 u91 91),Z595,Z595⟩,⟨Z1394,Z5109,Z1394,Z1394⟩,⟨(R u124 (R u112 Z2285 112) 124),Z5962,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7187 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z734,Z4718,Z734,Z734⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5266,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2635,Z6258,Z2635,Z2635⟩,⟨Z3540,(R (R Z7611 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7708,(R u65 Z21 65)⟩,⟨(R Z780 u48 48),(R (R Z4753 u78 78) u91 91),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1735,Z5352,Z1735,Z1735⟩,⟨(R u124 Z2697 124),Z6342,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3854,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1056 117),(R Z4847 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z1962 104),Z5528,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2820 53),(R Z6689 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z476,Z4136,Z476,Z476⟩,⟨Z1224,Z5003,Z1224,Z1224⟩,⟨Z2184,Z5745,Z2184,Z2184⟩,⟨(R u121 Z2978 121),(R Z6989 u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u30 Z655 30),Z4418,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5149 u109 109),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u112 Z2385 112),Z6050,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3353,Z7298,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3712,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z897,(R Z4773 u78 78),Z897,Z897⟩,⟨Z1787,Z5386,Z1787,Z1787⟩,⟨(R u53 Z2728 53),Z6414,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z301,Z3886,Z301,Z301⟩,⟨Z1114,(R Z4867 u78 78),Z1114,Z1114⟩,⟨(R u104 Z2007 104),Z5553,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2883 u40 40) u64 64),Z6744,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z526,Z4214,Z526,Z526⟩,⟨(R u121 Z1280 121),Z5042,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z5785,Z2225,Z2225⟩,⟨(R u121 Z3037 121),(R (R Z7052 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u30 Z671 30),Z4584,(R u30 Z671 30),(R u30 Z671 30)⟩,⟨(R u30 Z1525 30),Z5182,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R Z2424 u48 48),Z6126,(R Z2424 u48 48),(R Z2424 u48 48)⟩,⟨Z3424,Z7430,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3750,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z950,(R Z4793 u78 78),Z950,Z950⟩,⟨(R u4 Z1838 4),(R Z5430 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4016 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1150,(R Z4896 u78 78),Z1150,Z1150⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5582,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u57 Z2922 57),Z6820,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4275,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1338,(R Z5080 u109 109),Z1338,Z1338⟩,⟨(R u112 Z2269 112),(R Z5833 u109 109),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7127 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z719,Z4676,Z719,Z719⟩,⟨Z1571,Z5223,Z1571,Z1571⟩,⟨Z2582,Z6206,Z2582,Z2582⟩,⟨Z3488,(R (R Z7511 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3799,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z989 4),(R Z4814 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),(R (R Z5483 u91 91) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2781 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4076,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1178,Z4943,Z1178,Z1178⟩,⟨Z2147,Z5696,Z2147,Z2147⟩,⟨(R u121 Z2942 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z609,(R Z4350 u91 91),Z609,Z609⟩,⟨(R u124 Z1436 124),Z5114,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2318,Z5978,Z2318,Z2318⟩,⟨(R Z3233 u64 64),Z7198,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z742,(R Z4734 u78 78),Z742,Z742⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5287 u109 109),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2658,Z6278,Z2658,Z2658⟩,⟨Z3579,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R (R Z7732 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z4758 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z5361,Z1744,Z1744⟩,⟨(R u124 Z2703 124),Z6350,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z248,Z3873,Z248,Z248⟩,⟨(R u117 Z1065 117),(R (R Z4851 u78 78) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u104 Z1966 104),Z5533,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2834 117),(R (R Z6700 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z490,(R Z4158 u109 109),Z490,Z490⟩,⟨(R Z1232 u96 96),Z5012,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2188,(R Z5753 u109 109),Z2188,Z2188⟩,⟨(R u121 Z2982 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z659,(R Z4482 u109 109),Z659,Z659⟩,⟨(R u30 Z1509 30),(R Z5157 u109 109),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2399 u78 78) u109 109),Z6074,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3373,(R (R Z7306 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3722,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z911,(R Z4778 u78 78),Z911,Z911⟩,⟨Z1802,(R Z5395 u109 109),Z1802,Z1802⟩,⟨(R u53 Z2735 53),Z6430,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z321,(R Z3982 u78 78),Z321,Z321⟩,⟨(R Z1123 u94 94),(R Z4872 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2029 u111 111),Z5558,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u104 Z2895 104),(R (R Z6763 u64 64) u128 128),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z543 u91 91),Z4230,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u30 Z1299 30),Z5052,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2237 u111 111),(R Z5795 u109 109),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3088 124),(R (R Z7067 u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z707,Z4606,Z707,Z707⟩,⟨(R u32 Z1556 32),Z5189,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6154,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3430,(R (R Z7443 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3775,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z967 u91 91),(R Z4798 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1854 68),(R Z5460 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),Z6518,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4028 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1156,(R Z4903 u78 78),Z1156,Z1156⟩,⟨(R u57 Z2089 57),(R Z5655 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2930 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4291,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1347,Z5087,Z1347,Z1347⟩,⟨(R u124 (R u112 Z2274 112) 124),Z5858,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7167 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z723,Z4690,Z723,Z723⟩,⟨Z1594,(R Z5227 u109 109),Z1594,Z1594⟩,⟨Z2602,Z6226,Z2602,Z2602⟩,⟨Z3496,(R (R (R Z7565 u64 64) u111 111) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3808,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1006 68),(R (R Z4818 u78 78) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1919 u109 109),(R Z5495 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2785 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4090 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,(R Z4960 u91 91),Z1182,Z1182⟩,⟨Z2157,(R Z5709 u109 109),Z2157,Z2157⟩,⟨Z2946,(R (R Z6931 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z622,(R Z4364 u91 91),Z622,Z622⟩,⟨(R u30 Z1453 30),(R Z5130 u109 109),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2348,Z6000,Z2348,Z2348⟩,⟨(R (R Z3258 u111 111) u128 128),Z7229,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z752,(R Z4739 u78 78),Z752,Z752⟩,⟨(R (R u32 Z1631 32) u64 64),Z5303,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2662,Z6286,Z2662,Z2662⟩,⟨Z3593,Z7656,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R (R Z7672 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z757 u111 111),(R Z4745 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1698 65),(R (R Z5319 u91 91) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,Z6314,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z186 1),Z3829,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1015 68),(R Z4825 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1948 u40 40),(R Z5505 u91 91),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2807 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4118,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1191 32),Z4970,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2175,Z5723,Z2175,Z2175⟩,⟨(R u57 Z2955 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4398,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1496 u94 94),Z5139,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2357,Z6022,Z2357,Z2357⟩,⟨Z3319,Z7261,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R (R Z7802 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z859,(R Z4764 u78 78),Z859,Z859⟩,⟨Z1760,Z5371,Z1760,Z1760⟩,⟨Z2715,Z6386,Z2715,Z2715⟩⟩,⟨⟨Z270,Z3878,Z270,Z270⟩,⟨(R u30 Z1087 30),(R Z4858 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1977,Z5541,Z1977,Z1977⟩,⟨(R u117 Z2845 117),Z6713,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z503,Z4184,Z503,Z503⟩,⟨(R u57 Z1242 57),Z5025,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z5764 u109 109),Z2207,Z2207⟩,⟨(R u57 Z3013 57),(R (R Z7033 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u30 Z664 30),Z4546,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5166 u109 109),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2416,(R (R Z6098 u64 64) u128 128),Z2416,Z2416⟩,⟨Z3385,(R (R Z7369 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3733,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z917,(R (R Z4784 u78 78) u91 91),Z917,Z917⟩,⟨Z1815,Z5413,Z1815,Z1815⟩,⟨(R u117 Z2740 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z330,(R Z3994 u78 78),Z330,Z330⟩,⟨(R Z1128 u94 94),(R (R Z4879 u78 78) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z5565 u109 109),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u57 Z2914 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4252,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1317,Z5064,Z1317,Z1317⟩,⟨Z2242,Z5812,Z2242,Z2242⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7081 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z712,Z4620,Z712,Z712⟩,⟨(R u32 Z1561 32),Z5206,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6170,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3462,(R Z7471 u111 111),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z976 4),(R (R Z4804 u78 78) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z5471 u91 91),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2757 53),Z6582,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z4044 u78 78),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1163,(R Z4913 u109 109),Z1163,Z1163⟩,⟨(R u121 Z2123 121),Z5670,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),Z6901,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4310,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1363,Z5105,Z1363,Z1363⟩,⟨(R u124 (R u112 Z2280 112) 124),Z5871,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R Z3205 u128 128),Z7179,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z731,Z4708,Z731,Z731⟩,⟨(R (R Z1602 u91 91) u96 96),Z5254,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2611,Z6238,Z2611,Z2611⟩,⟨Z3536,(R (R Z7587 u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,(R (R (R Z7686 u64 64) u111 111) u128 128),(R u1 Z17 1)⟩,⟨(R u32 Z766 32),(R Z4750 u78 78),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1712,Z5335,Z1712,Z1712⟩,⟨Z2693,Z6334,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z208 65),Z3835,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1032 53),(R (R Z4841 u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1957,Z5523,Z1957,Z1957⟩,⟨(R u53 Z2817 53),Z6682,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z462,Z4126,Z462,Z462⟩,⟨Z1211,Z4977,Z1211,Z1211⟩,⟨Z2180,(R Z5731 u109 109),Z2180,Z2180⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6973,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R Z651 u109 109),Z4406,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5146,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2367,Z6040,Z2367,Z2367⟩,⟨Z3341,(R (R Z7289 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R (R Z7829 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z887,(R (R Z4769 u78 78) u91 91),Z887,Z887⟩,⟨Z1764,Z5378,Z1764,Z1764⟩,⟨(R u53 Z2725 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3883,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1103,(R Z4863 u78 78),Z1103,Z1103⟩,⟨(R Z2001 u40 40),Z5547,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,Z6733,Z2859,Z2859⟩⟩,⟨⟨Z517,(R Z4196 u91 91),Z517,Z517⟩,⟨(R u121 Z1270 121),(R Z5032 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2215,Z5778,Z2215,Z2215⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7042,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u30 Z668 30),Z4567,(R u30 Z668 30),(R u30 Z668 30)⟩,⟨(R u30 Z1518 30),Z5178,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2420,Z6110,Z2420,Z2420⟩,⟨Z3417,(R (R (R Z7396 u64 64) u111 111) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z940,(R Z4789 u78 78),Z940,Z940⟩,⟨(R u4 Z1828 4),(R Z5425 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),Z6478,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4008 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1135,(R Z4892 u78 78),Z1135,Z1135⟩,⟨(R u112 (R u104 Z2071 104) 112),Z5577,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u57 Z2918 57),(R Z6790 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4266,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1335 u94 94),Z5072,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2266 u60 60),(R Z5826 u109 109),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7114,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z716,(R Z4642 u109 109),Z716,Z716⟩,⟨Z1565,(R Z5218 u91 91),Z1565,Z1565⟩,⟨Z2560,Z6182,Z2560,Z2560⟩,⟨Z3470,(R (R (R Z7487 u64 64) u111 111) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3791,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z984 4),(R (R Z4809 u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),(R Z5477 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),(R Z6592 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,Z4056,Z387,Z387⟩,⟨Z1175,Z4923,Z1175,Z1175⟩,⟨Z2141,(R Z5681 u109 109),Z2141,Z2141⟩,⟨(R u121 Z2939 121),Z6908,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z599,(R Z4334 u91 91),Z599,Z599⟩,⟨(R u32 Z1395 32),Z5110,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 (R u112 Z2287 112) 124),Z5966,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R Z3209 u94 94),Z7190,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z736,Z4730,Z736,Z736⟩,⟨(R u32 Z1611 32),(R Z5269 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2639,Z6260,Z2639,Z2639⟩,⟨Z3543,(R (R Z7617 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R (R Z7711 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u112 Z791 112),(R Z4754 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1736,Z5354,Z1736,Z1736⟩,⟨Z2699,(R (R Z6345 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z218 65),Z3861,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1058 117),(R Z4848 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z1963 104),Z5530,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2821 53),(R Z6690 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z482,Z4142,Z482,Z482⟩,⟨(R Z1229 u96 96),(R Z5004 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2185,Z5746,Z2185,Z2185⟩,⟨(R u121 Z2979 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z656,Z4474,Z656,Z656⟩,⟨(R u30 Z1506 30),Z5151,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u112 Z2386 112),Z6058,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3355,Z7302,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3713,(R (R (R Z7850 u64 64) u111 111) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z899,(R Z4774 u78 78),Z899,Z899⟩,⟨Z1788,Z5388,Z1788,Z1788⟩,⟨(R u53 Z2729 53),Z6416,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z302,(R Z3976 u78 78),Z302,Z302⟩,⟨Z1115,(R (R Z4868 u78 78) u109 109),Z1115,Z1115⟩,⟨(R u104 Z2009 104),Z5554,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z6745 u111 111),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z532,Z4218,Z532,Z532⟩,⟨(R Z1282 u91 91),Z5045,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2230,Z5788,Z2230,Z2230⟩,⟨(R u121 Z3039 121),Z7063,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u30 Z672 30),Z4586,(R u30 Z672 30),(R u30 Z672 30)⟩,⟨Z1553,Z5185,Z1553,Z1553⟩,⟨(R Z2425 u48 48),Z6138,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3425,(R Z7431 u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3756,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z956,(R Z4794 u78 78),Z956,Z956⟩,⟨(R u68 Z1848 68),(R Z5448 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4018 u78 78) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1151,(R Z4897 u78 78),Z1151,Z1151⟩,⟨(R u104 Z2079 104),Z5583,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z2926 57),Z6821,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4278,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1339 u94 94),Z5082,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2270,(R Z5834 u109 109),Z2270,Z2270⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7144 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z720,Z4678,Z720,Z720⟩,⟨Z1572,Z5224,Z1572,Z1572⟩,⟨Z2585,Z6214,Z2585,Z2585⟩,⟨Z3489,Z7514,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3801,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z999 68),(R Z4815 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),(R (R Z5484 u91 91) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2782 117),Z6602,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4080,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1179,(R Z4944 u109 109),Z1179,Z1179⟩,⟨Z2149,Z5703,Z2149,Z2149⟩,⟨(R u121 Z2943 121),Z6917,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z615,(R Z4354 u91 91),Z615,Z615⟩,⟨(R (R Z1441 u91 91) u96 96),Z5127,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2319,Z5982,Z2319,Z2319⟩,⟨(R Z3234 u64 64),(R Z7199 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z743,(R Z4735 u78 78),Z743,Z743⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5290 u109 109),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2659,Z6280,Z2659,Z2659⟩,⟨Z3586,Z7639,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R (R Z7775 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R Z4759 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5362,Z1746,Z1746⟩,⟨(R u124 Z2706 124),Z6358,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z249,Z3874,Z249,Z249⟩,⟨(R u117 Z1067 117),(R Z4853 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,(R Z5534 u109 109),Z1968,Z1968⟩,⟨(R u117 Z2835 117),(R Z6702 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z491 u78 78),Z4166,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1233 u96 96),(R Z5013 u109 109),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2189,Z5759,Z2189,Z2189⟩,⟨Z2999,(R Z7019 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u30 Z660 30),Z4506,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u30 Z1510 30),Z5159,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2412,Z6082,Z2412,Z2412⟩,⟨Z3375,Z7339,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z913,(R Z4779 u78 78),Z913,Z913⟩,⟨Z1803,(R Z5396 u109 109),Z1803,Z1803⟩,⟨(R u53 Z2736 53),Z6434,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z322,(R Z3984 u78 78),Z322,Z322⟩,⟨(R Z1124 u94 94),(R Z4874 u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z5560 u109 109),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u104 Z2897 104),Z6767,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z544 u91 91),Z4238,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u30 Z1300 30),Z5053,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2238 u111 111),Z5802,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3092 124),Z7070,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z708,Z4608,Z708,Z708⟩,⟨(R u32 Z1557 32),Z5192,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6158 u111 111),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3441,Z7457,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3776,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z968 u91 91),(R (R Z4799 u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5462 u91 91),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2753,(R Z6522 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z366 68),(R Z4032 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1157,Z4904,Z1157,Z1157⟩,⟨(R u57 Z2095 57),Z5657,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),(R (R Z6880 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4294,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1349,(R Z5096 u91 91),Z1349,Z1349⟩,⟨(R u112 Z2275 112),Z5859,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7169 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨Z1595,Z5230,Z1595,Z1595⟩,⟨Z2605,(R (R Z6230 u64 64) u128 128),Z2605,Z2605⟩,⟨Z3498,Z7574,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3823,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1008 68),(R Z4820 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,(R Z5497 u91 91),Z1924,Z1924⟩,⟨(R u117 Z2786 117),Z6634,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4092 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1184 32),(R Z4962 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2161,Z5715,Z2161,Z2161⟩,⟨(R u57 Z2951 57),Z6934,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z623,(R Z4368 u91 91),Z623,Z623⟩,⟨Z1473,Z5132,Z1473,Z1473⟩,⟨Z2353,Z6002,Z2353,Z2353⟩,⟨(R Z3259 u128 128),Z7234,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4740 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u1 Z1663 1),Z5305,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R (R Z6292 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3594,(R Z7657 u111 111),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28453 ok28453)
