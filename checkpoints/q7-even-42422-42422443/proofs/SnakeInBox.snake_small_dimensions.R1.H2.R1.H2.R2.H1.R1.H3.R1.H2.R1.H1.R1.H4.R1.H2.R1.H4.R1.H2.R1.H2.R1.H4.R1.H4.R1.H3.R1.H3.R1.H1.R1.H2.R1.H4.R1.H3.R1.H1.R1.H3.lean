import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s19537 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15301640276) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 124807321796646) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 129756332376260) (lf 9224480056518695862450)) (node (node (lf 11476885643) (lf 94566322274348) (lf 11476885643) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 5903624714399380570126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 135804250415255) (lf 3293461)) (node (node (lf 83572884127876) (lf 8456503380) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002839869819446395028) (lf 999903580813770772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510338129) (lf 3318163)) (node (node (lf 52228882882575) (lf 1022418280415428628) (lf 52228882882575) (lf 52228882882575)) (node (lf 4765294659) (lf 8560289137286418513952) (lf 4765294659) (lf 4765294659)) (lf 109412288176133264657432618) (lf 98966650126366))) (node (node (node (lf 1597603) (lf 15301640288) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 1022424879901212728) (lf 3825606697) (lf 3825606697)) (lf 131406606508239) (lf 7986667575)) (node (node (lf 96217938927759) (lf 981883683269722164) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105872015) (lf 8191029986742780477454) (lf 105015105872015) (lf 105015105872015)) (lf 14564384921) (lf 3227941)) (node (node (lf 963857191877664902) (lf 125352647884896) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1515689) (lf 7969786155846221561878) (lf 1515689) (lf 1515689)) (lf 1876069) (lf 3285391)) (node (node (lf 122608365592731) (lf 1130504671606538262) (lf 122608365592731) (lf 122608365592731)) (node (lf 98530627489893313900199942) (lf 7969930279830390702118) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584194661) (lf 11543642156))) (node (node (node (lf 1368199) (lf 8412490003615593103390) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 124809469476958) (lf 3959791659) (lf 3959791659)) (lf 14027448465) (lf 1040507)) (node (node (lf 3288604689) (lf 126452293746742) (lf 3288604689) (lf 3288604689)) (node (lf 11879702673) (lf 8191147080333092323342) (lf 11879702673) (lf 11879702673)) (lf 8389402715) (lf 3309873)) (node (node (lf 10805780629) (lf 1022408384273760268) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150619963546) (lf 999903581216423962) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 108203214782563847118798918) (lf 3416479)) (node (node (lf 1297089471455625232) (lf 1130504671874973722) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047028807) (lf 972881985733853244) (lf 7047028807) (lf 7047028807)) (lf 7449927727) (lf 12080611380))) (node (node (node (lf 1384593) (lf 8412697169198452523038) (lf 1384593) (lf 1384593)) (node (lf 26941055082509) (lf 5903597691702104670220) (lf 26941055082509) (lf 26941055082509)) (lf 48933972254741) (lf 3383707)) (node (node (lf 1812127763) (lf 113256140800078) (lf 1812127763) (lf 1812127763)) (node (lf 31339638579221) (lf 6789122476433113088020) (lf 31339638579221) (lf 31339638579221)) (lf 69825364451407) (lf 3260741)) (node (node (lf 120409073868947) (lf 1022413881966198798) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911243935) (lf 855787294031314976) (lf 105015911243935) (lf 105015911243935)) (lf 62129454227529) (lf 1106016)) (node (node (lf 99517413499043) (lf 1022431475360464928) (lf 99517413499043) (lf 99517413499043)) (lf 1663051) (lf 811091) (lf 125356808634426)))) (node (node (node (node (lf 286731) (lf 1032276) (lf 286731) (lf 286731)) (node (lf 8486285992611741450374) (lf 1022435873809694758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 129755929673868) (lf 7852564565)) (node (node (lf 9887652990688889487364) (lf 837765196658720814) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 7674512145478718750734) (lf 1433647) (lf 1433647)) (lf 9076798002144061571270) (lf 3277079)) (node (node (lf 1237015) (lf 8456732756) (lf 1237015) (lf 1237015)) (node (lf 11437512781245968695334) (lf 5903651740395191353366) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 53332689952801) (lf 3514795)) (node (node (lf 10551960965571011592206) (lf 1022425976996937748) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14161600707) (lf 8191147092427720228900) (lf 14161600707) (lf 14161600707)) (lf 1941707) (lf 10604118046))) (node (node (node (lf 303109) (lf 1032288) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 1022439173552586808) (lf 11879653543) (lf 11879653543)) (lf 8191291231262545068174) (lf 2023657)) (node (node (lf 7600770206283894702214) (lf 98964503232564) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781442908838841073806) (lf 6493974567954688507918) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 6107586587) (lf 3211559)) (node (node (lf 2214797335) (lf 8456732768) (lf 2214797335) (lf 2214797335)) (node (lf 33539064422427) (lf 855787293360226326) (lf 33539064422427) (lf 33539064422427)) (lf 107598678076771388835266596) (lf 3457393)) (node (node (lf 7010483411371519295630) (lf 1022425977131155478) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 118211393151171) (lf 7969840213335401267248) (lf 118211393151171) (lf 118211393151171)) (lf 7315693613) (lf 113261375242286))) (node (node (node (lf 335889) (lf 8412526032412612132894) (lf 335889) (lf 335889)) (node (lf 11611234467) (lf 1022435875822960708) (lf 11611234467) (lf 11611234467)) (lf 6107603027) (lf 2056379)) (node (node (lf 10805715087) (lf 1026922976333430842) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 855787292823355406) (lf 1466419) (lf 1466419)) (lf 53332690034775) (lf 3178809)) (node (node (lf 14563942553) (lf 124807321583628) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504365) (lf 7969741125347505913888) (lf 33539064504365) (lf 33539064504365)) (lf 131407277777063) (lf 3359103)) (node (node (lf 1335331) (lf 1022439171539320858) (lf 1335331) (lf 1335331)) (node (lf 5973352521) (lf 8191246184813662093372) (lf 5973352521) (lf 5973352521)) (lf 16040911055) (lf 688182))) (node (node (node (lf 1646761) (lf 8486529181489698734110) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 7969669056758351577100) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 52232775720983) (lf 3260681)) (node (node (lf 14161191059) (lf 963883578277150798) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 8191075026037589147668) (lf 31339638464533) (lf 31339638464533)) (lf 69825364418591) (lf 3260743)) (node (node (lf 981886983952621714) (lf 1022424877082640398) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819308721) (lf 8560136014899087638560) (lf 12819308721) (lf 12819308721)) (lf 128108608659625) (lf 1015813)) (node (node (lf 125905692598437) (lf 1022418281489170468) (lf 125905692598437) (lf 125905692598437)) (lf 1794251) (lf 2007267) (lf 12483280954)))) (node (node (node (node (lf 1138823) (lf 14362312790) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 124807321878576) (lf 1384489) (lf 1384489)) (lf 52232238784527) (lf 2007221)) (node (node (lf 11611021453) (lf 95665968119854) (lf 11611021453) (lf 11611021453)) (node (lf 11142328842320922066958) (lf 5903633721598635327502) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 9076798002144061472918) (lf 3490079)) (node (node (lf 84022336846697872777953286) (lf 117656200675414) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772813353) (lf 6789122477532624715798) (lf 31339772813353) (lf 31339772813353)) (lf 53332287299617) (lf 3457381)) (node (node (lf 105014166282391) (lf 1044959918052671508) (lf 105014166282391) (lf 105014166282391)) (node (lf 11953940559313576148996) (lf 855787294299750436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1958091) (lf 98967589650476))) (node (node (node (lf 1351813) (lf 15301853284) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 1022425979681292348) (lf 12416524453) (lf 12416524453)) (lf 8781650092016033906830) (lf 2007273)) (node (node (lf 1187857) (lf 1035945568885194806) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 7674566188674247294990) (lf 1450033) (lf 1450033)) (lf 122610245066907) (lf 3457325)) (node (node (lf 3825410069) (lf 126452293927014) (lf 3825410069) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 7969885235038023893014) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 128108474179749) (lf 3424627)) (node (node (lf 8191210140627843072142) (lf 1044959918186889238) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7896134315035445444742) (lf 855787295641927736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1941677) (lf 11677859886))) (node (node (node (lf 79791760605869320014184452) (lf 7896134291938117009438) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 1022435875957178438) (lf 12550791339) (lf 12550791339)) (lf 14430134419) (lf 1720444884832141422)) (node (node (lf 11879456909) (lf 963872583295090746) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 999903580411117582) (lf 12550840499) (lf 12550840499)) (lf 53332690001999) (lf 3309881)) (node (node (lf 50031738740763) (lf 1022435872064864268) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 7674638256163890004000) (lf 12685107381) (lf 12685107381)) (lf 9076870068535266394310) (lf 3473791)) (node (node (lf 12013838499) (lf 1022413883174158368) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 8560289152679581302844) (lf 14027399367) (lf 14027399367)) (lf 62129454063665) (lf 15301640246))) (node (node (node (lf 1812045835) (lf 810742494550982700) (lf 1812045835) (lf 1812045835)) (node (lf 97318390243469) (lf 7969732107153134878732) (lf 97318390243469) (lf 97318390243469)) (lf 103367511432038939215151126) (lf 3293453)) (node (node (lf 12013756563) (lf 113257214640206) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 855785094202720276) (lf 99517816152213) (lf 99517816152213)) (lf 122610245099679) (lf 3424599)) (node (node (lf 18144022454287) (lf 1022439170734014478) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685090993) (lf 972881983854805024) (lf 12685090993) (lf 12685090993)) (lf 909421) (lf 1106046)) (node (node (lf 8412526037914533249156) (lf 1022425978070679588) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13893197963) (lf 2023635) (lf 125358150811726)))) (node (node (node (node (lf 1335435) (lf 126458467762266) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 1022435874480783408) (lf 7046766631) (lf 7046766631)) (lf 114912858300559) (lf 8523800663)) (node (node (lf 43433863667727) (lf 95665968349230) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221927) (lf 6936651389728249266190) (lf 131403519221927) (lf 131403519221927)) (lf 103971162662587912732344344) (lf 3244321)) (node (node (lf 118208171532435) (lf 1026940568519573594) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405154423310975000) (lf 8191075027137100775446) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1876195) (lf 3539303)) (node (node (lf 105014032031895) (lf 1022408384944848918) (lf 105014032031895) (lf 105014032031895)) (node (lf 1026930679425286276) (lf 6789194543922755797030) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2056363) (lf 119858310889516))) (node (node (node (lf 319495) (lf 1015920) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 124807724646468) (lf 15637881001) (lf 15637881001)) (lf 12396644407632502259728) (lf 1908921)) (node (node (lf 5435957263) (lf 8322285622) (lf 5435957263) (lf 5435957263)) (node (lf 91882494582086001678942224) (lf 7969732108252646506510) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1126021967331803290) (lf 3178801)) (node (node (lf 10268893333) (lf 1022399588180606988) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276699) (lf 8191075029336124031002) (lf 105015911276699) (lf 105015911276699)) (lf 9003074085041039229092) (lf 3187075)) (node (node (lf 53328528793617) (lf 1022408385213284378) (lf 53328528793617) (lf 53328528793617)) (node (lf 1646665) (lf 7969930289725995352120) (lf 1646665) (lf 1646665)) (lf 7584211023) (lf 12080382004))) (node (node (node (lf 1646727) (lf 8043744273325080887326) (lf 1646727) (lf 1646727)) (node (lf 6862972516324592599178) (lf 1044959922079203408) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 5704933397) (lf 3195139)) (node (node (lf 1204243) (lf 1026922978078392378) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 855766402504769556) (lf 12550824083) (lf 12550824083)) (lf 53332689936415) (lf 3506491)) (node (node (lf 120407194820755) (lf 1022401787338113038) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916332548268) (lf 7674674284960909033504) (lf 103916332548268) (lf 103916332548268)) (lf 1908841) (lf 1089620)) (node (node (lf 1351717) (lf 124807321747488) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 8191327260602071187536) (lf 14564270277) (lf 14564270277)) (lf 974965) (lf 1032246))) (node (node (node (lf 11476770955) (lf 837764097147093036) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 7969840193544191967244) (lf 130304007577741) (lf 130304007577741)) (lf 135804653084887) (lf 3178773)) (node (node (lf 10182836929063844724740) (lf 117654187327572) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322458773) (lf 7969840197942238478356) (lf 134702322458773) (lf 134702322458773)) (lf 122610177982622) (lf 3277145)) (node (node (lf 52229017165839) (lf 1022405086275698708) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515697) (lf 8191291205416773091360) (lf 1515697) (lf 1515697)) (lf 909387) (lf 981902375571374166)) (node (node (lf 56628540203047) (lf 1044959919126413348) (lf 56628540203047) (lf 56628540203047)) (lf 14027415693) (lf 2056371) (lf 13825458254))))) (node (node (node (node (node (lf 155655) (lf 15435874388) (lf 155655) (lf 155655)) (node (lf 127005338443943) (lf 1022424878693253158) (lf 127005338443943) (lf 127005338443943)) (lf 114362766885004) (lf 8389566565)) (node (node (lf 13624369291) (lf 94566456721452) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488486540) (lf 6493920524759159963662) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 118211661586583) (lf 3162391)) (node (node (lf 810731505810817156) (lf 125352782102612) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 8191291198819703324692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510338081) (lf 3342687)) (node (node (lf 10551960966121102983190) (lf 1022420479438716948) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 13356277955) (lf 6789194542823244169252) (lf 13356277955) (lf 13356277955)) (lf 1958125) (lf 102265185058846))) (node (node (node (lf 7158066364012550996100) (lf 15435874400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1022425979412856888) (lf 7046832169) (lf 7046832169)) (lf 122609573945487) (lf 2023655)) (node (node (lf 113810124972175) (lf 8486529193584326639668) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458745999) (lf 5903651735997144842254) (lf 131404458745999) (lf 131404458745999)) (lf 119311374549144) (lf 3260709)) (node (node (lf 963857191810515078) (lf 126452159529056) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515673) (lf 8191147084731138834454) (lf 1515673) (lf 1515673)) (lf 57731139018789) (lf 3375473)) (node (node (lf 105014031999119) (lf 1022420479572934678) (lf 105014031999119) (lf 105014031999119)) (node (lf 98531217785703672605851654) (lf 8191291208715307974694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389533805) (lf 11543740460))) (node (node (node (lf 1630343) (lf 8486276979910565527582) (lf 1630343) (lf 1630343)) (node (lf 3020251147) (lf 127558584090728) (lf 3020251147) (lf 3020251147)) (lf 114912791167120) (lf 1007707)) (node (node (lf 5436088337) (lf 8456634422) (lf 5436088337) (lf 5436088337)) (node (lf 11879686313) (lf 855785093800067086) (lf 11879686313) (lf 11879686313)) (lf 8389353557) (lf 3424565)) (node (node (lf 12416393365) (lf 1022413881831981068) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 855774099891585056) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 108203214782563847118798886) (lf 3441021)) (node (node (lf 10805829785) (lf 1022420479841370138) (lf 10805829785) (lf 10805829785)) (node (lf 5436416069) (lf 999903583498125372) (lf 5436416069) (lf 5436416069)) (lf 8523735119) (lf 12080627764))) (node (node (node (lf 1646737) (lf 1026907583170740254) (lf 1646737) (lf 1646737)) (node (lf 33538393350157) (lf 6051171644292049518604) (lf 33538393350157) (lf 33538393350157)) (lf 5704818709) (lf 3178761)) (node (node (lf 10134659219) (lf 8043744299713359953998) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834773) (lf 855771900062990356) (lf 33538661834773) (lf 33538661834773)) (lf 69825364451359) (lf 3293509)) (node (node (lf 120409073868939) (lf 1022418280012775438) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015844126878) (lf 7674692299359418548256) (lf 105015844126878) (lf 105015844126878)) (lf 62129454227497) (lf 15436144742)) (node (node (lf 125905692565667) (lf 1022435873407041568) (lf 125905692565667) (lf 125905692565667)) (lf 6107553867) (lf 679987) (lf 126456320278586)))) (node (node (node (node (lf 286739) (lf 119861129461846) (lf 286739) (lf 286739)) (node (lf 1035920284480454790) (lf 1022439172344627238) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 129756332327052) (lf 7852564533)) (node (node (lf 1206973497100812292) (lf 927837187193028654) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 26941189316623) (lf 8191020979543525720078) (lf 26941189316623) (lf 26941189316623)) (lf 8191327264458147414166) (lf 3293463)) (node (node (lf 30238650343447) (lf 981902372954128470) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512781245968695318) (lf 855768601662275606) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 6510288977) (lf 3375461)) (node (node (lf 88521357615247) (lf 1022431474555158548) (lf 88521357615247) (lf 88521357615247)) (node (lf 8338874188302428700867) (lf 8560081973902582349860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941675) (lf 10604216350))) (node (node (node (lf 565253) (lf 126459138850916) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 1044959920468590648) (lf 12416524455) (lf 12416524455)) (lf 8781587041621250719886) (lf 2023641)) (node (node (lf 7600842263877932630150) (lf 102260219002934) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651726) (lf 6789122473134578204686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 6107521051) (lf 3227943)) (node (node (lf 3825410071) (lf 1035953267077333092) (lf 3825410071) (lf 3825410071)) (node (lf 11585104750433446281258) (lf 7969840199041750106134) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 130307766132901) (lf 3482023)) (node (node (lf 8191075032088930599054) (lf 1022431474689376278) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 127007486173379) (lf 8191201142220318539824) (lf 127007486173379) (lf 127007486173379)) (lf 8389500973) (lf 11677630510))) (node (node (node (lf 598033) (lf 810734802801426462) (lf 598033) (lf 598033)) (node (lf 12550774955) (lf 1022439174357893188) (lf 12550774955) (lf 12550774955)) (lf 6107619411) (lf 8389500989)) (node (node (lf 11879456911) (lf 102262098264122) (lf 11879456911) (lf 11879456911)) (node (lf 3691421747) (lf 7969840194643703595022) (lf 3691421747) (lf 3691421747)) (lf 53332690034767) (lf 3211577)) (node (node (lf 14564139161) (lf 1022424876948422668) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860085) (lf 6789194540624220913696) (lf 68723570860085) (lf 68723570860085)) (lf 135805324288199) (lf 3383707)) (node (node (lf 2617548835) (lf 1044959918455324698) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 7969930291925018607676) (lf 7047094345) (lf 7047094345)) (lf 16040911023) (lf 14362001462))) (node (node (node (lf 7379454317793767374980) (lf 1026907584915603486) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 6493974566855176880140) (lf 97318390292645) (lf 97318390292645)) (lf 48934106488855) (lf 3293449)) (node (node (lf 10403111059) (lf 963883578411368526) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 8560009907512451268628) (lf 33538661720085) (lf 33538661720085)) (lf 69825364353055) (lf 3342663)) (node (node (lf 981886983952621706) (lf 1022425976594284558) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564857) (lf 882809991307231264) (lf 1564857) (lf 1564857)) (lf 15638241481) (lf 1089660)) (node (node (lf 125906229502117) (lf 1022420480512458788) (lf 125906229502117) (lf 125906229502117)) (lf 1663115) (lf 2007251) (lf 13825114190)))) (node (node (node (node (lf 1204359) (lf 14362329174) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 1022424879364341808) (lf 2751782949) (lf 2751782949)) (lf 100949364644900102929465358) (lf 16443547829)) (node (node (lf 774698310208405636) (lf 1026916381008625710) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510351) (lf 6124994650483552600078) (lf 97318524510351) (lf 97318524510351)) (lf 9076798001593970114710) (lf 3522847)) (node (node (lf 84023517438318590189256710) (lf 8486529212276024311894) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772813337) (lf 6936696430122569564182) (lf 31339772813337) (lf 31339772813337)) (lf 12986944728738332016672) (lf 3408231)) (node (node (lf 122606352326799) (lf 1022401787874983958) (lf 122606352326799) (lf 122606352326799)) (node (lf 11953940565910847266820) (lf 8191201135623248773156) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1958059) (lf 11543167020))) (node (node (node (lf 1613957) (lf 15435956326) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 1022431477239513148) (lf 15637749925) (lf 15637749925)) (lf 1712209) (lf 2007257)) (node (node (lf 1140973581) (lf 117656066375734) (lf 1140973581) (lf 1140973581)) (node (lf 62125695688749) (lf 7969714093854136991758) (lf 62125695688749) (lf 62125695688749)) (lf 122610245001371) (lf 3522861)) (node (node (lf 5972893717) (lf 8456732784) (lf 5972893717) (lf 5972893717)) (node (lf 11585104749883086422042) (lf 7969930271034297679894) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 130307497435301) (lf 3506547)) (node (node (lf 8191210140077751713934) (lf 1022405086678351898) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486430125394151096454) (lf 7969840217733447778360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1957999) (lf 11677958190))) (node (node (node (lf 1187975) (lf 927828391100006430) (lf 1187975) (lf 1187975)) (node (lf 11745452171) (lf 1022439174492110918) (lf 11745452171) (lf 11745452171)) (lf 14698569923) (lf 1720444884832141406)) (node (node (lf 14026940557) (lf 1026922976333529146) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 7969930266636251168782) (lf 12148170915) (lf 12148170915)) (lf 69825498701911) (lf 3359035)) (node (node (lf 50031738707979) (lf 1022439170599796748) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107373) (lf 7969786161343779700768) (lf 12685107373) (lf 12685107373)) (lf 9076870068535266394278) (lf 3506559)) (node (node (lf 11476983971) (lf 1130500274231050272) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 972891881472720976) (lf 14564270279) (lf 14564270279)) (lf 13577312605488510992464) (lf 15435874358))) (node (node (node (lf 1812062219) (lf 7896017206044386557996) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577765) (lf 8191093036038052151308) (lf 130304007577765) (lf 130304007577765)) (lf 122610110882003) (lf 3162383)) (node (node (lf 14161240211) (lf 113258019946574) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 7969822183543728963604) (lf 101716973625493) (lf 101716973625493)) (lf 122610245034143) (lf 3490135)) (node (node (lf 52229017165851) (lf 1044959917650018318) (lf 52229017165851) (lf 52229017165851)) (node (lf 1548473) (lf 999903581619077152) (lf 1548473) (lf 1548473)) (lf 893027) (lf 95666572345390)) (node (node (lf 8412526040113556504708) (lf 1022431475628900388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14698504387) (lf 2023603) (lf 126457662455886)))) (node (node (node (node (lf 1597579) (lf 14630649946) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 1022439173015715888) (lf 3288670245) (lf 3288670245)) (lf 122609573945543) (lf 8523800631)) (node (node (lf 81604190059559036492267526) (lf 837768495193604148) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155279) (lf 855766402102116366) (lf 105015240155279) (lf 105015240155279)) (lf 12691792317210438467608) (lf 3277089)) (node (node (lf 711652314142883974) (lf 119855223930970) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416622761) (lf 7305658333195195957270) (lf 12416622761) (lf 12416622761)) (lf 1892579) (lf 3309929)) (node (node (lf 122606218076311) (lf 1022413882503069718) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630279) (lf 8560081975002093977638) (lf 1630279) (lf 1630279)) (lf 1663147) (lf 11543511084))) (node (node (node (lf 581639) (lf 1032304) (lf 581639) (lf 581639)) (node (lf 8560118009301034123428) (lf 124807858864198) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12396716465226540187664) (lf 1777849)) (node (node (lf 2214731789) (lf 1035953265466703926) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 855780695753490446) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1126020317460381850) (lf 3211569)) (node (node (lf 10805780631) (lf 1022401787203895308) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 855775199000576026) (lf 105015911211163) (lf 105015911211163)) (lf 9003074083391570215076) (lf 3219847)) (node (node (lf 1297054836638023696) (lf 1022413882771505178) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 4899528773) (lf 8191291218610912624696) (lf 4899528773) (lf 4899528773)) (lf 7584210991) (lf 125356405981236))) (node (node (node (lf 1187973) (lf 963857188119035934) (lf 1187973) (lf 1187973)) (node (lf 1417261) (lf 1022439175700070488) (lf 1417261) (lf 1417261)) (lf 46734814781461) (lf 3416479)) (node (node (lf 1543675923) (lf 102262903799866) (lf 1543675923) (lf 1543675923)) (node (lf 837768498751226002) (lf 7969669061156398088212) (lf 837768498751226002) (lf 837768498751226002)) (lf 69825498701855) (lf 3522875)) (node (node (lf 102815008776331) (lf 1022405085873045518) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325103) (lf 7969822190140798730272) (lf 12819325103) (lf 12819325103)) (lf 62129454243941) (lf 688135)) (node (node (lf 55528894341157) (lf 138001461280800) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 8560262142076933308496) (lf 15638012101) (lf 15638012101)) (lf 958515) (lf 12482936890))) (node (node (node (lf 13624254603) (lf 94564443127852) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 8191201122429109239820) (lf 103915460010125) (lf 103915460010125)) (lf 122610110881943) (lf 3195157)) (node (node (lf 10182981044251920580612) (lf 1026940568519524436) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 6936804533563976614036) (lf 8191201126827155750932) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 122610177917086) (lf 3391835)) (node (node (lf 17044242358287) (lf 1022407285298987028) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515681) (lf 8560226086891635212320) (lf 1515681) (lf 1515681)) (lf 909355) (lf 1035953267547095140)) (node (node (lf 88858040197222780681601030) (lf 1022413883576811558) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 15906513093) (lf 1859795) (lf 14362001492))))) (node (node (node (node (node (lf 286727) (lf 917588) (lf 286727) (lf 286727)) (node (lf 127005338427555) (lf 1022425978204897318) (lf 127005338427555) (lf 127005338427555)) (lf 1062963874826322060) (lf 8389566549)) (node (node (lf 7453250302387237781643) (lf 8412526041208705155118) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 6789068429939049660430) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 122609976533143) (lf 3211543)) (node (node (lf 98966046916740) (lf 8322416724) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857885867424645268) (lf 8191327227616722354196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 53332690018385) (lf 3375457)) (node (node (lf 10551960966121102983182) (lf 124807321649172) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 14161584323) (lf 6936768495413189017636) (lf 14161584323) (lf 14161584323)) (lf 1941731) (lf 10603888670))) (node (node (node (lf 106501) (lf 917600) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 1022431476971077688) (lf 7046897705) (lf 7046897705)) (lf 131405666967695) (lf 2023639)) (node (node (lf 113811198828687) (lf 1026919679543509044) (lf 113811198828687) (lf 113811198828687)) (node (lf 7010555477762724118670) (lf 855768601125404686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1794139) (lf 3309861)) (node (node (lf 1253401) (lf 8322416736) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 855785094336938006) (lf 1531963) (lf 1531963)) (lf 107598678076773038304280644) (lf 3408241)) (node (node (lf 122606218043535) (lf 124807321665558) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217821732469624815622) (lf 8191183127821809025072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584194605) (lf 11543756844))) (node (node (node (lf 139271) (lf 774706005782396958) (lf 139271) (lf 139271)) (node (lf 3959808043) (lf 1022425980218163268) (lf 3959808043) (lf 3959808043)) (lf 1728595) (lf 1007675)) (node (node (lf 5436219409) (lf 8456732726) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 7969822180245194080270) (lf 11879686289) (lf 11879686289)) (lf 8389402709) (lf 3424567)) (node (node (lf 14563877013) (lf 1022418279878557708) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 855775199403229216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 108203214782563297027211302) (lf 3473789)) (node (node (lf 10805829777) (lf 124807321698330) (lf 10805829777) (lf 10805829777)) (node (lf 5973286981) (lf 7969876248729490063420) (lf 5973286981) (lf 5973286981)) (lf 8523735087) (lf 12482723894))) (node (node (node (lf 1384601) (lf 1035914782559698974) (lf 1384601) (lf 1384601)) (node (lf 33538124849165) (lf 6493893502061884063756) (lf 33538124849165) (lf 33538124849165)) (lf 1761367) (lf 3211529)) (node (node (lf 10403094675) (lf 963883576398102606) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 7674566191972782178324) (lf 33538930286629) (lf 33538930286629)) (lf 69825364418639) (lf 3162439)) (node (node (lf 837756402512576650) (lf 1022420479036063758) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819341473) (lf 7969840204539308245024) (lf 12819341473) (lf 12819341473)) (lf 13282128667113555558440) (lf 917509)) (node (node (lf 125906229436579) (lf 1044959918857977888) (lf 125906229436579) (lf 125906229436579)) (lf 1695947) (lf 111830139851395718072385586) (lf 12483166266)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362083414) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 1044959919260631078) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1695823) (lf 7852433461)) (node (node (lf 1206988890464952324) (lf 981880382721572910) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 11142328842871013457958) (lf 8559955861018387841038) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 9076798002144061571222) (lf 3326231)) (node (node (lf 30238650327059) (lf 981902374967394390) (lf 30238650327059) (lf 30238650327059)) (node (lf 11437512780695877238806) (lf 8191048005539336503318) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6510288929) (lf 3391845)) (node (node (lf 105014166282395) (lf 1022435872601735188) (lf 105014166282395) (lf 105014166282395)) (node (lf 1613893) (lf 855785095276462116) (lf 1613893) (lf 1613893)) (lf 1958115) (lf 10604232734))) (node (node (node (lf 1155205) (lf 15301738596) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 124807321976892) (lf 15637749927) (lf 15637749927)) (lf 8781650092566125297806) (lf 2023609)) (node (node (lf 7600842271574581174406) (lf 8322187318) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715618958) (lf 6936696425724523053070) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 104576584825607806998102042) (lf 3260711)) (node (node (lf 5972893719) (lf 125352782299236) (lf 5972893719) (lf 5972893719)) (node (lf 11585104750433446281242) (lf 8191201127926667378710) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 134705812644037) (lf 3359091)) (node (node (lf 8191210140627843104918) (lf 1022435872735952918) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127008023044291) (lf 972881984928546864) (lf 127008023044291) (lf 127008023044291)) (lf 1941733) (lf 117659421818926))) (node (node (node (lf 598041) (lf 837756398552432670) (lf 598041) (lf 598041)) (node (lf 11611234443) (lf 1044959921273897028) (lf 11611234443) (lf 11611234443)) (lf 14698602707) (lf 14020088513050675347516)) (node (node (lf 14026940559) (lf 102263037788218) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 8191201123528620867598) (lf 3959857203) (lf 3959857203)) (lf 69825498701915) (lf 3227961)) (node (node (lf 7969822190145161576596) (lf 1022425976460066828) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570860077) (lf 6936768493214165762080) (lf 68723570860077) (lf 68723570860077)) (lf 128108608413863) (lf 3408255)) (node (node (lf 11208532131) (lf 1022407286104293408) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 8191291220809935880252) (lf 7047159881) (lf 7047159881)) (lf 16040714415) (lf 14630469686))) (node (node (node (lf 1138699) (lf 86869741010974) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 855771899526119436) (lf 97318390292621) (lf 97318390292621)) (lf 52232641372183) (lf 3195149)) (node (node (lf 12013723795) (lf 981897974907617358) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 855774099086278676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 105784551419033653416149022) (lf 3457359)) (node (node (lf 1302559) (lf 1022431474152505358) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 891817190561988640) (lf 1564849) (lf 1564849)) (lf 15638241449) (lf 1015815)) (node (node (lf 6641602578041397330052) (lf 124807321780260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13893198019) (lf 2007219) (lf 119860592590926)))) (node (node (node (node (lf 1335431) (lf 14630518874) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 1022425978875985968) (lf 3288670247) (lf 3288670247)) (lf 100949364644900102929432590) (lf 2023543)) (node (node (lf 1171471) (lf 1035923580263383086) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 6493929531958414721038) (lf 105015240155303) (lf 105015240155303)) (lf 1777753) (lf 3178785)) (node (node (lf 84023517546404981246148614) (lf 117656066588758) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 855771900197208086) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 827491) (lf 3424615)) (node (node (lf 122608365609119) (lf 1022405086409916438) (lf 122608365609119) (lf 122608365609119)) (node (lf 15369543875) (lf 972881984123240484) (lf 15369543875) (lf 15369543875)) (lf 1859787) (lf 11543412780))) (node (node (node (lf 122887) (lf 15436054630) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 1022439173821022268) (lf 12416589993) (lf 12416589993)) (lf 62128917192783) (lf 2007225)) (node (node (lf 2214731791) (lf 117656200593462) (lf 2214731791) (lf 2214731791)) (node (lf 62125695672337) (lf 8191075022739054264334) (lf 62125695672337) (lf 62125695672337)) (lf 1126021967331868874) (lf 3457327)) (node (node (lf 3825475609) (lf 1022395190134030348) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559963) (lf 8191291199919214952470) (lf 105016045559963) (lf 105016045559963)) (lf 134705543946405) (lf 3252619)) (node (node (lf 1318945) (lf 1130491477735243802) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 8191201146618365050936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584211047) (lf 11677974574))) (node (node (node (lf 1253511) (lf 927828393113272350) (lf 1253511) (lf 1253511)) (node (lf 12550758563) (lf 1044959921408114758) (lf 12550758563) (lf 12550758563)) (lf 14698569875) (lf 1720444884832075870)) (node (node (lf 14027071633) (lf 102262903668794) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 5903633724897170210836) (lf 12148170899) (lf 12148170899)) (lf 53332690001951) (lf 3391803)) (node (node (lf 10404368998033136959498) (lf 1044959917515800588) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 103916399665325) (lf 8191147090228696973344) (lf 103916399665325) (lf 103916399665325)) (lf 9076843046387410583718) (lf 3539327)) (node (node (lf 12013887651) (lf 1022418281220735008) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 999917877283504216) (lf 15638012103) (lf 15638012103)) (lf 13577312605488510992432) (lf 917558))) (node (node (node (lf 9597722763) (lf 810742499382820908) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 7969786150348663422988) (lf 103915728511117) (lf 103915728511117)) (lf 119311441748167) (lf 3211535)) (node (node (lf 7748434236364146507923) (lf 113258154164302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 855787293226008596) (lf 134702591025301) (lf 134702591025301)) (lf 122609976598687) (lf 3211609)) (node (node (lf 18144022421519) (lf 1022399588717477908) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548465) (lf 1044939577892864032) (lf 1548465) (lf 1548465)) (lf 1007725) (lf 98964502642693)) (node (node (lf 8412526040113757855876) (lf 1022435873675477028) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14698504331) (lf 2056419) (lf 13825343566)))) (node (node (node (node (lf 1335443) (lf 14630748250) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 1022420481854636088) (lf 3825541157) (lf 3825541157)) (lf 131405666967751) (lf 7986798679)) (node (node (lf 81605370651179753903570950) (lf 98962489638964) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131403519221903) (lf 7305586271203111387150) (lf 131403519221903) (lf 131403519221903)) (lf 12691792317210304249880) (lf 3178789)) (node (node (lf 7895918115861830975622) (lf 8486529214475047567450) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 7674593214670058078230) (lf 12416622745) (lf 12416622745)) (lf 1859779) (lf 3391851)) (node (node (lf 105014032031887) (lf 1130500273559961622) (lf 105014032031887) (lf 105014032031887)) (node (lf 56630687899719) (lf 8560118003799113007142) (lf 56630687899719) (lf 56630687899719)) (lf 9224444023323630321834) (lf 125355869110316))) (node (node (node (lf 1171591) (lf 1032316) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 124808529952848) (lf 1400875) (lf 1400875)) (lf 12396716473473078722576) (lf 1108019664322756792)) (node (node (lf 3288473613) (lf 125352647884854) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 7674638246268285353998) (lf 11879702701) (lf 11879702701)) (lf 9224371956382669815962) (lf 3244337)) (node (node (lf 12416393367) (lf 1022405085738827788) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 855780696558796826) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1892455) (lf 3375485)) (node (node (lf 1297089471455674392) (lf 1130500273828397082) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 5436416071) (lf 8191327247407931654200) (lf 5436416071) (lf 5436416071)) (lf 8523735143) (lf 126455917625396))) (node (node (node (lf 1253509) (lf 963857190132301854) (lf 1253509) (lf 1253509)) (node (lf 33538393350187) (lf 1044959922616074328) (lf 33538393350187) (lf 33538393350187)) (lf 5973385285) (lf 3514795)) (node (node (lf 1812111379) (lf 102263038017594) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 8191029990041315360788) (lf 1482805) (lf 1482805)) (lf 52232909938767) (lf 3350935)) (node (node (lf 120407194820747) (lf 1022407284896333838) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325087) (lf 8191183119025716002848) (lf 12819325087) (lf 12819325087)) (lf 57731273498697) (lf 1106004)) (node (node (lf 88253503491431971867082756) (lf 1022424878290599968) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14564335817) (lf 974931) (lf 117660227125306))) (node (node (node (lf 10403045515) (lf 94566456393772) (lf 10403045515) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 972881982512627724) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 135804250415303) (lf 3227925)) (node (node (lf 10182981059645284720644) (lf 7516979284) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857885867424759972) (lf 936853186030469140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 122609909481630) (lf 3490139)) (node (node (lf 52228882915351) (lf 1022408384810631188) (lf 52228882915351) (lf 52228882915351)) (node (lf 1450145) (lf 8191327234213792120864) (lf 1450145) (lf 1450145)) (lf 811051) (lf 1035953267681312868)) (node (node (lf 88859811084653856798556166) (lf 1022418281623388198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14027366541) (lf 1859763) (lf 14630469716))))) (node (node (node (node (node (lf 155659) (lf 1015892) (lf 155659) (lf 155659)) (node (lf 783718705347707014) (lf 1022431475763118118) (lf 783718705347707014) (lf 783718705347707014)) (lf 129756332376204) (lf 8389566517)) (node (node (lf 1155085) (lf 810743598894448686) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 855765302590472206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 135804653068439) (lf 3227927)) (node (node (lf 98966248267908) (lf 8456634452) (lf 98966248267908) (lf 98966248267908)) (node (lf 31339772698647) (lf 8560289130689348747284) (lf 31339772698647) (lf 31339772698647)) (lf 53332690018337) (lf 3490145)) (node (node (lf 10551960966121102950414) (lf 1022424877485293588) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 13624729795) (lf 7969786163542802956324) (lf 13624729795) (lf 13624729795)) (lf 2056429) (lf 10603986974))) (node (node (node (lf 172037) (lf 1015904) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 1022435875017654328) (lf 11342766245) (lf 11342766245)) (lf 8781650092566125297862) (lf 16577781975)) (node (node (lf 6420178585566483398790) (lf 1035926878798266420) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 8191048001141289992206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6376087579) (lf 3162407)) (node (node (lf 1677910037) (lf 8456634464) (lf 1677910037) (lf 1677910037)) (node (lf 33539064487963) (lf 8191183113528157863958) (lf 33539064487963) (lf 33539064487963)) (lf 107598678076773038304280612) (lf 3441009)) (node (node (lf 122608365592719) (lf 1022424877619511318) (lf 122608365592719) (lf 122608365592719)) (node (lf 118210990497987) (lf 8560118009296671146032) (lf 118210990497987) (lf 118210990497987)) (lf 8389501029) (lf 11677384750))) (node (node (node (lf 204817) (lf 783713203023888414) (lf 204817) (lf 204817)) (node (lf 11745468587) (lf 1022431477776384068) (lf 11745468587) (lf 11745468587)) (lf 5839167571) (lf 2056411)) (node (node (lf 9731956877) (lf 102261024522298) (lf 9731956877) (lf 9731956877)) (node (lf 797232803100295312) (lf 8191183109130111352846) (lf 797232803100295312) (lf 797232803100295312)) (lf 1826911) (lf 3522871)) (node (node (lf 12416458905) (lf 1022420478901846028) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 7674593220167616217120) (lf 1548349) (lf 1548349)) (lf 131407277777095) (lf 3539325)) (node (node (lf 88521290481808) (lf 1022424877887946778) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047028805) (lf 7969885255928744820796) (lf 7047028805) (lf 7047028805)) (lf 7449731119) (lf 13825065014))) (node (node (node (lf 1646745) (lf 86869875097630) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 6936615359831718608908) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 52232775721031) (lf 3227913)) (node (node (lf 12013707411) (lf 8412679181188222074958) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 7969714097152671875092) (lf 33538930286613) (lf 33538930286613)) (lf 52232641437727) (lf 3211591)) (node (node (lf 981871590588432522) (lf 104463134908430) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1564861) (lf 8191201133424225517600) (lf 1564861) (lf 1564861)) (lf 15638257893) (lf 917511)) (node (node (lf 99517413531813) (lf 1022408385884373028) (lf 99517413531813) (lf 99517413531813)) (lf 1663171) (lf 2023669) (lf 12483264570)))) (node (node (node (node (lf 1204357) (lf 14362214486) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 1022420481317765168) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 44535523106831) (lf 2007269)) (node (node (lf 11610988683) (lf 95665833902126) (lf 11610988683) (lf 11610988683)) (node (lf 11142328842871013457934) (lf 5682272792713718054926) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 9076770979996205891734) (lf 3162395)) (node (node (lf 47832447049751) (lf 117656066457686) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 6493974572352735019030) (lf 1515577) (lf 1515577)) (lf 6510223393) (lf 3424613)) (node (node (lf 122606352326811) (lf 1022439171136667668) (lf 122606352326811) (lf 122606352326811)) (node (lf 55531042054213) (lf 8560118002699601379364) (lf 55531042054213) (lf 55531042054213)) (lf 2056431) (lf 95669054717996))) (node (node (node (lf 1220741) (lf 15301836900) (lf 1220741) (lf 1220741)) (node (lf 11879653541) (lf 1022424880169648188) (lf 11879653541) (lf 11879653541)) (lf 8781650092566125265038) (lf 16577798361)) (node (node (lf 7600842271574514024582) (lf 8456405046) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959233624260750) (lf 855771899660337166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 122610245066955) (lf 3309863)) (node (node (lf 2214797333) (lf 126452293828710) (lf 2214797333) (lf 2214797333)) (node (lf 11585104750433446215706) (lf 972881983183716374) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 134705812644005) (lf 3391859)) (node (node (lf 8191210140627843104910) (lf 1022439171270885398) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127008023109831) (lf 7969930285327948841008) (lf 127008023109831) (lf 127008023109831)) (lf 15906676909) (lf 11677728814))) (node (node (node (lf 598057) (lf 837756400565698590) (lf 598057) (lf 598057)) (node (lf 11745452195) (lf 1022431477910601798) (lf 11745452195) (lf 11745452195)) (lf 14430134467) (lf 14093884496544902529118)) (node (node (lf 10805715085) (lf 8412679170193105797178) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 972881982646845454) (lf 3959873587) (lf 3959873587)) (lf 53332690034719) (lf 3277113)) (node (node (lf 1269787) (lf 1022431474018287628) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 855780696961450016) (lf 68723570810925) (lf 68723570810925)) (lf 131407143297191) (lf 3441023)) (node (node (lf 11476967587) (lf 1022408385615937568) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 8191327249606954909756) (lf 13490512069) (lf 13490512069)) (lf 131407076245678) (lf 786486))) (node (node (node (lf 1006739467) (lf 86869875327006) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 7231862344203410636812) (lf 103915728511141) (lf 103915728511141)) (lf 103367511432038939215151174) (lf 3244301)) (node (node (lf 14161207443) (lf 981897976920883278) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 8191147083631627206676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 122610245099727) (lf 3244369)) (node (node (lf 18144022454295) (lf 1022435872199081998) (lf 18144022454295) (lf 18144022454295)) (node (lf 1564833) (lf 936853186835775520) (lf 1564833) (lf 1564833)) (lf 1049465172316979368) (lf 1106044)) (node (node (lf 8412490009117514285188) (lf 1022424878559035428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14698537163) (lf 2023651) (lf 13825212494)))) (node (node (node (node (lf 1204363) (lf 125358956118106) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 1022431476434206768) (lf 3825541159) (lf 3825541159)) (lf 114912858300615) (lf 8523800679)) (node (node (lf 43432789811215) (lf 95665968250926) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524477583) (lf 6789077437138304417806) (lf 97318524477583) (lf 97318524477583)) (lf 53332287348821) (lf 3211553)) (node (node (lf 84023517546408279848181766) (lf 117656200904790) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1405154423445192728) (lf 7969714098252183502870) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 843875) (lf 3457383)) (node (node (lf 87421577519247) (lf 1022407285433204758) (lf 87421577519247) (lf 87421577519247)) (node (lf 15369576645) (lf 8191291207615796346916) (lf 15369576645) (lf 15369576645)) (lf 1859755) (lf 117659287601196))) (node (node (node (lf 188423) (lf 15436071014) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 1044959920737026108) (lf 15637815465) (lf 15637815465)) (lf 62128917192777) (lf 1908953)) (node (node (lf 3288473615) (lf 125351037239350) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 6936714440123032567822) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1126021967331868826) (lf 3522863)) (node (node (lf 5972959257) (lf 1022398488668962828) (lf 5972959257) (lf 5972959257)) (node (lf 103916399648923) (lf 855771900465643546) (lf 103916399648923) (lf 103916399648923)) (lf 9003074085041039229124) (lf 3449251)) (node (node (lf 53328528793625) (lf 1022407285701640218) (lf 53328528793625) (lf 53328528793625)) (node (lf 8486466157489772093574) (lf 999903583229689912) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8523751535) (lf 12080283700))) (node (node (node (lf 1384583) (lf 86867861733406) (lf 1384583) (lf 1384583)) (node (lf 12550758539) (lf 1022435876628267088) (lf 12550758539) (lf 12550758539)) (lf 5704933445) (lf 14093884496544902529118)) (node (node (lf 14027202705) (lf 8486529196882861523002) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 6789077440436839301140) (lf 12550824099) (lf 12550824099)) (lf 69825498701903) (lf 3440955)) (node (node (lf 102815008776339) (lf 1022399588314824718) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058221) (lf 855785095008026656) (lf 12685058221) (lf 12685058221)) (lf 9076870067985174806694) (lf 12080021511)) (node (node (lf 8338730055520019054755) (lf 1022420480244023328) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 8191327254005001420868) (lf 14027399365) (lf 14027399365)) (lf 13577312605488510795824) (lf 1015862))) (node (node (node (lf 10403029131) (lf 94563637575724) (lf 10403029131) (lf 10403029131)) (node (lf 130304812916909) (lf 8191147079233580695564) (lf 130304812916909) (lf 130304812916909)) (lf 122610110881991) (lf 3244303)) (node (node (lf 1220629) (lf 1035941172449427534) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 7231970434992514236436) (lf 103915996881045) (lf 103915996881045)) (lf 122610177982670) (lf 3227993)) (node (node (lf 52229017165847) (lf 1022401787740766228) (lf 52229017165847) (lf 52229017165847)) (node (lf 1548449) (lf 7969930276531855818784) (lf 1548449) (lf 1548449)) (lf 892971) (lf 98964502642695)) (node (node (lf 1368103) (lf 1022439172210409508) (lf 1368103) (lf 1368103)) (lf 14027415749) (lf 2056403) (lf 13825441870)))) (node (node (node (node (lf 1597587) (lf 14630764634) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 124807321944120) (lf 7046766629) (lf 7046766629)) (lf 114912858267791) (lf 7986798647)) (node (node (lf 81605370723237347941498886) (lf 1026919677798547508) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105904807) (lf 7969669057857863204878) (lf 105015105904807) (lf 105015105904807)) (lf 14564384969) (lf 3195173)) (node (node (lf 963853893275631750) (lf 119855224160346) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515701) (lf 855780696290361366) (lf 1515701) (lf 1515701)) (lf 1859747) (lf 3457387)) (node (node (lf 122606218076303) (lf 1022418280549646358) (lf 122606218076303) (lf 122606218076303)) (node (lf 56630687948871) (lf 1044939578295517222) (lf 56630687948871) (lf 56630687948871)) (lf 1941613) (lf 126455380754476))) (node (node (node (lf 1237127) (lf 774706003769131038) (lf 1237127) (lf 1237127)) (node (lf 3154485291) (lf 124809066823768) (lf 3154485291) (lf 3154485291)) (lf 14027448521) (lf 1024123)) (node (node (lf 5435957261) (lf 125352782102582) (lf 5435957261) (lf 5435957261)) (node (lf 11879702697) (lf 7969786151448175050766) (lf 11879702697) (lf 11879702697)) (lf 6510305365) (lf 3260721)) (node (node (lf 14563877015) (lf 1022407284762116108) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 7969822186842263846938) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 57731273252903) (lf 3391869)) (node (node (lf 1297089471455674384) (lf 1022418280818081818) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 5973286983) (lf 8560289150480558047288) (lf 5973286983) (lf 5973286983)) (lf 7449927759) (lf 12080513076))) (node (node (node (lf 1253521) (lf 981871586628550686) (lf 1253521) (lf 1253521)) (node (lf 33538393350181) (lf 1044959923018727518) (lf 33538393350181) (lf 33538393350181)) (lf 5973385237) (lf 3547567)) (node (node (lf 5570207763) (lf 102263038115898) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286643) (lf 6493974571253223391252) (lf 33538930286643) (lf 33538930286643)) (lf 69825364451415) (lf 3547567)) (node (node (lf 120409073901723) (lf 1022408384407977998) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226783) (lf 8560118000500578123808) (lf 12819226783) (lf 12819226783)) (lf 62129454243913) (lf 1089632)) (node (node (lf 88255274414891845003001860) (lf 1022425977802244128) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 15638077641) (lf 974899) (lf 12483035194))) (node (node (node (lf 11476787339) (lf 963864886713696300) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 5534689832924518449166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311441649815) (lf 3277077)) (node (node (lf 810731505810817156) (lf 8322285652) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 972881983049498644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6510338137) (lf 3539291)) (node (node (lf 52228882915343) (lf 1022413882368851988) (lf 52228882915343) (lf 52228882915343)) (node (lf 855787295642878112) (lf 8560262115688654241824) (lf 855787295642878112) (lf 855787295642878112)) (lf 614443) (lf 94568603549726)) (node (node (lf 88859811120682653817520134) (lf 1022420480646676518) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 15906513037) (lf 1728691) (lf 786516))))))
set_option maxRecDepth 524288 in
private def p19537 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48e01f8122824300fc09040ad807a02b2053c03d014d02a601e80a8820700bc081411b807e046a083c02f020d14e628c85388aab146c2aa45538a36154a2a8c51b0aa107b601881ec83eb00c40fa41f1806207c20f9c03103e50e660198398867b192419e433f8c920cfa1a0c64906810d0e324834297d318fc5f4453b8a3214ea487c63f121d0056018801497cb191c652420980820822228c03317c90e261da851d07121802042c60101ea0212227c44f08a2008a042c5970b2a02146394cbd807a0104154491f8b52076c133490f8c86190448f48f38a3e165c0f8828091d323cc26b84d311d123ce47984e5121d0fc600d83f1197933361e983d90715332e250848e802b015c00a81f08cc318fc3304cc997c61c2a2a1c5170b82187c0fc85428ca318fc3284c598c06169c326c63f0c991ac639586b097db09145f646518c9a316432846ed8e561bb2369c4df0c9d198633086d2998f0b6c3004cc58c8a09141954cc385260a6c1a2408d80a2330c04647118e561c422a0c5bd0a81199e39a866700a132de65b80508e871c3c39b87428d071ce4341472f8e821cbc2f246f58dea19ee39d867a90f321d41a58878998719b43324cc18d320702486c0db0225137626e84c90996133447544dd921a23d426e8910921b137c27088e491db23b4272890a91df243426888ee91c7134c26b88e2997f04fc08d4cbd876a10c2362c7370d8932ee30587318e6e1cc42f246738e7219ca336c73b0cd932e6336873b0d09239e26f84e111cd32de65b86668def1bdc65bc7350ddd1a8639a86a0996b0334035416b829601aa0b4c16b002e05a2659c241069a0cba36dc32f0db612b2658cca50976167422a8453049a092401146ff85b20b5c63b46db8db61b7c37f4caf8c8a1c1a651c62119451bc639b86f098bb1b7c36d47178e561c5a3a4c64518b919463a486d30c8219442ef832a995b303c39e4cab98e6167262bc51718ad32a630b85bd0c9d329e06580a8994b16542fd84ba9947043c1864ca187b601aa5f0c64917be0d0c5f082d705b231ea347c7390d1d327e34d86698cd201425efc6490b36095412b8bde8d9b1cd436646d18e021b4238fc5b70c9d160638f858098f319242ff82d705b231e425e4c9d88a6008a39fc649096e17fc1a2465b8cb61cfa330c6610e7a193264dc64904a20d6c1a04c9984a2167264bc0a50859321664286f0981319240b183f51812325a32ac6410ca9325e324825702c60d0a64ac0631927019c0e347078c36194a32ec65d0e0d313e0288c4f063132460758122991f16dc6104c8d892e11c2645c30f05620dfa638c64918e11246324815f18dd122e24885f1091532262e28c878c82186c3284c858e6e1d3a1f6c3f107da008a641c6410c2e16f432845458a2e1512640c51b0b920ebc313855698ff08b411385388413146c28f82088e3b1c7432746fd8cba1bf263ec7410df531ee1fa8c7987e6008a63bc3eb07ce008a605cc0b0df531d600f81668e2b1c543a74c738a3a147c0114c7186ba0d12637c44d09e212f2636c61909ca193a635c225043e2e32391cbe30e4531a62d88c4298cf16dc632c6410ca1318e052825106c20aaa630c5190b5e310a35bcc590e91197e32f86b68e2b1cdc38a4c5f847e0acc1464c57873e151232bc65718ae0a3262ec2cf0655316e12282cf066511be223846e8b1f16442c784b48c9f19043274c598e961cf235ac72b0d69315e35a872b0ea1315610385cb0415314e071810298a3010410385cb184d313e36786698e4219a2626c38307650c160188227039a07c217dc2fb0bda0c12049c02d04ea024a625c44d096d2bce05d81ba81cf03a4073860088f30b4419e42e3805e184408342e18be617fc24442df85be0b841718bb285bf2be416f8af288e711cc23c8600987715341ea8c3a989307340f74c4780860e1c1f283b0988b0d3436a429f96da0f045ba42598b5a15ba0e9c29f0676074c12c4c438c92092c2ce4c418b920f942ce4c3b808230ea07fc0e501fd30fe0b28167067612cc2ce4c3d848e16c41f4859c9877082c01083b498730d6c43c4c3787a2106c2214c3580860f540354c3384f630a2618c0e505e603fa617cc29185b16c413f4c2b866a0592614c02d01251a7e39d869e984f089c02081cd04150a5614a8c25808208a410646e58e721b92611c321064601aa610c6410c36195a36bc3df00d515ce2b985770bca0cac39887370dad307e0af8c1d86ba301a60dc0e30209306602f84a2982f111c24b846e982b17342184c138c4a127c2444c1182b205740114c0f8e961b4a606c641059e186c1998bf50ca1302e32d874c981317fc25e4bdd97ba12f2603c64904960d4c1a04c058c821714122865517ea0cba5f5c5150c1616a45f54c0385a20c0a29bc5190a6d300632383e909752ffe18f82fe97fb05441994bfb97c61c125fcc10f03052fde1ca802297df191c5f74bf18c8e113427783ef09792fa630385ab069e193236ac64117e2198439e8be90daa196c3a686530caa17642b8864c97d30cb42ed8be897eb1d345f9c7410da92fc632086d30e920cb42ef865297df11341f784ef09692fb6166832a97d7076c2944be9865e15dc326471d8b021d343a0871c97cf0b5c1054be587060f3c307839897c71d2c3a44be1897617fc1a14bdf89762f7622984550045) (ReplayFast.packedGroup 6 0x106c20f8b6b16e62abc0c08d5787fa29b4037809d011619d633686749aab12841dc8d5116de354e02f84429a5b03e469681129aa30ee41de83c316da334c5b54cb99972022a342c06f013d152e025804f04c60ada296c0cd081a0ee42214411809a012c1dc840d13b2276c1de83c907962db45b88b75008631341c183b10a96119423a847f08ee2c545b98411155e14b43008d511aa61a1459b4d538066013402580af00fa03c40b680ab0046017c06580c705a607445a78a6d16860984044866f0d0e1c3c0818ae29aa3276c4ec83bd16da0f245b883b907060ec423a83cb16ea31342a5852d0c0211fc58a84650a8e15340218033009a013c1448d53166e01f407880230392093c6a882a70cd6032c65282370d1605b4035870f028a2b8a296c52d0731354e1de8b6d07922dc41dc8383076211dc5b9847f162a1194026804b029e1a16070817d035a044c6a7868514da19b40454d5187720ef41e58b6d16ea313429e854d03fa2d126a7c075018e02a26a6cc651a972fd41954d4987de13cc25e4d47845e07c2695c3ed1a55350e0ba81291a86038433b8687022532860198ca092331134246474389a6137c48c45258e8614926a2c0b7016a2d426a1c0730139350606180b9155134fe1e48a5894132944504853f14b934f62d586050c991b06360868c9907113c24645418c2e320c38a85409a7709141474733879e1cca69cc1cb03b934de13881ee9a6b05140834d338292128c03181c69a630b641a14d2f82760482056c0c9015934b633d86849a5717242ce4d2980ee059a693c17b155d34961658d009a4703ac08e4d21847e171a32bc5c50cad347e2e48627075e154268ec1db0c16149a2bfc57f0665346e2e286549a3318c42a84ce586a6339268bc2470505345612382aa9a27091c2ce42ed83b60bb2688c1eb0605343e19b8600994707e46514d0d8d7a342e366831897bb184c5ee4c7f8c1e31fa684c5bd1a021d3c6104cdd86b63372683c139023534160f585389a071c542a14d018a2e187c398434184ae0d0267fc5590aa533761288cdc8b8f02642e3828e99fb048c64880ed067d196632c873c993f327c0dd45e5859e328a238c5e508e133ee0878621191b111c6464bff8c222ffa67cc59b05050cb6167832c99ef04fc0904cf584560832679c06100ca071a655c16302c20cec6554cf185a20bfa677c13b023533b60f58ceb8b5e14ea674c5ad0731339e2e6859c99cb092c19e4cb785a2180221dccb70875338e1258cdc99c3078413f4cdf87d212d263fc62318fd33761a8847899b70d6c6184cd58c1a1cc2642cc8508e131fe2b385510aaa160c2e58c7f19aa081a66cc6b70c99335e2e5855099ab073429c4cd387060ec2379c64d195a0cb22f2c6f30bc933461168206999f16b41cb8536999b1cbc3a64ccb84a20aba661c07d014d32ce0758cb1827a046a62fc2390add30fe15582ad049e082a618c251067930ae166832c97fb0b6c00c8164815f01f40574bed80a21a9415d4bdd83d60bf2486c07d01510b0616082bf00d523ce16683328e9703340564741846e15ba39dc2c5058601aa39cc0eb02351cde22684b48e6b091419944298b2210a2399c38307691cb60d08c3e811b0094046472b8c8e32c236dc6450db5195e320865687e31464479401180220fc22bac64717b915ce2ba85728e5319145fe47218c92330a38dc64517d91c3e01b890c8a83145c2a0470d8c4a332a384c64519651c1e2dd8c5e8e0719043834701828630c237dc0771855149628a852481f3009c07c41df8052077a0eec02903b90e46015839081130094044408b804a022a08ac0370229044e01b8112822f00dc08b4111806e044204dc0350135027e01a809e813b00d404e41fd807207f20ffc03903fd07ee01c81fa81fb009c07e439380560e4a100c039040103ee01380fa874700ec1d143a580760e921d0c03b0741194e32086528dd31d0438646598e961962370c7210dc11ab639086ac8d471c8435146bf8e421afa36fc7210dd11aae39a86aa8d0f1cd4343467d8e6a19f2363c6df0d8d1ace36f86b28d271b7c34946f38e121bca348c7090d21160639585808dd71cac39446c38e6e1b0a36ec7370e1d1b0636e87028d5f1b7437546a78e021c6a352c7010d8119ae38086ae8ccb1c04352400d8e760032331c7390d4d179639985e48cb31cb42f240518cd601422f1c66500a1177e3318050801b1964006432f89c6054419685e30c820cbc2bf85df0af6193c3a687410df612b2195c64506550cce3228332865b191419643318c8a0cc2256c6430959149e28a85268a5314542944cbf8a3a3332653c03f197d329601e8ca698a3089c6284c5580823152049c0d1012531fe28c8c7e98a700bc6294c4d80863132631c5cd18c5324601f8c9098db170c6364c6f8c8e31ba625c647189511e632484789893089c62441d38102074a61dc22d187503fe01780fe986701dc61942078082081a105c0410415083e020820e876b010c1da43b380860eca1d8c04307610ede02183b6841b010410641ef806207ba5f3c04117cd12e632384b8896f191c25b43458c920d1225ec647097912d632384b48977191c25d41d78a3e075a1c5c51d071504160178104820300bc08040ab807a02aa057c03d015d155e28d8556983700bc60d411d807e047208fc03f023d)) (q (ReplayFast.packedGroup 6 0x4fc3324d7587060e62115c22b041535ce0718139023d35c60e681ec9adf03446144d6d85ae095419e4d6b8aae33442a844918236124408f453b8b5a0e5429d434182c60d026b4c14501fd34663118d190c0129ee53d8b9304c22eaa6b3c0cf080d35960648cc29ac7057c63c8d5e993b166c12a8c9d096935766ae83429ac30fa425c4d5f82be35741a24c798bfe31e26aec59b04aa095c2ba4d5b99b2193a6acc5ff09622f7c1a2454d8a9a1eba6abc13d024135563a286eb0ba5354602f811a98f312f41fa8c789a2711342444d058c9a1cf45f18c6499830ebc31384888da718643694cb989622f82629c66719813106248815f0b360d122a6c54d0f65300e0af833e96eb146c6204b6b98ba1d5463246bb82be352215cc223017a022415c866d0d7507d611981f4968b0904195478f84821e3a4edc55905621752448c2330add223631185ce908f17cc17e47ab85a2300c17e814302011e9e0f585af04fd1c9637487248e0316b420084090a6e034c2b6856b00d51b1e143828303c2093401146af8be218f2355c60706961932346c7230c9d19de60687a68c5f16bc682454d898a1eaa2a5c54303f21c64363830c8853039c214453d816a05c40dd4535823e14be07780ed0c0114b603a80c71852353c053852187ca173414f440b88161624201447d85ae09541a1447581f20c54217c6d10d0110a60a08100883b14fc0fe44178d06198c08881fb02da0a2405344118bc619ec07d43f98d5e1a321fbc429085d014602886a505710eee06984428757160c2c88406853f16c4689420380d2018422141c981d6329a08bc3c10ccd013e1fc83ff0b3901360268b4f009e035c5b783bd16da045c5b883ab0772072423b84a2839301345a7804f01ae2dbc1e18b6b01a229b40658aaf00de10441de8b6d022e2dc45b981c91aa211fc58a81b10302140442941c9809a2d3c02780d701a2032c1f2842d0b06101a027c04d169e0eac1dc804f16d60f1c1dd83c316ea2db45b78237186a00b4221841d083e105c204858b04b216c42a682af058d013e0e48033009a2d3c1d583b9053e010c1c1806b045e1482026c04d14da07245ba83cb078e2dbc1fe8b6a809b045c5b883ab077227644ed853d168600c40278ae303922dd414f83cb078e010c5b78b6b07060e6429a83f7094611f423b847f08ea2dcc25a8b150c0235640e8804d155e080c011807d0a5a2cdc25387ec809b012c0378cb9022e2dc4026846508ee11fc5b98b1501b6060408942f981e21802101c0170026033420f80ab00d6334c62685cb040611f42a942f783a207c2027c53d1686045c5b883ab13b2276c0278b6b078e2dd431781010466007407382f90a5e07c2027c53d1686045c5b883ab077227644ed804f16c20bdc081801f073214c429a829f01ce11f4251404f8a7a2d0c1d5804f16ae0bcc083404f8cee2cdc038804b04c6022433886a50cde1b3429e8b4307560134027854b05120c6418b82dd18a6040c58a801d060e2d14113c227040d19de29e8b43075600c4158870101fe0bdc1bf467581f2001c044466588fe047a29ec1d9077207245ba829f078e2dac1c185218732120e2d683c58c1e14e21dfc0e50201072608b863716e1045e1e48b6f022e034c53680cd155e035c5a78061078a2dac1df8b6d07060f345ba83b913b2276c1fb83fb08820ecc29e85470a9a16745a281c90a42072c5a181ff8a620e620e4c25b04c22d0c29881cf03dd045e0e48b15078a2dac1df8b6d0706010c1e48b6f079a2dd41d5804d009e0ee44ec89db194208b41198239046e2d145a18b57169e072c18383fd07ee0fec536826109062abc20f83b10766119429e854703fe1674335807f0d1602a40b681168907012c027828b00de120c0fd456981ba03ea0e4c3bf16da010c1e28b6b07922dbc1e68b750756012c1dc81c9189a103420f8aaf07fa11045368ca100de08b41198237168a2d0c5a7828b04c21a1433a80888a43012c027828b00de07f4241c0890cda1aa20e4c3bf16da0f345ba83b907922dbc1e28b6b0706120c5b984ff00860eac0e48521194215a41cc4521879211045b741c9877e2db41e68b750a8e0ee41e48b6f078a2dac1c184830a9a2d1429e8b730066010c025804f0762110c06680d301ae2abc1568a6d169e01bc145888b112213ac2708847013622340d781190cee057401186ab039207f2241c41b090a0ec21d5c3b907562dc41df83c516da2dac1c1839907562dc41e48b6f0772017c1df8b6d0906110c20d841f075e2dcc55784ff0a422c540d8818108d2216a290c3ab16e20efc5b683cd16ea120c2a68b45078a2dac2988b430396148409e813916ae2b8c174845f0cc9120e24183ab16e20f145b583bf16da0f245b783b90e66313420d8b730c4a13fc246813915c6219622f87fe8907120c58a83ab16e20efc5b683c916de0f3402f83b90886106c20f8b73155e06c423484ff0302219c42d83af0a822192241c3ab16e20f145b583bf16da0f245b7804b0772120c0778cd3081a107c557812302da355a332c04d009e077c33280fc8757013c1dc813f0296051458a8b5715c612846aa8d5b16de0ef41e183cb16da2dac5ba87330756153429e8b45060e0e64290853116860ba40e581df03fe198c34e46658cca1a026adc13f162a355431b8d59881a012c5ba829f078e) (ReplayFast.packedGroup 6 0x113430284b5080e100c2c2859f0b5a16c41c6882107321e6c2b98dcd0f722fa40ed87450e2214a204bc8e5012e13140c7881d07d2113425a84ef0e0a06340c2850b08be064c1b78afc830b025c26288e5031e20740c683e9089a12d42778184960b147428c8398830b1fdc3c5883d09b606d441c8435030a186c3eb48e5831a025c262878b107a136c408861911ca3234378874f0e3e20e2472c097098a20440c6878b021e1f5a3adc51d0a32019c1cc41858e3e2fec289410d8192243204bc18f031a201c3fe83e90f0a06d440484db012e12e425a814f089a1fec3e4810b8e062fe43488752812f20241b7880507d216dc2d1878509b61f2438187510ea61bac32e8691012e1fec1bb88e4812f1c143ad8785036a113427784bb0fd6064c0a784350306061428985d30bae2bf4086810b012e0f34111841091cb1e143e487030ea61a443a6865b0c361c143ae8759036a2fe40a784bb17c217ac22285ff1bd61f6a382c14102020efc07484ba8ae7006c00f845302ca12ea1cbc0771851064e06a8c93088506360c6818f988e12fc2608806831b064c40a8647104e0fa40c68737031e17ac22285ff0be217ec21487ff0c0a1d7c3b0880d11ca1f7c41486190e0a12e41bb837b05fe0e5c3dc82cd0ae51c163b0875f11ca191c2fd85f10bd610a426384f30e0915ce0a785730de523962ff8d591abd1c1641487df0ffe20343f786050c32170c2ff83971ab60fde2d18824872f0d1c1a58bff0f710b8e1228c0c85bf16c4614840a832b0dec31e4193832a131440e83e9032617c40c7c4bb031e12d20c9c4c507d21cdc0c681c3038a0df41bb837b0326128c03483dd07b20b8c41c419386f60ddc1be84c507d206340e181c5036a0b7c262876b0ede01ac1f487371022125c41c8193072e110c6df85eb08a618f42b68398872f06341cb87f7086a2f4a1cbc73709e612e40c583f68327131441c83e90e6e204424b818d072e1fdc22184d1086a10045ec8baf0b06162c2d8819305561e8c15987b2872f13141f487371022125c27984b9107a0efc2698b0508c62f5a16fc3e90e6e204424b806910720b7c1718433087e1fdc26885130e0a2f8c636883c85c70fa4200840b0b5a16c44178c290f46006400b8075068207bc0808d790fce0bec3d987c105660d240ed8b8485bf01a41f487371022125c22386470ede1dac1cb8ca1105e239428a8609107a20e432084d30c321c7c31e82e30e9e184439882df0f811cde2788736832b1d643ae87fd100e191c1f4818d032a063c27884f317ca12ec3fd88090fd617ac22285ff0be2356430c8c6d08521f6c3a6865b1bd506560e184b9096a0efc0af85eb088a17fc22687db0ff6065440486191bd61cf43e48be3195d37ae1bb837b05fe1edc30382cd069615cc355419589a620220c6c18d032a12e2623c8270ad3130c3ff43f787ee1ccc62385c908590be61d88569076903ce07982f8811701bc059808a9bd316b429c4de7839607ea6f2c013001e05141ee806a9bc70f4c0354d95834a3652143c3d1083e0ec213ec27d0b160a1a6f0c3f90749377e0c5852c9bbb0f6c1cc4ddb87aa0ed26bbc1ed1aee07c26ecc0cf1851375e038808a9bab0f4c1d84dd3833e14b26e8c0eb023d373e07181a3023930be03b8c2e822f00ec08b4dcd8c220b442394dcb801e004c03541d183a20b6a171c2e30201348e07381008ceb066c691442f8cda19d207ec42f01f9372608182e385c6039a6e3c3830e660ec42b4c5c90aa501ee097856880f301e403d859c9a4711ec69141ff87b607fa208c02708211f863f087bb069620ba1d1c3810a7e0e8a6e2c19d1985348e09f8d229b87031c6144dc1805a033c0354419883210942ce4dbf89e612d26dec46b022536ee06e82e901f11bd606e813308be126607d86f5093130660318c188527084c0e581de80ff01fc14980aa8daf035c36b4db980e6026a6dbc46b13611ba629386e90e25150640688230fde0e7c2a04db580fa31ca6a1cd89104127a605a8d428a8320a441088231b1215024c0c9eb13d22874175898092db02d44b64da58ba227821e1cda5149a0f0c52c4db385d634e26d8c0c700ea029a6d6c5970bfa146428f85e9050609fc6c08dac9b5f01c40444d478a32147c6a34dad85fe07c26d5c13901c604024f5c9eb13060b944bd49eb85ce0ba44f54da993fe0b9c4be4da780ca079c0834da587960f1c523494f8176030c4a746758cf619d24dbc37904fd0bce17989b69b4701d405540518ba201426c9c3d31b25368607281049b3f03fc02a8d809b0b19cc04d49b78a32147c6c24977937e26dc17489769b3b107c1d94d9b8252044a6ccc50f0a1a295a6cbc5190a3e08cc0f8446193ba11844f14d958846353a02dc05b00c2034c06b83f09b27146c28e84770769014614580509b2319b40444d81805e36026c7c3d70731282628c851b100a200c2ad880091cb2f942ca85fb0a3612d447284f100b2010402180550ec6128c5044d8d8a32146c3df87bd0ab61eea6c5cd830f6d3626411855b1049361e18282a690a7139442948e582ba056463944eb89d623926c2c23103e123b626e88ec9b0727544e682e912f1296e5298a5b08d626ba6c0c0e500ee31ca6bfc06700ca15ba6bec3df1af7035c221462f8c2618ba6bcc5830b160aaa6b8c3051ae235de2d785368ccb))) (q (q (ReplayFast.packedGroup 6 0x2941af82bd0b9a3452197c32f17ea1b6a2bccc5d0eaa1b6437e844b09be193c2bc84ac9c830d7c1534e3f875e124a607c2411c7d1d261af81ac8ae30b3c2b8864d0e92303a71fc5b716d538f613582730b3934860d581ad06be3532171c5c505c534161598d20872b16b463b8023072a1002607c5711a091d2639e857b181e1d2271dc4b3195538e60768122993b16dc64e43ab8b060eac20483d70885066e0cd8cfc9c6f017c1634e3587520e2a719c2d902c20cfa660c5b70b8623c2620c2bd198106fe22684ef18822fc20dec1bd008e06fa718c52f024538be09e811e9983091c3d3432b84820d343608cad0655310631383af198207242494c0b82be13c463c8c408da7302c3694e2d81020592715c179159138a605281b09c4f164c1414df1872a0e2a69ecdef1be212d22a2c5bd0a891b061a68d3c8cb30b3432c86aa8b0316842c044ed8d8213b2712c3ef09e612e26e7c2411b9d388e65687089117222c682411d827204726b5c3af0c4e17246b5485b969e2c7c0ba8aba90a707e42a2425397ca094c25d44eb89d613a442944eb89d6216a445c5c5111538862d18d049c3f06c40d6807d0155222e2e1888a9c3b058c0b08c7284a7114c22a82530b39386e1f28404975f143c5d74e1987d2101a70bc5950c0131ee1698c7a9c2b2fe43004b13888e2c4a709c151103d384631289188723148c1c846af8bd61aba707c4c3103d383631185509c1717b42f9863c9037130c40d4e0983f21c1a6f4c733084d2c4e28b8b129a23039c0824cc7803e0084663425384a6093c0114cff889a1802596c5cd07de1672593cd611bde3042589c61d0e610a3635a86eb051a17540fb8cfe95d30b4c1248de88b3716242cd8284958f054440e4aad8036007c0b246138c263442555caad162606045b34a9995562cb40bc8a98955705dc0ba8acc952f2a5c5ae8b1103022aaa54bcac7164e05e454b4a8195aa2ba40c08a809c0f050c1df4e0584960b441aa8342952b05e454a45398c2614e2392c7250ba9380e2c18591080138062dd85d49bff159c5fbc6230aa514e62d6853717ee14e263ac01b18e937f60a28102875b010c1d680229bf7034c1cb49318ab624c26eccdd9096937e66b58591071537de01f803d03611cfe39f859b0971325e1708ca709252fde0f28bf6908f173464b45e78bce211a670c24919c137d638886eb0a4e097c2ea4d5d82be357208ec0e30239355e6ab812102720bfa6f9c5a70c06149a63dc5ff05aa31ec25e4df187ea008a6f7c45307e612d26f6c3e918d137ae12882d1040a37a60f081d69bb317ec2ce4dcf8c9a32b43a44dc3849609fa23ecdc308f9247e11f891e8db7138c0a886550ca615ec2bc85dd0db5371e5f486b71a35370e00c801d02cd1ba62d0855b0dd234aa359c34f047e0acc5f4891f0d661d1a695c55b0a852d16166834916891c06307870099b3146c6954cab8c9232aa64ec5a319b1095e12b8c9c9a33146c68c4dad8b0a36b223ac13108e934263208d088713010c1c44b6b8c362daa683c05f077d052627481488a7b04d429e461f81c6341a2a5c61f0a950fc62c283f09b7b0b3c5a24c878b6e321a6ddc1311b750e8e1e383a2879f0f3c6e34db3825a36f22b9c3f30ae5084e1098db2883b086420e4dbf89b61c0a3a5c4230e9534ce1198d329b0b04e46e74d4587de36fa69cc2131a71016e2c2805a8d0b02cc3424d37845e34da6a0c0b91a89316e0628d408e1f049c38746b98c8a316a15dc0b70576361435c4da380ea370a03fc0cb00fd35d61e78d749a9b031c6d14ced8c2633b2669c3cf19a531460e68c50989b0f3c6264c49806231225b5cb6b0e912b1e0ba8177158d2fe616a8bf899b333646434499826612622b8c5710aee35326e6c3e90e6d05ae11a816a85eb050c08382f51a45372e6f483988e9706943a54dc1806e04b43334d5f819a108c0cf890c9a6714c40f84cb98202041c00b8dcb03ce30a2068c0d1072d32de0658cc2995f160c2c9827e99431afc34d4c95831e20543fe84c51039324e06680aa8daf08dc36b4081810602042ce4c4781ae08dc1634bf985a6008a113c1cd044d2f5e2ba816100451c163248cb68d270b4c16a83ec855b0f441d942a5855a164c152410b8b760a3a04bc09702161ffa201c7550ca90cb63a68bf306590fde25c84bb089a13f216fc099150d05260a48bf8830b0b441a88bfe82931a4c3aa8c2080f3191c1ff807717ca01e20a3c2df0801042e0c68097030a063c40a8827029218144068bd7028e12ec0a784c7101a1e1c0da882902161f3a0a3c4c70e0a1d843af85eb0bfe114c20183f7028e0ddc65c82ff105220943ef87b90c3216dc1a58d5a97af1e1c0da84b9029e20a43e78b8589d2042a201cc9519e6071c6e080d50805064e22a84b48293025c0c2818f102a06340a481928923078c0eb4451869a1f7a0c9c44d096a13bc0c98625089a12d427784bb0c8e12442b98451091e04ec0e38063019e100e2018afd99d2101a228c45100c6033c57e4451838e019c1d9851b15fa01dc61481650b6203cc228840095fb100c20385ad1ae91246312844d0976191c3b0875f02c2058c248848f11ca100420585b11bb1239663984510706180416b80228923113425d8161027612420c2c18f07d220520a4c149038e018c06780d51a66063c40a88270c8e) (ReplayFast.packedGroup 6 0x212c4c1813106da283c38980c1016e02f44eb8965128e04ec6978d4f0cbe03ac4e18bf10a951c4e2308a1d00e60a544d1836d141e08844548519114a169c301889b0e261af46e782b68e27118450e888706da283c110835f0c3e260c374c1311a150a560398461143a17f428c851b0a3e17a401b8307025627fc105820f05420a546138211045a259450782fd146e02dc3ba88a505773a042ae8bec80e7118450e851b0a3e0b7418883130dd227fc105820f05420a546138065045a25945078981146e1c4c4d1807301fe270a039c51900e605ec15d855b06be21aa389c0e30cbd1ba62308a1d06260b7428c851f060e268c374865f00ca04e40f889ea8dd30b742308a1d0bde146428f85e901c627ac6cb81f1146e01a429f8a3108fe18f232fc11b02da06640c881a31386275c4b280b51b72150e339869503750a4601f80410521015e02b80530bfa1ed466d85430f85152e0a888a08a8720f41a587e8813b21e446f8e4f1151015e02984610bfa17a417e80570bfa02743f4853d99b61ed21eac999136214fc4d443438b1a165c720409d813a20f41a687a4813b146c2f484610bfa0bf461381d905fe16342fd859703ce02746d683430f6a0a9c1af861f03de1fa43c681511802207a0f7c9b913260c1c4df409d8a32146c15882bd1126226444b88950b4e3a0c04e40578a36309c2c685970a32147c02b803d0ee607bc199c2bd055102763928df280a7027428d851f0512083c28c883703f228041b6836700a6236446f88830c06076437488dc80a727fc4fd85970bfa0d0c1ea80531282098c3d2405393fe11844fe85fd0a32147c2f4833300a60bfc0f9887504be279a029cd8100a60e5a1eac5fd0b2e0d0c23089fd0b0a0a0c19985fd0b2e0d0c23085e90f8633c43b88d8086670b746cf8da88523268c18389fe813b20dc4988245059e0c9428d851f0512083c23085c103f2152c2a18a0d13fa2804389871906da0dbc1b18bf30cbe27ec4e7816d06660a4406080e10a7a01cc34a86730d0602746cd840d073e0f5450248378a3620da441c9e708c2165c2fe85190b0a17a44ff827f05fa220a230ce8f06d6118450048898ab62372230c37306d628b474888bf03f2146c2c683790b2e3a3c1b582a70bfa0dcc19e88891d1624bc18f846106963a0245fce8b0a32146c45f88c10ab6230a748ce8b0b1a0de42cb8e8f06d60a9c44a48898fc607e44444e8b86d618e45214d3f9d161e9244ac5190a36225444b855b1125293e7488a4e879b34fc1e683cb14ad34fe69f8a5c9d23296429f8a06878f0f1c1e68a489d1f146c28f822a9d1b202441e84c5105139fe522852313e124c673f883a88c3146428d893082b711844bc415782ae056c639409f8ce6027a62fc5190a360f7c62f4e8b8fd20d3441e488390f2220c454487990f20d3c1a6889a9d1324f44e88261139926164f68a1f05d2261223fc51b0a3a11fc1da4e8793ce148c5014e858b2a16142004931926224b2441c92d03b6220a740c5190a363a02629c029043a314a741c5bb0b6a2252740c8a50ab6229a73fc5190a3620dc2ad88309cfb0d5c0f748f78b6a16e447b4e7b818e01aa1eac51b0a3a0f5273cc3d9160909be28c851f04de08bc0f74da593ca36944e84db581d636d273bc3dd08851516246848f098e0e6c2a24cb587ba32d22a2cca90e2a1512726c5af0ace0f1270bc44d19bd38562ad87e2908f211c66a8e4c8ccb0f4c332847f003e0ec2601c2d11805378e01f80430925325e2f98c969a9737fc2d78567044e0f1239acbf50e69189e0218de2867f0b4419f41c9833207220dfc44d07de189c0df4ad1869a09042bfc5c50bb515ee0b88ad08af3137c22585790afe0ccc3a6857b0c9d33561e883b48b7f18742df46618c22191c2ca83f51c2912f63238e17097919465a28bf518d911262248cd48b0314542c043318cc20cc22edc6511cee176c6a54e7798ca17643284e758b46193262bc23303dd095616b825506891eae30887aa95932b245b08175165116fe2df8c569a6304146d08d308c270d5470282d10c26381c5ee4e7380ee008a67fc64719fd32b60d6807d03612f163088031005e0c02477c4dd11dd0bd630882fd05ea0c0a57ccaf908c62f12616c24b06aa30b2002c21b056e1af43508667000a0772384c34d0e1232b462c43d587aa0eca086c18b0219189e2e483af0c4e065c2184e719a8a3252737c34d0fb539b626287849cd7136c68d46b78d6e19522b8c34d0ae10f861f084ba9cd3053c25d4c0386a2300a733c5b70ca93996159810a88e3111c24b8645059e043c31084709c8f156c7234e238c3615c2360ce230d81300e1ae8c02867f0d4419f47238e463192731c5b71cc313a430c864e9cbf0f4c1da4e5d80fa059272dc6250c7939662698e578c321c7a13ac27501a13956090811b0c4a14ba729c3d9006600f4065816a9a3b050407f4ce784a2339a1c8c3c7072130f63238c3c965b191c5964c4186ae31022a2c6170a8916a62d48d1c91cb010c4724e519c3e032c0d8478f848a1e3a727c349110539360528c149c97131441e4e498b7210d42e94e478b6a174a71fcb7102ea2b3a696c0db1a59189e3138e3e8aff2fcc63e857e9c8b10d42eb4e438b6e174a4edc6470a36172c61e47a7898a200237ec62f13b61e9a2bfc57f09591b6e2c884088db3)) (q (ReplayFast.packedGroup 6 0xb7417383051b2e07cc5178a03149a096c13d82a1129619b40364003810a19fc02e8a130002291c08b8015007e0c945108131004e0ba46dd80f9138e000c0058db50bc600b434f894b04c2077202ec03f064a288409880f703f627bc1748dbb01f2271c06c805d1b69045e06280c3052a284a042c001148e1a8c04280b9818a02e40f78a1312d2280c06ac229052e0822042c0270002291c00a8325144204c4334803914060c945108519010a0c144f782e90ead021607b85fd0a3617a46138300802b0ee41e483bd04022922000c001138e03741928a21002a0b7419a813101f21a043688318802b0c9400089c701ba2884098801501f21a043688335063101c61b78a3880db01c405e8088802b00044e3832514420cd409880f7004e17bc2fd85fd0bea146428d851f0a3a17a417482e713de28bc01881fb03e2365c00a81f3060a09ec5098069149a096c501894b017a00e46d7866f0cce045c1058a451b3a0212000c325144200044ee806d05ce0ddc517406d864a03dc2fe85e900da0c0406a829113de252c2cb858514260a04130879080db00044ee80d5129601b41928a21066a04c401385190a36147c1a18d9703e60c14526825b140610bc01c85e30f7a15743dd4343864a17f407b85e905fe00044ee83651471035600089dd01aa0c9407b85fd0bd2016c1808c3305fd01b605e837d1425016e3db87c1098a1ee2000c325144204c407b8001018202ec05a8a13129625a40fd802d04ea00f46af8db51302292c4d382a702ee34b2000c32514420cd409885190a3e28e402d82dd05d20b9c4f78a2f006207c400a81f3060a09ec030825b1406252c1a1808900da01bc639896901d637144d3828900010d0e33786710d4a0e2219ac5190a3608441128a4d07be15ba02dc325144204c419a81bb147205b40e083430cde1af402d832501ee17f42f483010f6e13143e0405b864a03dc28c851f03f6284c1ce81f3060a096c02d8a03056e0a241458cc312d10e7619280f7144204c401385fd0a32147c2f482ff073a0c5423a86cf01b2000c00380db0cd21bec4d3820b12962934044825b18ad0e7628c851b0a3e309c5018307134e03ac08d80651cf90d0e19286e914410cd61928a210d321a6c35f833513de0e2416e834287130c9451080f703f6284c1108131004e146428d851f0a3a365c0f9830503e2293412d8a0300d2045c15b8a4505160ecc20f896886870c9451080f7066a27bc0fd8a1304421ba434c43358d321b34098821d05d20c62192c36b1471017602e819702350c4614d8dc485770bac07c41ef948e146428f80c5017202fc50989691296064469b81ef145e27bc12d8212854f119428d851d08d211b45248e5f14890a8601c82190bc50a561be89dc85230db451c420b87720f1c1e0820188fe29120fdc5fd0bd209bc17f8d4683df01d46b7400180020c1c10b8316832301d40494001860e085c01c85ef0bfa17d428d85e90d921b3c341866301520804000800b022a0444232817702ea05bc5258969138e357c52380c30cd20ee41ce8389148902a610b830703f5015e05a80c112c1014e4cd80e312fd00163ec805706ea0012007c51b0a3e08a41054005801e064402b805308c216342cb851b0a3e1474054835f0686287c1558a11052a082c61380a500d227b41d98377005228ec4ec83c1026a0304002825b1b460a42054c5970b1a064402b80a9001e064402b805308c20a841538a1f14220a544f68c6b00520ddc4ec813501820aec66e835703dd0aee28c851b114e22943bb82ba854f015c0c882a106b60a9c0f7c5970b1a064465e805708c217f42f483590602187c09d81ef0fd22f9418842a780ae003c1ab87c2854316342cb851b184e0d9c15342918a360d7c1a18a111292309c13089ec801f015c1b3800f029e0a440c885970bfa146428d8295068a1f8c44488d8801f165c2c68191197a118428d800f06be0a9c15589c5184e04ec4c2400f85ba165c2c68191197a015c230800f183602a40f7c13b138a0a840f7413b805e147c28e807d01ca008a007c29105ba165c2c68191197a015c23085190a36147c09d800f00ca017402f820b03e20a9c4bb8db5121a0cd4192853c827716342cb80a986ce0aaa007c29105ba165c2c68191197a015c23085fb0bfa02a4007813b024203d41f88985066a14f642788d1021e267c4cb82e912e90fc62f7858d0b2e17f42fa85190a36147c2f48c271b2e07c41538069066a0e243f1884f11a2043c1ea40a98a36046c0548031184e31cc03e81ee815326144bb83351cb9003e6a782dd0b1a165c28c851b0a3e003c00b80a900c2082c0f883f1054e25dc19a8358827706442c685970a360c94613813b054d0c9602b8461130a25dc19a8bef02d10a460c8805705220d9c14a43119c261e3214ac58d0b2e0a9c0398a4285230c9402b82dd06b2096c0c8805308c216342cb851b0a3e14741b38377143e0a9c50889d906220c4c1058c27018201a4032898513da0adc07f8c1b020600a435e89c5134a0364343811702de044c51d84650769064602987b482770d9c02b40738a36147c116820a80af014c41b8057145a17f429e8461143a0a442fe85e9052a268c0398bc505fe187c071816d0322068c63989d712ca01b409a80b50137150c04d407380e60a544d18461143a221c44d835f0c3e) (q (ReplayFast.packedGroup 6 0x26ec028840d0846107c50d8a150a06129c23684ed0225014606080c3142e0004019845d14320f74231897f01ee015c01e8d81004e146c28e8d4f0766014450a85fb0b2a12ec4dd81090bde131c28184a708da124c4854033818203dc02b80c3142e009c019805382da05dc6a78423143500ce013803d005a01d463980d90f0a00cc028ca1b034e2842019c503037a1a543418d9b08ca11b40018a14804f00f4016807518e6014c4cd80a91b2a26ec50d8173004e00cc03d867b0d2e06f2019c03d005a01d4639805308c60002013c99b1b2a140c50d400b939625cc6af8a5e8003000473c800100e2002c01380010bfa146428f85e907fa00cc06180c101c6295c50b80751a6e024c4f98a3300e601444c5830308be0bac3db405187fa03542ca85fb0a32146c00384bb1aea293c0ca4033804e00041fe8d990a32146c01983cd020e2c146ba80590276297452c8a551322117c401805101b60e7c054843913961bbc33e807a80a3117c24c86f501b201444e54195906a200c26188188277009c00083fd1b32146428d8d42820f04ec083831f032901b601f806c832b00cc05f413b8eb6000208bc1c119420ada07bc0c10176250a071c0c312d903762c685951a9a029c0d3842681b729746db8a54804f0004013803301ed02fe2f485ef0c7900ce0398000804f036c00085190a3a256c6ee807113ca03744e6821f005200f4019851b0a3e27841e580bf1cf2278c08b89d11b4a04ec06281950d4237044ca80e318e601d4744822b139e009c69c4195818a1bbc73c89e30a1610f208bce79018f17bc2f483790c7902fe4f289e1079625e4063893d017e045c0ca81310266275472989e2832b03744e680d5139e00e44f2821f0052178c33681951bae26ca0cac0cb0622276208bc0c701ba165c2c28da51d120a043d040c792f2031c0998194818f00f428e851f006601d401180d912f227844f280dd139a14640ee80c513a203544e781cb018e0a240d280f90cf2198c20e8116834b0de46c140c7807a147428f803300ea008c06385fb0bfa353405381a501ea37144ec41a58b1a165428d81a5023237a20eec9e501ba273410f802913c20f2c0ee86690df239e44bc83cb13c6142c22f849c83bb146401d8116832b39e44f1413b8bde17a424a863c81bb03742f785e91cf218f206ec07104620bcc06e89e312f2279422f8a0881bb00f401985950b0a0f640a58e7b080d036e00080db01ba000428e85191bba03de73c85ef0bd2065206ec51b081a31344ef840f01ed036e00080dd01b6146408bcd7513bd036e0008071012a000406d85950b1a02542158001022e04ec00083db0367146428d856e827702542c68597046e08b450a8a0505520a2c3d44117812a16342ca85190a36036c2158a550fe61fc42ad87f481b716342ca851b189a10b439984f50b0a359c06d40dd8002037407b807106de28f208ac5190a361d0207bc07113c1037621985950736163404a842b0fee1fac26287ee81b71d6c0e340cf91c623b205cca5b0172119c23489a88173294423689ac815300fc0758050810b033c0e340738a3214746ee407187ae2c12005c5950b0a101a000cc95001600044c385950bf6146c25d800712d200d403889dd016a02142868a491b2619d431b863b148a269c5268a21025201cc1e082250152360402087630a7e280a054c94b004a327a042c07113ba00044c38c950bf6165425d800712d200bc28f851d0ec230443c381751b56269a039c001130e05bc0ba89c7000e25a2036c0e318e50176095830701520c5c35686ce804f0b7460d400b8b2a16142048a4b0016271c25385950bf612d40008987005e17bc2c2851b0a3e1474013803d00ea008c20080e3134e0a9c405849307a23672013c00b138e00044c385ef0b1a16542fd896900ba1034216843101a6000c2328dab134e009c24689e9028a071c4ee405d8002261c6d5800b138e292c4b4817f094e16542fd84b50bde146c28e89a7054e009c42f88590a0212342498a4707ba0eca013c00b03660dbc0d5400b8b2a17ec25a8a4b0002261c2f7858d000e002c4a58d81007e010c6f189a708620a9c26e8778802b16542c28408801716542c280870811001e01e813a8007146c28e8cd4800300041928a2101ee088410e8a1303f627ba000c001148e0c9451081310006269c06d800b1296005407c867f000e1a8c05c4015864a288428c851f05ba0ba417389ef145e09ec0f9400b8006269c06d80370002291c1928a210262146428f80bf000e03e416e82e913de365c0f983c304b60232003c0db006e291c1928a210262009c28d851d0cf219fc341866907720f0c1de8a45076a119408a830700e6280a001c001148e0c945108131004e00fc00a80850cfe045c0018969006a178c34f800713de0ba46dd80f9138e036400581dd00a2252c13082911425014628f851d005a39ca003c001148e045c0138015064a2884098800312d200d42f1866d010a19fc01f80f70b1a165c28c851f0a3a00c40fd8a1300a20b7407c80d9000e037401189c700ee252c044825b18ae31245268a030552174414587b080a30c9407b81fb142600d45108131004e146428f83051b2e07cc5018a4d04b60142001c001148e045c042867f002a00fc1928a210262009c28c851f00ba284c00189ef006236d44e380dd01f2) (ReplayFast.packedGroup 6 0x9c001894f126a014c06a89551282002c4a683810a7e002449c8007127603840b7800d074a0fe46cd400d80162534236846b12a625442118e76800f0004005894d0702001c6af893712a605dc2368de10e1d002605d8003004e253c0298955016a24d406a89410016253429f800d007a36d4004400d8002146428d8031001a1dea004c0030176009c05a893501aa25044a7805312aa002c4a6853f007a00042f785fb0a32146c49d8009005e04e44a4829b034636143a5848912a632d40b9822f10d20036291893e801302ec001893b004e02d449a894f016200341378009000602ec01380b5126a253c00b89490002014c4aa893f0a4624dc2fe85190bd20a6c0d1874b1962254c4a2830102e60ba4424400d927617f42f48009002e252414d81a30e9632c44a981fb05fa26040b98780801301cc4a44003804e030c058800301c6064401e807501aa28cc503800d001e00240398a3c801f147c28c8d3713e636044c5821304b60342004c0c30006009c000851f0a3234dc4f980090a462964071803d005a01d463980b10bf617f407a8a3d046e01d401685ef0bf6146c28e829b014e03740d38ddb186a0514246400d8186000c28f80270a3234dc4f980e301aa281c0e5803d005a01d463980d90322011c02480b10d3a1a8c33f800d1356105c1838a3d06d22892006ca33005a0032004c0c30006002451e400d80da0aec4c54009804e0da400180c3004e038c06a8a07032228cc28f85191a6e27cc02380490bfa146c2f48a2505fa0b9445182930d3e1b2c18a81f9147a0a6c44240038006009c02980c6800702d4004800312d60004013805312e6147c28c8d3712ba148c01680b10a360f740068957001e257c29f877d02d6258c18388ba801b0f7400080b50012000c4b58381004e014c4b9851f0a3234dc4ae8523005a02c401f813f00d608a44af853f001a1b8c1c8400d809601243538564800700040138053016a00244b9851f0a3234dc4ae85230162000c1e88071083625c402180010a322fbc281800d015211fc4ac896f094e117447d400d805a17bc2fd851912ae12340b58963001e257c18388b680130024005c41f00e10026013800904ea000401e8d810bf6357c054814f005a01d463980d901aa014c28f85191a6e02d402385ef0a36124c006840d001600cc4ba898f12f625f44c485230a7e11b44894033808e012c000846301f619e433f86e50dc20e4c000838d1cfe0e8c743400b936227e40058991146e29540bb846d05d634b2006c02700ea02c405582bd01a1002601e802d00ea31cc01380d500a6147c28c8d37008a02c42fe803300a202ac144829b0e42015c038800d001227b2006c0d9000216542fd851b1326265c4cc89a907aa072c1c0841d0fc612ec00686a880e3146c28e82ac8013000402b852300ea01440138ca5007a00b463980d50bde17ec2fe85190a3617a40368d95023212f400180050012263c4be80711311002603a8ca50bde00142fe85e90bf612f4000852302da00f40168c7301b2035428c851b00120bac0c88a3513fe28c4038c8e70a7e2472004c0470092146407c86790cfe1a3c351829303be26e4505800911ce055202bc02700ea02c402880ab0536014c5214051806601d40138053016201444d880731485014628f80270a3234dc0298075007a00b463980d900661034211841f00a202c4038817300ad01c64c980731389015e28f80270a3234dc0298075007a00b463980d900661034211841f00a217f42f485ef0bf612f406a80b1000201c40398057000a01ec29189ec80f7146443084cd10c501ce0d1829b014d01c600085190a36265c1ea8523094e247202bc51f004e146469b805300ea00f40168c7301b200cc2068423083e01442fe85e90bde17ec25e80d5036a011c000838d0b2e06b41a2800500da015c4c48a0513e239fc03986a30cfe03e46dd82eb00e101ce14982eb05d201c651883711445015e01e802d00ea31cc06c802701aa147c28c8d37008a011c0258001071a0e0402b897d1d0e01c433c86e50e860e82038c0d50a3e146469b89e7007a00b403a8c7301b203e46dd82eb13fa0dc44ff405780020e0428d853f07461f8c37389ed001b000401585190a36072c291800d02a62472028c5fd0bd217bc2fd84bd004e035402280b1000200ac2cb85190a36282c4fb89c9135e294c52f81cb00a20e04291853f074621a448e86e7034600341a2815311ad014e1ef811480a305b4053829b148100ce019816d02de05dc6a78423139100ce0138075007a00b463980d901aa011c02580b100020144055840d0846107c0298a0b140a0e0423680330225014e2fd85fd021203d406c8027008e02c40298d9b022202e41838de5046a28a42368a2280a7009c02586890d061b7c34a805314a6140c0de4053821200041c083a1074611b405c8a5f07ba0452028c02700ea00f40168c730bf617f408480f50536014406c802701aa00f40238d9b022211940018a01060e28ec50f8db3046a050c65a8a3e80a3009c14d8289007a035428f85191a6e0124345866b00a2280428f85191a6e00b402480b1060e27b450f81cb046a317c0a181fd00d6290c1e8853f1475014633589ed1bce2802019c6890dbe0e82013c0c100ae03dc0618a17004e014c01e802d00ea31cc06c8047000200cc231897f1b02))))) (q (q (q (ReplayFast.packedGroup 6 0xa0a2c4cb4d0ba22d8a1e9c58919f1049e2c18e26818b031409343b787a60eda333c5b1080d198e28a8517125519862db88f68cbf10bc3004659827e3742321c5a31aaa17de3038e7485ef35dc17b85f68a87078c011403b8076150a093c12715aa04ac57046278136189a2dfc51d198d00d601b80348af305e45474039806e00e22bac5d11511086e0608574822f16fc57240b7816e15d207dc0c1022d03160978578816f031405b409b8446086c11085e3171d0226037817515e6026c34b82b31b21009603780250cce03ec33782b30111189e2f185c08bef147c30045e3842235c410b45c1843a08945c545bf95be174457544a7969617445af40fd85ce03f207dc0fb0ce61a1201cc03b00722c6a01ac039006a2a4a18dc4370cd10c5e59e817b163d04c618b8cbe824f04c40978127162100f601e84a683cf079c18d82fa85230a4460a40bb81762aa40598a6a8aff05d40bb8ac08af304d40948ad68aeb350462d8abc8ae314345d745398a722a1a0c0caa9161e06045aa40bb817602d453245658b6e390c22787228a4b316430185248a97088407e4133825e04ca07ec13101fa0c6215bcd0d056d02de05b8ab0834f143c2868bda808301040d34543806a2a720e6c55b108502f605b80bd14c104f609e8dd0834f0c5401181cd034d14fe0bc817515b904ce0998127162d14f6094813715b514e60ba8ad8837704d40b681bb1a161a6229bc1991921148e260881e89eb16bc264c60f0a6d0bc626984c9103d086630882f10c01085e10b8219044608545ce4219842e2e6410c8ba6842f085c112822117350bae17382eb171913b609a8c5289d72e945dd85d1177d137622386190755136616c81ee88fb35b41ae847c875b0d6c66d81cf1ada0eb2253cb0b166e05d4552403d807a05c40b78a9a808f0114023816f02e62a82022c4a7008e0112253caa31612060459c449d899a202a013c2d10fce0b443ef82d1004d126626087cc892b0a146344493848e14642d7859c81c317f407044918b6e121a244c5ab15a1121e120834d16d511fe6818c8888eb0394694447187be110a237c63f0cb111b62e58dfe808f05c4023446980ca38da217c019085d119e5588b4705162d42230c80d09be2052227c61b0c2e186445841c383860532224c7df02a2205221ec3e50b9210aa217c01705b510b6020822d00d5012653d804904be099453b4049809229ca213c2cf04821ca2211c237156e0984533405d97462eec5cb805d166900a60158029004a29ba184c61b0611107e26c84d511d5107627584db09ae134c42840cf89ba033a0d5c1ab0e9202aa0e5cb0d02ea2a9a034c06900ca128a067c0cf11de246a02ec1cb00b9105e303834b1c450fe626d8e6687e32e445d882e915e90e861f983a0865b0cb464343ed85ea184403282311a4606921edc55b0b510f562e08852847308cc11c811480970b3402543cd849212421e5c3db070a0e621e3c5190c1e18021e2c5af078907160878c8c8147028c0e281b087870acc70043b981ae35f46678442876b0f9c1c541578b4e055a1d9c07702c90eb616c8290875713a40878c8507450e960738dfc874713a461041578c0614a2039c07302ad0e860398660873f01cc313439d80e62c9a1cac07307290e4e0398d62872301cc71d438980e630421c0c0731a790dc60398c0a84a701cc129436580e60eb21a1c0730a710cd60398c7a864b01cc6ae431780e61a4a18ac07317f10c460398bd6860f01cc472425780e6095a181c0730dad0c060398d5885ff01cc36342fd80e61c02179c07318f10bb60398cd8858301cc64142bb80e6113a156c07305810a9e0398caa854301cc39d429b80e62f7a14ac0730e550a4e0398be0852301cc1f6428580e631da13dc0730ae909be0398c34804701cc011406b80e601aa133c6490c8e05a2115c1f9045508de131825f14c508d6141824d04960592115c5bf0e2a31b2114c5150c160b2c39742138bf617c42fb85eb1c61082e35b8e748413135423842018c86112202ec21700b907f630c857883df17fc64b41df9c1e20f20eec5f7005d073e3248ce683670f7c0d941c18c2233c20dfc6110e0906f630882fc834f184418141a58c220bfa0c5c18b1ac906562d08df483230204396418f8b220eaa0bec0211bf105ae3088d5682ab191c6ec4153869e1f0a0a1c0731c3a2f9209dc3e9028d04e63b084c50eb904862858b78823303ac6a88cc2822b18441804113827a046c09084870a5d04460398c22820f16842d188bc81f7009405985de81170094333866f011503e605285cd06c2332a07bc62d0c6a03ca017c145005d004603e801081eb0af468a82a518a232ba071c5a5047e0acc13340e180e617e437f8c9881bb01cc2f985ff1bc638d401140db84fa0a0c0e781f081b30dac67240d59b1e1022063c5830b260a1205cc2b3123d029e30582ec81270d2c03dc2450afd01d6165804a80e71dac3ac84c50ebd01c63a886eb1c8501b630d857080af16dc2ea405189de06fc5f8403380661022025c515197501261318b88808f05fc0bd8b18808b2ad40be8a90807b2cdc6938b1480670f942214031873e11ba017cd350c22348a016c7df0fce009e26287da801f0f74251400d831e2052005c5850b2a00041c68400801305040e3400780020e3400a4003809602c400080bb016a) (ReplayFast.packedGroup 6 0x324427e825f087e31a471682a101ca053212fc42109f90606323818102420db425981a109fa097c2d783e706c6058c0b08dc303c60e521f3c5cd0925097e0c0825e8783119c2b8850d17420a2c56943918eca20b43d8880f0f1215740fc810f08762c7212fc121096616c4200838d0c8e0684333852d09fa1484258836d1aea10f42158caf0242068434181c3011607641578121098e3a342658e670ea21d3c38886f1089e07142d184c504be2002157c805098a20e211ac50b16a5070e31886290c0106663df883906961f920c0c18106da06841ce824903320fa42d884b519c20a0c13f86af1b42034c11983df038601aa0c0c1810b5e0db430780b3055e03946d0823507fa33b2157c3e90b5e191c0758def096a115411a83fd00ee150c67540eb89fa108421f8441032201ac075814c83030db42d883e9055e12c422a86af046a0f7c0c083bb0cfa370c2e48890855f191c2d883e9096a13f421083910a420d8a0e2c807102207143eb42659d1a01c60388e6684bf156c29486031069093e227864e84132424496886f122e237c46285150c12082210ec50d166508164368915038a24120e6c24f040a0aba0d3c6970a1614345b7408b834e2dec2858b7e809b00dc0268a6d16862d5c557821d011501be2bf8680804b159415c87530cba1d44375868b00de097c01281cc84c709941b182630afe0f04331851307ce140c26287091205140e468849711990f9e3ce8845187221f443f860304110f062db83c1181a233c24b88c8878316dc2b28c0d1c29099632983e70781098e41981cb0b7a303446d84c51195097e12f8a7504ca2e1a12fc26304be29c227fc4ff0a062dc2329c8af092e22d2289c909092e245a1f3c4c510ee311445543c19166125c45642b9889e194a11bc6050c06181c44f408996c214345e0406f806e144c5658bc717662ea45958a7907820f9c09a808917d900960db86a3004a043c0ba8abf0d4208dc4394025964229a454f802504c601bc15c46a38faa16dc2eb802502ea1a8411b8870804b088c01b8a691662009454f46a195720b9456246518fce20443fb87a30ca21f0234fc4c50d3b39bc3ca469b87ae0f441c54699837a179c2ff83a109751a5e5e9850f16e11a562db86d309591a4e0af829280971914025468996e614345ea44b7897612dc1f784fc8a03382c0de41218a0204821b8c68906e11a1e343850d0a1e2f2a268c2490045107e20f841d10ba134442a468f8a1a2b3c0ba8b2e82431a3c0908b7c8a0313fc281850116ed1a3e286850f17b11a360f082f48d1313fc2818b648d0f2d942858b6286e32d9c2868bce86c30d841b840738b2e17f40398c708cf72a941458b3a8cef22e4491847f111d0cc62d583308ceb235423b88d286630904198431791fa0c5c492440398ba100a270c4e1169d1706303889c8b4f235444782e3117114f62b384f4804f14f40138579862e201229ec02710710c5e26288248397249c49984c5120d009e1ba802682ff05fc5574047862e2aea022c047008a072c0bb85788a4b1e2c26d883c89c703ac69444cf889a300219bc3371052138c40a4337899e136c40f4027804e189c64a8bef066d082e2db820a833714dc0cd447b95322aaa0eaccf503a9011e0a7804688ef169c292441f89b6107a1e1c5a507850fae2d18e4887cf08842e041e786ae079a042c141010904be097853c83d30f9c6f84119832e04620eec5f103b902ce2b681e8811702cc045428d8b760a32129c64704a50c1e3248306866f178c312863306ee3254323844d06ce132c1f58d4f066e00f423d8c4a87d7178c31280270c66127c64a844d0c8e19d41f5868e804f127c013847307761a32013c02708e72fbc64a4027893e1a241dd8203192a385c23b86470c4a113460084c7093e178c31b83670c6611cc07986870c4a113460080271d19132e3c58e6d0f0d009e2db8165029e0d1c33d84cb085e009c3c78c050ced0cde30080f3066d1a3e079868702c91a3673c80148d17144c5fd8e668d13033473b45e39b9a325204dc5e301351a1e3248d0e811b29b4026808c89c329b41308b4289970a9466b8c3f18aa314410d80211b95129e25384cb0ff213343f644cb8996135c40f44a790521fbc2708814828f0f940a3449d97022d542e88b7888c3129c5ac4093904e168c04942f188c220a4178881288c31184178849c8d0b2bbc58385d116050b6e5d58bd10ba22f32107c78b0f061dfc622878c83ab089c10782d3037907460e882db03aa09fa341c33906c50f161598192804b0f0401241e983d20f12340c5b7089e19c634685d68aff16842d2879c812720a43d788270fbe024c3dc41938ce21e720c0c07702d2064c0b240bd8afe060205dc0bd017519fe60c8e768aff15fc54a8b22839b0734420467d80ee0ecc6f681668cf70d5c5fe467985ae008a19bc077066e059233acc010816386422983d919d102f606080bc8b0716c4141421b8b061b6a05bc21b016d040e0818dc9002e30a400a46738f061e143c586c10efd19c62ad879e8c4f39e474243eb8816006c1f58afc8b1316245b44385862a069202cc05900aa128a01dc5fd1c7900de01b803a843f0f641c28dca8137189c04d8b83043e2e9a337c7b9104e0d2c3ef455f8ac2157c415466d811e02440a3466b826a313a13cc26d04f21672334c5850b2e)) (q (ReplayFast.packedGroup 6 0xd343d04079803a0094044831f07d212ec2f885ff0c8e0bd41f684530bd612e40d28d2300ce017c61b8443084201e431e81ff0812029612c85ad1892155a044c01d07d212e426384bb08a617c42f580250526191c052808907ee0c8c29a82af08660dac31c81a9019a368c1438111031e333c2a8866101823a32052c3e9097617c42f5863d0ab212e42638433055e027c132407980f230a201bc64707d212ec25c85eb0be2348c033805f088616c42108294804b009401b8025003a029471283e9180216c4200829508a61abc6ee81ff1c9a32bc15e85ce814b009400e84b70d5e048425782930ae616c4200829503fe32bc1b681a6804b0074149843307d212ec25c84450be2115426380a5004a38942d882950b2616cc05d827f024e0ff4069831f0c72132461b83050aaa0abc06087e9107a204c3e187d90cc6168c11b862108dd030612787510e9a1bac32d80c10fc220bc2fb87ba81831684721855b0fc620d435587bc81770da406b82bd031e353471781a8814b0fa425d80251c4a16c414a86af07be35f41dd8126804b0fa425c825f0b620a5200ec025003a00de1b581a6804b007401b80248113110421f8110806f1a4c0b0816307d20dac6b6802308a637bc34d84fd08820442012c01d004a0dac0444025803a00dc18f84b1098e053c323802509e6029474686510daa00b2052cd3f0d3e194201bc01d07d200dc04e84b50bfe036204ec69301170fa412f8c68809b068427e4037803a0dac01b804d01ea067c044404d803a0dac01b815d06463744323804d073a06c41248c930b621062044c4ff0d11013600e836b006e056432384b10b620c7c1bc862d0c6a07443004037863e191c27f86890962009607b862d0c6a197c0b2401d803a069c00e81210962131c083864706da068429b802502c605841ad83390386022c0248037029e153402685d105661e943cb87930efe2e14087821c809b0d0c0264037803a0db40248647024212c401283390386022c1ad81070a6e068427e840d098e053c2a68037037e0134159806f8f2a13143d1404d8f4220e441d8dc70f7d00de11186150c460f1401b40498ae208d45a840378faa1d9c3d08789107220ec4078833047e371c5c281f90cae1efc06081b703aa0e42012c107003a04840d084c70d0e053c69f820f004a1f943d088050d8220e2012c0490c32186c3e5401d820e0fa400e837f004a00dc6f7839d096a1abc6be8c47014a17340e68846806f1a4c1bf80d7056237ec1f484330c8e131c2588c3709e611c4221818f1c16019c1eb8d1905fa0224157806f1a7d009600e837f07d2041c3238c91004a12d42ff84550d5e0c0c6be8c47029a17346188da102ca38b40de8033803216b462b4025803a041c01984fd083612c401b816302c20eb46b68024806f007408384fd0836357c648814f098e0224107868f162a2db45b8846b10221f741a68796806713f420d825f1abe12c42638c9106fe035c1588dfb0866053c3238c47058e11a4705822f1a3206f407f80c5006e058c0b08d6d004607a426382af009a01bc347878c803b041c1f48433029e00741ae81a106be0dc425a86af0ab234fc04e80330ace159404fc5a30b4a1e8a04ecd3f006615fc03884d310221f743d684890f2d00ce3ea87b105c61f9200ec01d020e37ec1f4814f006637bc25a84550d5e159c2b68ddb013a0d6c0b2801900fa0a4420f8036813b0fa425a85ff1bde0d8c106816306760c440eb852b0a621022019c01d020e053c26384fd083631fc019835b006f19cc746844f006e0ae2024c3f9006f1d3c37881c5098a1a7436a87da8067097c1f483630b5a0a9a014c83d02a61e9200ec36d0039009601183fb076900761f48433020e053c019835b003a0dc425a85ff08aa1abc0b285590032315c0de809c803b041c219803306b6131c12f80490afe13f4206841b1abe12c41448647003a162c1fd83ff0552110421f8c49005200942ac81c300e20b243d2820910120cac3f44025817614dc0a78e0b0a0234646d080c5029a01ac1088e8d009215fc01b86810aca00942af819304c6177c2118243013d0076083803304be13f4258864703222cb400e80f101ca074c0e181a503e608ec075404983961f54381861b0e9e1bc410284c5100900ce1f48433020e0d8c3418049038206f40ec8181096a1abc1e583bf0ab20f7c02f83970066167c157854d04ca16ec29285d30e4e1b746f987a68303041c0c0404986c60cec0b186830a6e0fa42198107030237bc25a83110d5e36842ac83df03ea05340eb8c3b045a10b410680d3019a152421882a7083e167c02482650f4106061b181610d0610cc32384c70962097c27e81910836167c68c854d055e3a3403783c50ac9027604e81990afe060426d8672830302740388198820f060408381a684db1844280863d111a38f2083c18106fe0af4083860f04da0ee42798d45072a0e742ff8567184a0f32136cc9104da0e5418183e9029a12d46d085ff17b90e563578cde84db191c2598394820f06041bf864707d216c408384b50d5e0f2c1ef8d7d0e8210241368b74820f06041bf85b107d210cc15e82c50562053c3238395183e13cc22183d7081209b42ce85b307ce00b40838e4b1011041e21587510dd6175c2bb8c0d020d10ae6438e590f950f9e01687d510760b8c3d843958b62) (q (ReplayFast.packedGroup 6 0x15542a0401f801e0d741af8092802f003c1ae803f0392047c6b981a30cca007c00b80ef01da0d9c1c2862b0c6619bc25e80cf0151003e31b8039018206346fb805d07ba035c08883e5001e04fc0a281b11c5210942348375007601cc634403b81262ffc17d85f90075003e007805d8c7606346fb805d0726325202ec039018206346fb805d027e05140d68e2908d20dd40498bff05f618bc2fc80f105a609cc13582ed020d017601c818d00ba06b408f80ef1a92325202ec039018206346fb8659195a38a4051806909460efc16383d900ba024c5ff83850bfe04c202ec27504ee386a01cc0c100ba18ec01c405d87ba35ea01cc0c1031a00e40d681af027e047c065807f002e03b41a280ab057a02ea01cc0c1031a19640d88e51057a0a5c15f829d05120dd43158553076e00e406880cf017635b466e81ed01ee01745c98b67176a2f2406183bd09d90346060818d0cb2394415e8df7072602ea060c6370c7630640608e77192a0f740c68df70726128c09f81ad1c52053c066c8290f5e031e3e782e30fbd030664a818d06fe18cc31580c102ba031c03383e9027612d41f48453043e0e646198533080d031e0c68df702ba01a403583d9027503060c68df70c8e06b409f80c081532f3416d8bc901522b32060c535023e147c2ca801704f502a620788f0814b04bc0998ae6813b0c0425d40818cd2086413e4079846207b2036c0671aa500ce24982471b0d00962bd8b40803b14fc5454011992a00442cb85950b0a16340aa851d0a3e2f941c484fd00020e3400e8e851bf6005200ecbe500020e342f485850bde165c2fe8e85002a024421f80a91b0204445ff80250c7a0db46cb827e802332540088033003a1a4c0684033802200cc1498c9480670044019801d00da325466e82d10d26058c0b08def07d2095c01184b51d1a1eac19e85f103b2089c0f081e500f20efc033805f073230a4661840b0436110c218882705f220842ac8df30e162f8c3818e670fa901e61b581c080db32540088033003a1a4c1f484b51b42030474680f7088a084c2d88c430b6620343e787ff0996186408783ab08be2b72020c04110510046008803300c7358464a4011992a007400880ba8083203427287ee802300440ac815d00660e746f7806305a62ba40f080411c0e06f2031c03300220e74124801d07d216c425a81550bfe018c0f183cd1c9a09fc14c8c2480c719bc6d080c100da018c05288f91202139447040638cde0fa425a80c11bde0e346ee83990d5e018c09e836b1c3e276c74688e91042362423b406d8db2024a008c033029e0074008807900da02741f784b50bfe11545ff811d0116059403e808108f620fc42b86c1109901b600e814f00da00460198def00f20c7c06680d50c5e2f740f585670ad60c542cd827d018e199c0088d7a81ab37bc1f485b101aa199a03cc01d00f20346414880d09d21e1a03cc01d0066053c3378da100f22f3c22f8afa818b088407d40c1979e36844328afa813b1074488886709ce23d2019c033192900de413880d0fbe1f3c41288151042112c30c82cf1cae14543018ccc806700cc00e8293017600cc1498647003a3a3460085ff0be21154229809d063e1a345ee8bff0d5e008c1e58037011e102a04ec66f104e1ffc3e788250c0a3272019c09d00661a4c64a4033813a066c01984c7003a13e42588827018a20343c387cf021e03045948cdd01d5031600e809d098e00cc27c84b1104e0d6c060c829101a1e6c41287cf0a9a1864159823f1b8e195c3dc81f9037e188c41140bb904e20a43cd87df104a12443e7409d8066053c263801d00db209c74680c10c0a1e6c3ef806d0f9d022e41384510f35020644088d5048223544948925117216dc606403380663254259808b013a00cc32384b30b62199c20483d701760a846bd831d09e610845568e2d010203941c240bb8c8e09f409381eb0732007c18f819106fd0276019801d192a3a342598667013a1ffc263866f0189022e349808b0ccd00ce64a80bb006603441cb80ff05a2341c5ff410790521f3c6a187af08fe208a07fc0cd0342036618f837e806702ec32384b10966131c00e80ff0d26058466e81bf0496184c27e861500663a343d585b11bda2dd433681d90b660e3432780d90ea21c440ab882081b3036449440ff8176191c6e984b1096601dc0a784c7003a3a3406684f30342330407a831f06fe0ac4138827904da179c0de85cf0ab2159c2d38655062a151c0be8751071a1bac07f86d50ce903fe32585d5104903361d980f101ca2ffa05dc4c7003a033474680f7104e02ec3ff40f7904e03ae3dc834f0f35033632384c7003a0334349824b09fa3a342d88b75104e20343ff87b910461f3c30284470596342206cc925124619dc2ad8920819b00743378e8d029e131c03c80c5904e02ee05d88248127024c41240c191fe231c43d834d00f102ee302820a814b2be422e845f15ed01e647f88c70daa2402024c0490782143c2858ab305162d22019c42118d237ea00ec01d192900961bf814d0541007603c86870242009400e82930c8e02ec308831f0d3200cc71283e9180217fc2f884530d5e2ffc69183ed03fe019c2008e0307620292019c0bb0c22191c25b857309fa17fc2f884af0d5e2ffc69181ff00be1004019814681771a7c3f387c106921e8a044c7e51072) (ReplayFast.packedGroup 6 0x8f419941a18b86135c20940eb889a344c24784f101d5039e2d680e68333066440f419d90221fec262880c81fb179c2cc80fc8337204426287fa8333202425281de81cf0f94073416b88062d12047c08f02d5050e39a8d1a823f047c5ad8b590a0a2d72091c35b19ba0af407a809b006501a60918068827304e40a1413f827204fa07ec13901f9017e09c805e820304e408040f3827203ca035c13900d5017609c805c801704e4005419382721a4a0c8c13906c1004609c801081df04e4077418f82720e820c0c139073905fe09c838082fb04e4129417382720c520b5c13905fd059609c82ba82c304e4156415d82720a820adc1390535056609c8292824704e414240238272008a088c1390221047e08f8123177504762d2811c805f00bc0d241578b6e19c20aac5a11c8d054e2d68e18827304e43b7414b89f6320427c41478b7239120a2c44d0c8e18941e3414381e219e40b2413f8c220c5402a413d875e31fa07ec611049a03f402c838482771834589405f86b6017c618413387a20eea098c221044a175204ec09d090233da097c00d0f0d04b630f811b024f0b540d2403384fa049c1e98032824714445de411f8a12141c5dc411d847e0acc14641178fae20f440887f7045620d208ac0271cb5027604e8ca682270d4c6e141079962382a082c09d0245040e31280e4820311341d08c6e81f30b4c07c40ff8b56193207ec24d09a103ee40d880481f307840de40f38c4a0aec069400180021a32077c001092903b600083a481d7000408940e98002377a073c001039d00be000802e81cb000467f40e18002395206ec0011a21036e0008c3c81b3000429040d3800206fa062c00101e502fe0008d22813b0004297409b800214b203fc001085101a6000829e809f000402740598002039a02ac0010c01014e159828e805718bc0f5863905f5007600e8a80804b0094015817f166d00ae0b98179154900960128b72802b0fbc60482d701b9004e26f807e8017027439f40079c7205aa002c4d519f5000e09a80c48003025c00080530bfa001400181bd0a32147c69b80068007000c69a80128007014c00080050bfa07ec08a898100b50006002801300020e342fe8e85002a0f740698053000606940de81451971000e28c851f0006002c0f98da703e1002e000838d002a000c00981451d0a034c00285850bde165c2fa827f0205000e0098001071a3a1428c851f000607c403483dd002a11cc1dd400380020e3402985e9002618dc04d8005000625e44ea89d708c603f2001c00500a600041c685e9002618dc04d89810006000428c800b0f760e3c3db400b800200ac6c68757145619ac4f2400586ea004c013800b00b201a41a3858d0b2a17ec28d8c9517ca12d40a18367029e357c263802d000a30fc60286d50f65014e31d801380a6036406d80bf00020e342ca8585077e004c0328d8103661012029c05301b602fc2fe8055034a365c4c087b880ab036c1a380bf0ab217f428d800b086606cc11c8823104a1ee42da8643104d014e06d80bf001606cc1198055017e06cc1198053000214344c68a2713ea286423182e90a9501562fe811500aa362a06dc001071a16542c28409001603641b9863900020e342f785fb0bea14642f48dfb01b608c418f82f681b7165c2c289b681b32f9464a405580020e340ad40138026015408040d7824e09f41e98c6103e1020e04184b302cd033e6bc80ce81ab29f45d682611729029609780a48087122c02182c0819f091c067828081a3162423082e7022d029609980a5025a2b52067cd1518a20a92060c3c908721bdc060406b8942127c03540cd8ace1322065c2eb15da0b9457840c18792126a05dc5b101b502de6bf863c8063187401840ab9b42041422a8c0081530e6c04a84148147334c63f40938c1e15ac27a83d90c7901fe225869480e70d7463180f906ea0afc5f38c3080bf172c070405d82be0bcc19240418b96383201cc5cb0555006e2d282b3047e09a200bc1eb1c99003e2e48bf6801b00340078c03002d003e05d801706ae1d84007818d0021005e41288270036010400b8829101a186401c4041808202ea00dc01b029e209c3dc86070fbe19bc166804106621e6a020c827104a168c414880d104e1ee433786070c32209404985b70db201046ad40398b6e00e4710403f859a07f201dc55908fd00e630285c0802f30741ae833f01ed003e00b800f104e1ffc3028829101a18643b084c7104a16dc2d184c31ab620541a384f30cfe189c60086930bfe07745ff866e806f18841678730803f088415b4017904a005c00dc15f0019005e414880d0c32003c0d0814f098e06343ff88290b6e209c2d186051ab6022c00b82bd0199005e1a380d90cdd003e007836d0c6e003c1ae835f002e006c02c801f006e051408080e91ce100de0498bff066a243c41480bb05e218bc01b401f86ce003a00dc14f001e0d741af80cc802f003c1af818d0cfe005c032805f027e007c0d5801b00323754103862b0aaa20a440687ef0f5e208c11587ce803f19fc00b81450296003c0c6819d016e0d741af8367062e024c16e82fb044e085c02084eb0376127200bc63b001e0d741af818d002e007c690862b06ce02ec13e8127044e154c049862f0a81007e007835d01760efc00783670c560d7c00f81e705f618bc1138c19073e)))) (q (q (ReplayFast.packedGroup 6 0x1c602b8071056a0c6a076c5cb0c4611b42a9882f0ab20652007c2b30786382438381470ab220d40fb800f0fed037e018802d02023a341a680ff0e7a2f8c0018e231cb21f52018c101000600b401880df069a180c07b40df806220bc30488068063037c41c802d0202090441e85b7000639643a8874f0de21ad426985d9100e325424b8c17191a0e6c2d6810501da1fdc0188c7f106903b60a7802d0482389407684cb0a9a05ec732410f8976053c082cc0d0fad037e016810100060d343028e8d09a6037c3e4410180de000a07bc83101ee1f4207ac4c50f2902ce0018e230c0a32543ca80df098e136c0c084ca816312fc40340ab8af220e2052c5e10bba1c72046c5231079001e18f8373000d002e0ad825500160d141f983f501170b6401140078c8e18d431d837b064604a40708007006b03d400840078c6a04a4093862d09fa040c0038105085e040c09c84ce800f18e431d86350c5a0dac1bd8379024e04a427e844d0116040c323832301c20c846b68e33068205641838d7706ca008c0038be70202044405880a50996000c097840b1abe02cc01a885b0a1a02ac087808c825f000c1dd81a68253049c1bd863b09e20042093c37b0c76049c6e68010824f0c8c1bd86470c5a18d431d80e11232004208ecaff1602141c571410f844608545cf41058c8e114c2df4101874e022a07bc4d301bd008621b85610ba500662d487d08003008400c800081eb13bc70840ef888e182401b40ed87de17340be40eb8c2e0f6c664871e81bf36f45fa870281ab037c20840cb81962d5a01fc151007d034e1ad835301e9032e5618175164900be315863b005d031e6b680d6818b19ec59e40c3848e0a0c2c3803281830c14613862301a502fe1258582803b2a0429f8a7f02ee0072059c4cb196602ca022c4cb02d2011205ec2e700b502ce71f8b2e804b00940d784ca8157138428680d4809301242a6409b99521f4a04cc4c50005024e223803680a71444029408b8c8e03aa01bc645006d01762f5805c80ff1f143eb834d0f2501ee06583f080bf187c0938cee800305cc09f800102c901762f880be80a704dc06180c0808f04d409489a0801b14e457140078c4a034c6d0400380ba014c3ef8825104e20a42db80470a9a017c3e782cf190e186c19684870e9e1d4c1a3808b0d8a1a4415e807b001a2034097800709d2043c0a481a303120c2c0da84fd012a000c05e407b992a20a43e7861b00be014c3ef88250b6e30342be82cf190e1d3c413863f0b4608f4196808b00ba1d4437583470dfa20843018731088a011c2a682bd0c22040c5f7862505aa063c39b83f70766160a02fc7cf008e153441288290b6e017402987df104e121c3cd805f1882208202fc8251052014c3ef8c870e9a196c3a787510c360b3c0a785b7104e18fc28a860318b21cc41948445095216041f08814808f209441485b700ba014c3ef88270b460a2403d805f00fe2034730874f0d8a024c19387cf1946011c41140939052014c063407f80a61f7c414807f05c61f3a03fc05f00a6053c267844880bf014c3ef8827105201743c3812f0f9e0b8c312814f020215a440a405d904e1ee430380530cde1f7c4148e230f9d014e02e8625104a014c3e788270ffe3254302844d01a620a407b8c9c80bb04bc406882900a61e6c3e78825104e398c3a8874d0d6a196c5f487b906a233742a68e0900b9014e3e78649104a209c41485b70c3601fc67187b90c0e0b2c1a98ce5180e35b42f685f30bfe0b640a7805f00a6325460f817f09de132c263880d049e33f4105810f02921d3c0da86c500220c2c07682e715b1014e02f807f104e20944148ce30f72339416c83531ada181c3e7861b0c92168c07785cf057a03d4019809b001a014c64a405f80fe209c4148ce30f720d4c60387cf0596181c30d824b0c9218fc2d88b7500be1fbc2a68c890e9e1ffc64a80ab183e132c057809912ce0b7c22c873080ff024c311807f06b60d7412586490b622dd40598821105220942db87cf0c3631943a688270c7e1ee4114844506b615341ae84cb0fde026432d85f7068e181c3a887110c92168c3ff8c950156115c22c81590a521a0c05782e500aa18d454240b38b6219241258b750c46352c307853d18fe159c2c8854f192a0e0c1e783f701ca058c09c4093904e2094414807f0f720d6c2a6835d099616dc3e7861b18ca1d3432d85f7068e0b2c303874f0d8a1d4438b824b0c7e208c0fc847f1a4a0f546518309061a350c222839b101a0c3c08485af016618943868545012605740358091050501fe41488250b6e1f3c30d8c650ea21bac38888270b46184c1aa88210c0601fc0628d430baa149c15881d91859031670286110c92188c2e58deb018a03ba03fc829104a16dc3e7861b18ca1d4438b854d1a560176411862305a21844324831f030a00bc03f8c9501ca0042029c4f1089a017435d8191068e222a023c54d19121d4c348874d17e61d3c36287510d6a171430d816d0c46053c308846509d2043c029809502e202643f785c9023a1f7c1b184490bca191c1458105008e0df458a411d8c4638143cd811d1049014e087854d030e06d40d28e050f3608fc0298824834b15340b687df06c60b3c6628d3b06160d1c64541a3821e0e8c3a9869109d2062404a874f0d8a33742e687df090e1794606879b03ee) (ReplayFast.packedGroup 6 0xd423e402b801a00b403e804f19ca0dfc025800718e9008e006802d00460b4419c8d1d005500b615e8cb68057013c1bf8007064211d401f4023801a013c6728cdb06da00766d880be801b013c324800d06de0dac19c8c9502c6007401780f901e6004200ecc95001a0ce41b7836d009e192400e84b100560044312814509de008c03682030e7202ec099848e8047007464a800d06de013c3248339096200ac008814506da008c06085b1022500ae315863300a9008e006836f06da034c0248002803b3254006833901560dac1b7836d009e132c1258649017e34c400e8c91008e00b431280e50c62016c068802300061a1c173811e80471a140bc8a8d0aea2a0a006c09719ca0b640278d6d049611e4006800706f20c840b3807701ad0036027837f058a0b0c67285ed001a17cc31e8023049611e432480dd0bfe17cc0a6826f091e0042006c0230496013c23c84cb0c7635a40658ac9017a0032011cce505b217fc02780d30c92187c648811b008e32cc083803b090a35b41258479010600c4011838b1a6600aa018cd6d19a2058c27d814b1afe3184210803080770b64083811b192235b41258479099600ec170804d02c60cdc029404d85b2008c02683a9070e173c6308d7e80a732cc30f800300b604741738bb6803b007402d402d89c61134016404f86ae0d4c0134045831603a4019402d8b1e013a013c0ab192a011441e805b002e009c5f784cb0b6e00b400184db02d61e8c1fc874d17e61d443758017089a191c16687f7086a16c4267814f1856050c47983470a9a08f415e89db0506189441a83b302aa03c41e3882e808b005c64a844d005a016c1668607069630042d1802d029e1bca013c05b002e009c2788003011a0114029802c804f016c00b803706b206341a380570a9a009c001805900ba0f441ef8c1306e61aba02ec1210005016615e86d906be04841dd84430142033a02bc02d0e3631743a38755015617dc41e8c870fad014e26084170f99006600c8792809b0b6416b836509b1012e16b808a808f18cc04e40458162207201fcce3018d00f6324803c802b0b64312844d09de07bc6048307002900f61a9812280772d847158bc2806f178c00b8193192900c60d38002803b11ec54b82e7003900ae03d82fb00b5002e0af800a803f20443eb84dd100d005e00b819c80033a34265802d0002007c015879304821f5c3ea85a30b6e176a015c4cb000201fc00fc003005a005c0ce86251b7e007c3a6808917e616dc0378241069a109c40e844d031e043a00fc0031b7e1d345f986111b7a0cbc3d1879901660b4c07240018156005c0ce8003063e0d5c312825b1d1a16dc30882dd0996136c1fc87510ea61bac348802b05123104018803b02d200dc0008109025a06240c18125094202d431e855900ae39242e98053003e2cfa01dc02b057a005c0ce83570c4a184401d40318b4616844174001805600c415e8017033a0d5c3128611000200ee22680e5031e0b5401d8aad009900ee22684ba8003091c15e8017033a0d5c312800103ce2ffc2ff858301b2024427d806b0919000615e8017033a0d5c3128001010a050402e80808003005c0ce86250c2201641ab8001057a0c7c1bf803b054601a201dc04501b213ea018c2bd0512132c001831f06ae096c16e85870bf2191c1338d1717fe02140188037138226d402381b9003d00de001802d006e132a018c99d137a05bc4e9402b863e0d5c01585f917fe06f430f81e1006100ae18f835706c600b42a68245002e06740018e8d09960fe43a886eb0d6a189430880010062038430f805f013a019c032802b06fe18f42b782b10ab235ac2e380570b461fda018c54d002e06740018e8d005a132c26d86250c2200c422680e5031e0b247348142806300b42a6824506c6000c74684cb07f21d4435a816900620ac41be810b012a00f2018c16906c6153400b819d000600b4265831f06ae0dfc67982070062031401bcac702a213143fe403199e6189430880ad1b6203246b5827d00d6071c0f580b6802f3a3401880370fae00fc025882f188218bc00b803b0a99012e01b802d0fae20e4643874f100e1454077403f806e00b441c803100b600fc64a85b10fae321c3a782cf0c8a012c2a689db106a04ec403404b8c32119408b8807088e012c41780a3019900fe02d80370fae00b441c8c870e9e0b3c30c80310c8a00fc40384470276012c41a882f0b92352a01dc03b106900fe01b802d00621b642e684cb007e036c40e4037806e02643e44037806e00b420b805b063e00c41ab861901f616dc63385a30ea21d3c37580ed00e2023c40b87fd0a2a024a047c0711c46186463387510b6e0b3c32284c303fa12ac40083290b0101362d88ce1011e008a01bc02d082e016c18f803106ae18642bc85b718ce168c3a8874f0e9a1bac5f980ed000613141f4864708ca037c0388801029e145435c8097006e153422282bd01b212d4026837e81db18440f586fd0a7603f206fc4c500e2200428a8037088a12ea038c6030c0a2002018c101000600c406f8839013e01c43eb4005899600144034071907a00b441c8e590e9a2fcc5a28c0f059e1d3c3228071106a3404223880680e339643a886b50dd6003c2a6874f0de21b142db84d30c321db43b480ed03ee0c24186813102560c6436780710ab201041cd8c17100d)) (q (ReplayFast.packedGroup 5 0x17dc39e8be3001a32240018e591cd6066c2658dcd09310036005854d0b76016c00280070bee1d14375809f0f4a0acc2eb84330d62006c04386b31062054c0cc400b9d1a009c1ad85b704a2016c00280070bee1cf45f187450dd61bb4388809f001600342658e63190e1f2c00184db001e1f1c21a83eb028e15641588041015200e2007cd1f027a156400c400d800e016c00285f70e7a2f8c01380031cb2066c0c88c948017016c00285f70e7a2f8c01380031cb2066c00584cb032201cc2538ca9191e1f4a005c4db1b7e026a003c027107a000c003800b001a1f5c6478dbf099a132c0c8881c801b20f400380030b6e19043d1876d013e001402d87510e9e1c4437586c3001a20bc30581db0b5200841ed8beb0ac6156441a8d1f0fae1fdc165861b00ea051c05382ef056a0c4c22d80d4801b1d44375800b004e000c04f800d0ab2392407387f6801b183c013800b06b6001c0068d6d001e01e4241400f86b6396c250849f02c200b2006c3730229002e41e854d00161d4435a86eb001d002e64487d6800f20f400187a3000a016c4088e590ea21ac437580070a9a02e407183c3105e07642ac8482800f009c41e85b70006001c4088807092e007a003c35b099600dc1ba837718c6002c00187f7086a20f44088e590ea21bb440e84f707c6004c0d0814f012a0092002c347000e0034014802b1022000c72c874f0de21f5c0018811006e0012007c0030f46027c2a6800f0fad00360138347001a009c003834706ba008a006cc07006e0032003c347004e19243128015003a1534128835b193635b400380d3007a0af4019810d00fa067c0cb80a1185e0dfc021823100d5001e1a38027003a153464d814f06b60054001805b0052001c1a780f4800f16dc320809f00060d1c3d187f70fae135c21a861b191e055c3a682b104ba31f4003881d07c602942564007800e00b604b837e803b0054001834700b600c40148c951b9a132c26d8d1b0ea21ad4016801d0f4500c60138c95183e00340ac4015804e005464a8bf1183e003200ac003068e016c01485b700621e8c00a881d099a00d441a8d1f0ab2159c41787d70c1606543a88c8e806b000c00a881d099a185c654874f0fae145c40e805b05960804403401580b6009c6e68051099620d426d80eb105e00540a2403180b600b61a781008057016c1a78347004e040401b8023801a018c0ac84f8803b34143fb40018002009a006c04f001a00b4011863b00560dfc1ad801c8057013c125864906de062c07484790185008e006802d009e1924011818500560dbc022402b80460614006802d009e00ac1ad80af1b8a04646d8806101ae) (q (ReplayFast.packedGroup 1 0xc002818506de0024683833e800b000c000801718063252000c5e30006184400082d102063252001c02700060d4c01840038016153402d8005000e) (ReplayFast.packedGroup 0 0x5580030002005c168864906a200bc0088001002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19537 : (runProg 6 (evenMask 217) (s19537,get4 s19537 0) p19537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h31 h46 h64 h78 h91 h96 h102 h106 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s19537 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,(R Z6414 u31 31),Z942,Z942⟩,(R (R u102 Z1971 102) u110 110),(R u121 Z2945 121)⟩,⟨⟨(R u65 Z218 65),(R (R Z5176 u112 112) u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1125,Z6886,Z1125,Z1125⟩,Z2225,Z3418⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z5773 u106 106) u112 112) u127 127),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1338,(R Z7142 u31 31),Z1338,Z1338⟩,(R u46 Z2456 46),Z3756⟩,⟨⟨Z723,Z6126,Z723,Z723⟩,⟨(R u1 Z1663 1),Z7486,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2736 53),(R (R Z4735 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4883 u14 14) u78 78) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z6502,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2011,(R u57 Z3015 57)⟩,⟨⟨Z315,(R Z5396 u127 127),Z315,Z315⟩,⟨Z1172,Z6914,Z1172,Z1172⟩,(R u124 Z2278 124),Z3491⟩,⟨⟨(R Z544 u91 91),(R (R Z5841 u112 112) u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z7233,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,Z2560,Z3823⟩,⟨⟨Z747,Z6192,Z747,Z747⟩,⟨Z1787,Z7618,Z1787,Z1787⟩,(R u53 Z2754 53),(R (R (R Z4764 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4915,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R Z6590 u31 31),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u102 Z2060 102),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z5502 u91 91) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1216 96),Z6979,(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R u46 Z2351 46),Z3550⟩,⟨⟨(R u68 Z583 68),Z5978,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1497,(R Z7367 u31 31),Z1497,Z1497⟩,Z2634,Z3875⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z6252,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1828 4),(R Z7736 u31 31),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2819 53),(R (R (R Z4797 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5030,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1088,Z6716,Z1088,Z1088⟩,Z2151,Z3341⟩,⟨⟨(R u1 Z398 1),(R (R Z5710 u106 106) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1291,Z7071,Z1291,Z1291⟩,Z2415,Z3637⟩,⟨⟨Z644,Z6054,Z644,Z644⟩,⟨Z1593,(R Z7444 u31 31),Z1593,Z1593⟩,Z2678,(R (R (R Z4024 u14 14) u78 78) u112 112)⟩,⟨⟨Z895,Z6326,Z895,Z895⟩,Z1871,(R u57 Z2926 57),(R (R Z4820 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z4867 u14 14) u78 78) u106 106) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z966,Z6430,Z966,Z966⟩,(R (R u102 Z1975 102) u110 110),(R u57 Z2954 57)⟩,⟨⟨(R Z249 u14 14),(R Z5234 u127 127),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1129,Z6895,Z1129,Z1129⟩,Z2236,Z3427⟩,⟨⟨Z493,(R (R (R Z5788 u106 106) u126 126) u127 127),Z493,Z493⟩,⟨(R Z1363 u31 31),Z7173,(R Z1363 u31 31),(R Z1363 u31 31)⟩,Z2463,Z3763⟩,⟨⟨(R Z731 u31 31),Z6142,(R Z731 u31 31),(R Z731 u31 31)⟩,⟨(R u65 Z1700 65),Z7509,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2740 117),(R (R (R Z4747 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R (R Z4888 u14 14) u78 78) u112 112) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z6522,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2025,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z329,(R (R Z5417 u126 126) u127 127),Z329,Z329⟩,⟨Z1178,Z6934,Z1178,Z1178⟩,(R u46 Z2302 46),Z3500⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1455,(R Z7248 u31 31),Z1455,Z1455⟩,Z2585,Z3829⟩,⟨⟨Z752,Z6206,Z752,Z752⟩,⟨Z1802,Z7647,Z1802,Z1802⟩,(R u53 Z2760 53),(R (R Z4773 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4946,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),Z6610,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u57 Z2089 57),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z365 68),(R Z5545 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,(R Z6992 u31 31),Z1235,Z1235⟩,Z2402,Z3581⟩,⟨⟨(R u68 Z590 68),(R Z5994 u31 31),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1505,Z7418,Z1505,Z1505⟩,Z2646,Z3880⟩,⟨⟨Z811,Z6282,Z811,Z811⟩,⟨(R u4 Z1836 4),Z7751,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2844 117),(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5042,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1100,Z6759,Z1100,Z1100⟩,Z2196,Z3355⟩,⟨⟨(R u65 Z422 65),(R Z5723 u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1302,Z7079,Z1302,Z1302⟩,Z2420,Z3647⟩,⟨⟨(R Z648 u78 78),Z6070,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u96 Z1637 96),Z7451,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2696,(R (R (R Z4041 u14 14) u78 78) u126 126)⟩,⟨⟨Z903,Z6358,Z903,Z903⟩,(R u117 (R u102 Z1905 102) 117),(R u121 Z2932 121),(R (R (R Z4825 u14 14) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4874 u14 14) u78 78) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R Z6458 u31 31),Z970,Z970⟩,Z1986,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u102 Z270 102),(R (R Z5297 u112 112) u127 127),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R Z1155 u31 31),Z6902,(R Z1155 u31 31),(R Z1155 u31 31)⟩,Z2240,Z3465⟩,⟨⟨Z514,(R (R Z5801 u112 112) u127 127),Z514,Z514⟩,⟨Z1396,Z7191,Z1396,Z1396⟩,Z2472,Z3780⟩,⟨⟨Z737,Z6162,Z737,Z737⟩,⟨(R Z1735 u38 38),(R Z7522 u31 31),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u117 Z2744 117),(R (R Z4752 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4893 u14 14) u78 78) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z6542,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2029,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z334,(R Z5476 u91 91),Z334,Z334⟩,⟨Z1182,Z6940,Z1182,Z1182⟩,Z2334,Z3531⟩,⟨⟨(R u4 Z560 4),(R (R Z5868 u126 126) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1472,Z7273,Z1472,Z1472⟩,Z2602,Z3837⟩,⟨⟨Z756,Z6226,Z756,Z756⟩,⟨Z1813,(R Z7688 u31 31),Z1813,Z1813⟩,(R u117 (R u102 Z2789 102) 117),(R (R (R Z4780 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5003,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),Z6634,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u121 Z2125 121),(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u68 Z372 68),(R Z5558 u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R Z7006 u31 31),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2406,Z3586⟩,⟨⟨Z615,Z6010,Z615,Z615⟩,⟨(R u96 Z1527 96),Z7428,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2660,Z3884⟩,⟨⟨(R u65 Z845 65),Z6302,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),Z7766,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2878,(R (R (R Z4807 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5073 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1114,Z6801,Z1114,Z1114⟩,Z2212,Z3378⟩,⟨⟨(R u65 Z430 65),(R (R Z5734 u112 112) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z7119 u31 31),Z1322,Z1322⟩,Z2440,Z3719⟩,⟨⟨Z707,Z6090,Z707,Z707⟩,⟨(R u96 Z1643 96),(R Z7456 u31 31),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u53 Z2721 53),(R (R (R Z4048 u14 14) u78 78) u127 127)⟩,⟨⟨Z914,Z6374,Z914,Z914⟩,(R u117 Z1913 117),(R u121 Z2937 121),(R (R Z4853 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4878 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z6474,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2007,(R u57 Z3011 57)⟩,⟨⟨Z301,(R (R Z5312 u126 126) u127 127),Z301,Z301⟩,⟨Z1162,Z6907,Z1162,Z1162⟩,Z2264,Z3471⟩,⟨⟨Z532,(R Z5817 u112 112),Z532,Z532⟩,⟨(R (R Z1420 u32 32) u60 60),Z7199,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,(R u121 (R u117 Z2538 117) 121),Z3792⟩,⟨⟨Z743,Z6182,Z743,Z743⟩,⟨(R Z1762 u106 106),Z7567,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2750 117),(R (R Z4760 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R (R Z4899 u14 14) u78 78) u120 120) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z6570 u31 31),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2052 u38 38),(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5492 u91 91) u112 112) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1205,Z6954,Z1205,Z1205⟩,(R Z2345 u110 110),Z3545⟩,⟨⟨(R u68 Z574 68),Z5962,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1485,Z7304,Z1485,Z1485⟩,Z2608,Z3866⟩,⟨⟨Z767,Z6242,Z767,Z767⟩,⟨Z1818,Z7718,Z1818,Z1818⟩,(R u53 Z2809 53),(R (R (R Z4792 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5021,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1070,Z6666,Z1070,Z1070⟩,(R u46 Z2143 46),Z3319⟩,⟨⟨Z387,(R Z5576 u127 127),Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z7044 u31 31),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2410,Z3595⟩,⟨⟨Z638,Z6038,Z638,Z638⟩,⟨(R (R Z1551 u78 78) u126 126),Z7438,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,Z2666,(R (R (R Z4010 u14 14) u78 78) u106 106)⟩,⟨⟨Z864,(R Z6314 u31 31),Z864,Z864⟩,⟨(R u68 Z1859 68),Z7834,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2914 57),(R (R (R (R Z4812 u14 14) u78 78) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5114 u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1118,Z6843,Z1118,Z1118⟩,Z2221,Z3412⟩,⟨⟨(R Z461 u14 14),(R (R Z5754 u106 106) u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1334,Z7132,Z1334,Z1334⟩,(R (R Z2450 u112 112) u127 127),Z3729⟩,⟨⟨Z714,Z6110,Z714,Z714⟩,⟨(R u128 (R u96 Z1650 96) 128),Z7476,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u53 Z2728 53),Z4592⟩,⟨⟨Z935,Z6394,Z935,Z935⟩,(R u102 Z1954 102),(R u121 Z2941 121),(R (R (R Z4858 u14 14) u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z950,Z6418,Z950,Z950⟩,(R (R u102 Z1972 102) u110 110),(R u57 Z2951 57)⟩,⟨⟨(R u65 Z219 65),(R (R Z5192 u126 126) u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1126,Z6889,Z1126,Z1126⟩,Z2230,Z3422⟩,⟨⟨(R Z490 u106 106),(R (R Z5778 u106 106) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1339,Z7160,Z1339,Z1339⟩,(R u46 Z2458 46),Z3757⟩,⟨⟨(R Z728 u31 31),Z6130,(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R u65 Z1689 65),Z7501,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2737 117),(R (R Z4737 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),Z6506,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2012,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z316,Z5403,Z316,Z316⟩,⟨Z1175,Z6917,Z1175,Z1175⟩,(R (R Z2290 u106 106) u112 112),Z3493⟩,⟨⟨(R Z545 u91 91),(R (R Z5845 u112 112) u126 126),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z7235,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,Z2576,Z3826⟩,⟨⟨Z748,Z6194,Z748,Z748⟩,⟨Z1788,Z7620,Z1788,Z1788⟩,(R u53 Z2755 53),(R (R (R Z4766 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4916,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1033 53),(R Z6594 u31 31),(R u53 Z1033 53),(R u53 Z1033 53)⟩,(R (R Z2081 u112 112) u120 120),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1219 96),(R Z6983 u31 31),(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u46 Z2354 46),Z3566⟩,⟨⟨(R u68 Z586 68),Z5982,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1498,(R Z7402 u31 31),Z1498,Z1498⟩,Z2635,Z3876⟩,⟨⟨(R u96 Z790 96),Z6254,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u4 Z1831 4),(R Z7738 u31 31),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2820 53),(R (R (R Z4798 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5036 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1090,Z6717,Z1090,Z1090⟩,(R u46 Z2154 46),Z3351⟩,⟨⟨(R u65 Z415 65),Z5717,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1294,(R Z7073 u31 31),Z1294,Z1294⟩,Z2417,Z3639⟩,⟨⟨Z645,Z6058,Z645,Z645⟩,⟨(R (R Z1605 u91 91) u127 127),Z7447,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,Z2679,(R (R Z4032 u14 14) u78 78)⟩,⟨⟨Z897,Z6330,Z897,Z897⟩,(R u53 Z1885 53),(R u57 Z2928 57),(R (R Z4821 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4868 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u91 91),Z6438,(R Z967 u91 91),(R Z967 u91 91)⟩,(R (R u102 Z1976 102) u110 110),(R u57 Z2955 57)⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z5261 u112 112),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1135,Z6898,Z1135,Z1135⟩,Z2237,Z3428⟩,⟨⟨Z499,(R Z5789 u112 112),Z499,Z499⟩,⟨(R Z1364 u31 31),(R Z7179 u31 31),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u46 Z2465 46),Z3775⟩,⟨⟨Z733,Z6146,Z733,Z733⟩,⟨Z1706,Z7510,Z1706,Z1706⟩,(R u117 Z2741 117),(R (R (R Z4749 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4889 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),Z6526,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2026,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z330,(R (R Z5421 u91 91) u106 106),Z330,Z330⟩,⟨Z1179,Z6935,Z1179,Z1179⟩,(R u46 Z2304 46),Z3501⟩,⟨⟨(R u4 Z554 4),(R Z5856 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1469 u31 31),Z7252,(R Z1469 u31 31),(R Z1469 u31 31)⟩,Z2599,Z3830⟩,⟨⟨Z753,Z6210,Z753,Z753⟩,⟨Z1803,Z7649,Z1803,Z1803⟩,(R u53 Z2762 53),(R (R (R Z4774 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4951 u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),Z6618,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u57 Z2095 57),(R u46 Z3178 46)⟩,⟨⟨(R u68 Z366 68),(R (R Z5547 u106 106) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),Z6996,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2403,Z3582⟩,⟨⟨(R u68 Z592 68),Z5998,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1507,Z7423,Z1507,Z1507⟩,Z2647,Z3881⟩,⟨⟨(R u1 Z814 1),Z6286,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),Z7754,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2845 117),(R (R (R Z4804 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5046 u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1103,Z6781,Z1103,Z1103⟩,Z2198,Z3357⟩,⟨⟨(R u65 Z424 65),(R Z5724 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1305,Z7080,Z1305,Z1305⟩,Z2421,Z3651⟩,⟨⟨(R Z649 u78 78),Z6074,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z7453 u31 31),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R u124 Z2706 124),(R (R (R Z4042 u14 14) u78 78) u126 126)⟩,⟨⟨Z908,Z6362,Z908,Z908⟩,(R u117 (R u102 Z1907 102) 117),(R u121 Z2933 121),(R (R (R Z4849 u14 14) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4875 u14 14) u78 78) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),Z6462,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2001,(R u121 Z2981 121)⟩,⟨⟨(R Z275 u78 78),(R Z5302 u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1158,Z6904,Z1158,Z1158⟩,Z2241,Z3467⟩,⟨⟨Z515,Z5802,Z515,Z515⟩,⟨Z1397,Z7192,Z1397,Z1397⟩,(R Z2479 u64 64),Z3786⟩,⟨⟨Z740,Z6170,Z740,Z740⟩,⟨(R Z1738 u38 38),Z7528,(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R u117 Z2745 117),(R (R (R Z4753 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z6546,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2030,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u4 Z335 4),(R (R Z5479 u91 91) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1186,Z6941,Z1186,Z1186⟩,Z2336,Z3534⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1473 u31 31),Z7278,(R Z1473 u31 31),(R Z1473 u31 31)⟩,Z2605,Z3840⟩,⟨⟨Z757,Z6234,Z757,Z757⟩,⟨Z1814,Z7692,Z1814,Z1814⟩,Z2806,(R (R (R Z4782 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5005 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),Z6642,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u121 Z2126 121),(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u68 Z373 68),(R Z5566 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),Z7022,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2407,Z3589⟩,⟨⟨Z619,Z6018,Z619,Z619⟩,⟨(R u96 Z1528 96),Z7429,(R u96 Z1528 96),(R u96 Z1528 96)⟩,Z2661,Z3885⟩,⟨⟨(R u65 Z849 65),Z6304,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),(R Z7782 u31 31),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2880 u64 64),(R (R (R Z4808 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5079,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1115,Z6803,Z1115,Z1115⟩,Z2216,Z3382⟩,⟨⟨(R u65 Z431 65),(R (R Z5736 u112 112) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,Z7123,Z1328,Z1328⟩,Z2442,Z3722⟩,⟨⟨Z709,Z6094,Z709,Z709⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z7458 u31 31),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u53 Z2722 53),(R Z4252 u127 127)⟩,⟨⟨Z915,Z6378,Z915,Z915⟩,(R u117 Z1914 117),(R u121 Z2938 121),(R (R Z4854 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4879 u14 14) u78 78) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z6482,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2008,(R u57 Z3012 57)⟩,⟨⟨Z302,(R Z5339 u127 127),Z302,Z302⟩,⟨Z1163,(R Z6908 u31 31),Z1163,Z1163⟩,(R Z2267 u60 60),Z3472⟩,⟨⟨(R Z540 u91 91),(R (R Z5822 u112 112) u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1431 96),Z7220,(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u121 (R u117 Z2544 117) 121),Z3799⟩,⟨⟨Z744,Z6186,Z744,Z744⟩,⟨Z1765,Z7576,Z1765,Z1765⟩,(R u117 Z2751 117),(R (R (R Z4761 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R (R Z4900 u14 14) u78 78) u120 120) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,(R Z6574 u31 31),Z1018,Z1018⟩,(R Z2053 u38 38),(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u4 Z345 4),(R Z5494 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1207 u32 32),(R Z6973 u31 31),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R Z2346 u110 110),Z3546⟩,⟨⟨(R u68 Z577 68),Z5966,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1487,(R Z7323 u31 31),Z1487,Z1487⟩,Z2611,Z3868⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z6246,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u4 Z1822 4),Z7720,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2810 53),(R (R Z4793 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5022 u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1076,Z6678,Z1076,Z1076⟩,Z2145,Z3331⟩,⟨⟨(R u1 Z389 1),(R (R Z5582 u120 120) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),Z7048,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2411,Z3596⟩,⟨⟨Z639,Z6042,Z639,Z639⟩,⟨(R u96 Z1581 96),Z7439,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2667,(R (R (R Z4011 u14 14) u78 78) u106 106)⟩,⟨⟨Z882,(R Z6316 u31 31),Z882,Z882⟩,⟨(R u68 Z1860 68),Z7835,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2918 57),(R (R (R Z4816 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5150 u106 106) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1119,Z6845,Z1119,Z1119⟩,Z2222,Z3413⟩,⟨⟨(R Z462 u14 14),(R Z5762 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1335,Z7134,Z1335,Z1335⟩,(R (R Z2451 u112 112) u127 127),Z3735⟩,⟨⟨Z716,Z6114,Z716,Z716⟩,⟨(R u128 (R u96 Z1651 96) 128),Z7477,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u53 Z2729 53),Z4674⟩,⟨⟨Z938,Z6402,Z938,Z938⟩,(R u102 Z1962 102),(R u121 Z2942 121),(R (R (R Z4859 u14 14) u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z4864 u14 14) u78 78) u106 106) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z956,Z6422,Z956,Z956⟩,(R u102 Z1973 102),(R u57 Z2952 57)⟩,⟨⟨Z225,Z5202,Z225,Z225⟩,⟨Z1127,Z6890,Z1127,Z1127⟩,Z2233,Z3424⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z5784 u106 106) u120 120) u126 126),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1340,Z7164,Z1340,Z1340⟩,Z2459,Z3758⟩,⟨⟨(R Z729 u31 31),(R Z6134 u31 31),(R Z729 u31 31),(R Z729 u31 31)⟩,⟨(R u65 Z1694 65),Z7502,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2738 117),(R (R (R Z4741 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),Z6510,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2013,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z327,(R Z5407 u127 127),Z327,Z327⟩,⟨Z1176,(R Z6923 u31 31),Z1176,Z1176⟩,Z2295,Z3495⟩,⟨⟨Z546,(R (R (R Z5848 u112 112) u120 120) u126 126),Z546,Z546⟩,⟨Z1447,(R Z7239 u31 31),Z1447,Z1447⟩,Z2581,Z3827⟩,⟨⟨Z749,(R Z6198 u31 31),Z749,Z749⟩,⟨Z1789,Z7640,Z1789,Z1789⟩,(R u53 Z2757 53),(R (R (R Z4767 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4920 u127 127),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),Z6602,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2083,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1222 96),Z6987,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u46 Z2360 46),Z3575⟩,⟨⟨(R u68 Z587 68),Z5986,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,(R Z7414 u31 31),Z1499,Z1499⟩,Z2639,Z3877⟩,⟨⟨(R u96 Z792 96),(R Z6258 u31 31),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u4 Z1833 4),Z7743,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2821 53),(R (R (R Z4799 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5037 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1093,Z6719,Z1093,Z1093⟩,Z2189,Z3352⟩,⟨⟨(R u65 Z418 65),(R Z5718 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1299,Z7076,Z1299,Z1299⟩,Z2418,Z3642⟩,⟨⟨(R Z646 u78 78),Z6062,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 Z1635 96),Z7448,(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R Z2690 u60 60),(R (R (R Z4033 u14 14) u78 78) u120 120)⟩,⟨⟨Z899,Z6342,Z899,Z899⟩,(R u117 (R u102 Z1900 102) 117),(R u57 Z2929 57),(R (R (R Z4822 u14 14) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4869 u14 14) u78 78) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u91 91),Z6442,(R Z968 u91 91),(R Z968 u91 91)⟩,Z1977,(R u57 Z2956 57)⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z5285 u112 112),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R Z1151 u31 31),Z6899,(R Z1151 u31 31),(R Z1151 u31 31)⟩,Z2238,Z3430⟩,⟨⟨Z505,(R Z5795 u127 127),Z505,Z505⟩,⟨(R Z1367 u31 31),Z7185,(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R u46 Z2467 46),Z3776⟩,⟨⟨Z734,Z6150,Z734,Z734⟩,⟨Z1712,(R Z7513 u31 31),Z1712,Z1712⟩,(R u117 Z2742 117),(R (R (R Z4750 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z6534 u31 31),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2027,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z332,(R (R (R Z5471 u91 91) u106 106) u126 126),Z332,Z332⟩,⟨Z1180,Z6936,Z1180,Z1180⟩,Z2321,Z3503⟩,⟨⟨(R u4 Z555 4),(R (R Z5862 u126 126) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1470 u31 31),Z7254,(R Z1470 u31 31),(R Z1470 u31 31)⟩,Z2600,Z3833⟩,⟨⟨Z754,Z6214,Z754,Z754⟩,⟨Z1805,(R Z7655 u31 31),Z1805,Z1805⟩,(R u117 (R u102 Z2785 102) 117),(R (R Z4775 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4972 u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),Z6622,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u121 Z2121 121),(R Z3180 u64 64)⟩,⟨⟨(R u68 Z367 68),(R (R Z5550 u106 106) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),Z6998,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2404,Z3583⟩,⟨⟨Z595,Z6002,Z595,Z595⟩,⟨Z1509,Z7424,Z1509,Z1509⟩,Z2649,Z3882⟩,⟨⟨(R u65 Z840 65),Z6294,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),Z7756,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2848 117),(R (R (R Z4805 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨Z175,(R (R Z5052 u120 120) u126 126),Z175,Z175⟩,⟨Z1105,(R Z6784 u31 31),Z1105,Z1105⟩,Z2207,Z3373⟩,⟨⟨(R u65 Z427 65),(R Z5725 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1310,(R Z7086 u31 31),Z1310,Z1310⟩,Z2423,Z3684⟩,⟨⟨Z705,Z6078,Z705,Z705⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z7454 u31 31),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u124 Z2707 124),(R (R (R Z4043 u14 14) u78 78) u126 126)⟩,⟨⟨Z911,(R Z6366 u31 31),Z911,Z911⟩,(R u117 Z1909 117),(R u121 Z2934 121),(R (R Z4851 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4876 u14 14) u78 78) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),Z6466,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2002,Z2999⟩,⟨⟨Z281,(R Z5306 u127 127),Z281,Z281⟩,⟨Z1160,Z6905,Z1160,Z1160⟩,Z2242,Z3469⟩,⟨⟨Z517,(R (R Z5812 u120 120) u126 126),Z517,Z517⟩,⟨(R Z1415 u32 32),(R Z7193 u31 31),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3787⟩,⟨⟨Z741,Z6174,Z741,Z741⟩,⟨(R u102 Z1744 102),(R Z7534 u31 31),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u117 Z2747 117),(R (R (R Z4758 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4896 u14 14) u78 78) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z6558,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2038,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u4 Z339 4),(R (R Z5480 u91 91) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1198,Z6943,Z1198,Z1198⟩,(R Z2342 u110 110),Z3540⟩,⟨⟨(R u4 Z563 4),Z5954,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1476,Z7280,Z1476,Z1476⟩,Z2606,Z3854⟩,⟨⟨Z758,Z6236,Z758,Z758⟩,⟨Z1815,Z7694,Z1815,Z1815⟩,(R u53 Z2807 53),(R (R (R Z4783 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5011 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),Z6646,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u121 Z2128 121),(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u68 Z378 68),(R (R Z5570 u112 112) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),Z7038,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2408,Z3591⟩,⟨⟨(R Z621 u14 14),Z6022,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1531,Z7431,Z1531,Z1531⟩,Z2663,Z3886⟩,⟨⟨(R u65 Z854 65),Z6306,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),(R Z7788 u31 31),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2881 u64 64),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5087 u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1116,Z6824,Z1116,Z1116⟩,Z2217,Z3384⟩,⟨⟨Z436,(R (R Z5737 u112 112) u127 127),Z436,Z436⟩,⟨Z1330,(R Z7128 u31 31),Z1330,Z1330⟩,Z2445,Z3726⟩,⟨⟨Z710,Z6102,Z710,Z710⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z7459 u31 31),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u53 Z2723 53),(R Z4309 u127 127)⟩,⟨⟨Z916,Z6382,Z916,Z916⟩,(R u117 Z1917 117),(R u121 Z2939 121),(R (R (R Z4855 u14 14) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4881 u14 14) u78 78) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z6494,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2009,(R u57 Z3013 57)⟩,⟨⟨Z303,(R (R Z5375 u106 106) u112 112),Z303,Z303⟩,⟨Z1165,Z6910,Z1165,Z1165⟩,(R Z2268 u60 60),Z3488⟩,⟨⟨Z541,Z5823,Z541,Z541⟩,⟨(R u96 Z1432 96),Z7221,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3803⟩,⟨⟨Z745,Z6188,Z745,Z745⟩,⟨Z1773,Z7586,Z1773,Z1773⟩,(R u117 Z2752 117),(R (R Z4762 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R (R Z4903 u14 14) u78 78) u126 126) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R Z6578 u31 31),Z1023,Z1023⟩,(R Z2056 u38 38),(R u124 Z3102 124)⟩,⟨⟨(R u4 Z346 4),(R (R Z5497 u91 91) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),Z6976,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2347,Z3547⟩,⟨⟨(R u68 Z580 68),Z5970,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,(R Z7334 u31 31),Z1495,Z1495⟩,Z2613,Z3873⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z6248,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u4 Z1825 4),Z7724,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2817 53),(R (R Z4794 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5028 u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1078,Z6682,Z1078,Z1078⟩,(R u46 Z2147 46),Z3337⟩,⟨⟨(R u1 Z392 1),(R (R Z5583 u120 120) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z7050,Z1288,Z1288⟩,Z2412,Z3613⟩,⟨⟨Z640,Z6046,Z640,Z640⟩,⟨(R u96 Z1582 96),Z7441,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2669,(R (R (R Z4012 u14 14) u78 78) u106 106)⟩,⟨⟨Z885,Z6318,Z885,Z885⟩,(R u68 Z1862 68),(R u57 Z2921 57),(R (R Z4817 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5156 u106 106) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1123,(R Z6851 u31 31),Z1123,Z1123⟩,Z2223,Z3415⟩,⟨⟨(R Z466 u14 14),(R (R (R Z5770 u106 106) u112 112) u120 120),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1336,(R Z7139 u31 31),Z1336,Z1336⟩,(R (R Z2452 u112 112) u127 127),Z3739⟩,⟨⟨Z718,Z6118,Z718,Z718⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7480,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u53 Z2732 53),Z4676⟩,⟨⟨Z940,Z6406,Z940,Z940⟩,(R u102 Z1963 102),(R u121 Z2943 121),(R (R (R Z4860 u14 14) u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z4866 u14 14) u78 78) u106 106) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u91 91),Z6426,(R Z964 u91 91),(R Z964 u91 91)⟩,(R (R u102 Z1974 102) u110 110),(R u57 Z2953 57)⟩,⟨⟨Z228,(R Z5207 u127 127),Z228,Z228⟩,⟨Z1128,(R Z6892 u31 31),Z1128,Z1128⟩,Z2234,Z3425⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z5785 u106 106) u120 120) u127 127),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1349,Z7170,Z1349,Z1349⟩,Z2461,Z3762⟩,⟨⟨(R Z730 u31 31),Z6138,(R Z730 u31 31),(R Z730 u31 31)⟩,⟨(R u65 Z1698 65),Z7507,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2739 117),(R (R (R Z4744 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R (R Z4887 u14 14) u78 78) u112 112) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),Z6514,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2024,(R u121 Z3039 121)⟩,⟨⟨Z328,(R Z5411 u127 127),Z328,Z328⟩,⟨Z1177,Z6929,Z1177,Z1177⟩,(R u46 Z2299 46),Z3498⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1453,Z7245,Z1453,Z1453⟩,Z2582,Z3828⟩,⟨⟨Z751,Z6202,Z751,Z751⟩,⟨Z1793,Z7641,Z1793,Z1793⟩,(R u53 Z2758 53),(R (R (R Z4769 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4930 u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),Z6606,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u57 Z2086 57),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z361 68),(R (R Z5544 u106 106) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1231 u120 120),Z6989,(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2401,Z3579⟩,⟨⟨(R u68 Z589 68),Z5990,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,Z7417,Z1500,Z1500⟩,Z2645,Z3879⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z6262,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u4 Z1834 4),Z7749,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2822 53),(R (R (R Z4802 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5041 u112 112) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1098,Z6721,Z1098,Z1098⟩,Z2194,Z3353⟩,⟨⟨(R u65 Z421 65),Z5719,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1300,Z7077,Z1300,Z1300⟩,Z2419,Z3644⟩,⟨⟨(R Z647 u78 78),(R Z6065 u31 31),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z7450,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,(R u124 Z2694 124),(R (R (R Z4035 u14 14) u78 78) u120 120)⟩,⟨⟨Z901,Z6350,Z901,Z901⟩,(R u117 (R u102 Z1903 102) 117),(R u121 Z2930 121),(R (R (R Z4824 u14 14) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4872 u14 14) u78 78) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u91 91),Z6454,(R Z969 u91 91),(R Z969 u91 91)⟩,Z1984,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u102 Z264 102),(R (R Z5296 u112 112) u126 126),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R Z1153 u31 31),Z6901,(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2239,Z3441⟩,⟨⟨Z512,(R (R Z5800 u112 112) u126 126),Z512,Z512⟩,⟨Z1394,Z7190,Z1394,Z1394⟩,(R u46 Z2469 46),Z3778⟩,⟨⟨Z735,Z6158,Z735,Z735⟩,⟨Z1726,Z7520,Z1726,Z1726⟩,(R u117 Z2743 117),(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4892 u14 14) u78 78) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),Z6538,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2028,(R u124 Z3086 124)⟩,⟨⟨Z333,(R (R (R Z5472 u91 91) u106 106) u127 127),Z333,Z333⟩,⟨Z1181,(R Z6937 u31 31),Z1181,Z1181⟩,Z2332,Z3505⟩,⟨⟨(R u4 Z557 4),(R (R Z5865 u120 120) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1471 u31 31),(R Z7260 u31 31),(R Z1471 u31 31),(R Z1471 u31 31)⟩,Z2601,Z3835⟩,⟨⟨Z755,Z6222,Z755,Z755⟩,⟨Z1808,Z7673,Z1808,Z1808⟩,(R u117 Z2786 117),(R (R (R Z4777 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4978 u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),Z6630,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u121 Z2123 121),(R Z3232 u64 64)⟩,⟨⟨(R u68 Z371 68),Z5553,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),(R Z7004 u31 31),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2405,Z3585⟩,⟨⟨Z599,Z6006,Z599,Z599⟩,⟨Z1518,(R Z7425 u31 31),Z1518,Z1518⟩,Z2658,Z3883⟩,⟨⟨(R u65 Z843 65),Z6298,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),Z7760,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R Z2857 u120 120) u127 127),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5056 u126 126) u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1113,Z6798,Z1113,Z1113⟩,Z2210,Z3375⟩,⟨⟨(R u65 Z428 65),(R Z5731 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,Z7115,Z1313,Z1313⟩,Z2438,Z3691⟩,⟨⟨Z706,Z6082,Z706,Z706⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z7455 u31 31),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R Z2715 u120 120),(R (R (R Z4044 u14 14) u78 78) u126 126)⟩,⟨⟨Z913,Z6370,Z913,Z913⟩,(R u117 Z1911 117),(R u121 Z2936 121),(R (R (R Z4852 u14 14) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4877 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z6470,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2004,(R u57 Z3010 57)⟩,⟨⟨Z290,(R (R Z5309 u120 120) u127 127),Z290,Z290⟩,⟨Z1161,Z6906,Z1161,Z1161⟩,Z2243,Z3470⟩,⟨⟨Z518,(R (R Z5816 u126 126) u127 127),Z518,Z518⟩,⟨(R (R Z1419 u32 32) u60 60),Z7197,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,(R u57 (R u53 Z2518 53) 57),Z3789⟩,⟨⟨Z742,Z6178,Z742,Z742⟩,⟨(R u102 Z1750 102),Z7554,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u117 Z2748 117),(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4897 u14 14) u78 78) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),Z6562,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2047,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u4 Z340 4),(R (R Z5488 u91 91) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),Z6949,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R Z2344 u110 110),Z3543⟩,⟨⟨(R u4 Z564 4),Z5958,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1479,(R Z7298 u31 31),Z1479,Z1479⟩,Z2607,Z3861⟩,⟨⟨Z765,Z6238,Z765,Z765⟩,⟨Z1816,(R Z7702 u31 31),Z1816,Z1816⟩,(R u53 Z2808 53),(R (R (R Z4789 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5014 u106 106) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),Z6654,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u46 Z2141 46),(R Z3237 u31 31)⟩,⟨⟨(R u68 Z379 68),Z5572,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),Z7042,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2409,Z3593⟩,⟨⟨Z637,Z6034,Z637,Z637⟩,⟨(R u96 Z1537 96),(R Z7435 u31 31),(R u96 Z1537 96),(R u96 Z1537 96)⟩,Z2665,(R (R Z3987 u14 14) u78 78)⟩,⟨⟨Z859,Z6310,Z859,Z859⟩,⟨(R u68 Z1857 68),Z7809,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z2883 u64 64),(R (R (R (R Z4811 u14 14) u78 78) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5092 u91 91) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1117,Z6826,Z1117,Z1117⟩,Z2220,Z3385⟩,⟨⟨Z440,(R Z5746 u127 127),Z440,Z440⟩,⟨Z1331,Z7129,Z1331,Z1331⟩,(R (R Z2448 u112 112) u127 127),Z3727⟩,⟨⟨Z712,Z6106,Z712,Z712⟩,⟨(R u128 (R u96 Z1648 96) 128),Z7474,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R u53 Z2725 53),(R Z4311 u127 127)⟩,⟨⟨Z917,Z6390,Z917,Z917⟩,(R u102 Z1951 102),(R u121 Z2940 121),(R (R (R Z4857 u14 14) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4882 u14 14) u78 78) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R Z6498 u31 31),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2010,(R u57 Z3014 57)⟩,⟨⟨Z304,(R Z5376 u106 106),Z304,Z304⟩,⟨Z1166,Z6912,Z1166,Z1166⟩,(R u124 Z2276 124),Z3489⟩,⟨⟨(R Z543 u91 91),(R (R Z5837 u126 126) u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R Z7229 u31 31),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,(R u121 (R u117 Z2551 117) 121),Z3806⟩,⟨⟨Z746,Z6190,Z746,Z746⟩,⟨Z1782,(R Z7603 u31 31),Z1782,Z1782⟩,Z2753,(R (R Z4763 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4914 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R Z6582 u31 31),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u102 Z2057 102),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z347 4),(R (R Z5498 u91 91) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1213 96),Z6977,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u46 Z2349 46),Z3548⟩,⟨⟨(R u68 Z581 68),Z5974,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,Z7348,Z1496,Z1496⟩,Z2623,Z3874⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z6250,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u4 Z1827 4),Z7730,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2818 53),(R (R (R Z4795 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5029 u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1087,Z6702,Z1087,Z1087⟩,(R u46 Z2149 46),Z3339⟩,⟨⟨(R u1 Z396 1),(R (R Z5586 u126 126) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1289,Z7070,Z1289,Z1289⟩,Z2413,Z3620⟩,⟨⟨Z641,Z6050,Z641,Z641⟩,⟨(R u96 Z1587 96),Z7442,(R u96 Z1587 96),(R u96 Z1587 96)⟩,Z2672,(R (R (R Z4022 u14 14) u78 78) u112 112)⟩,⟨⟨Z888,Z6322,Z888,Z888⟩,(R u68 Z1863 68),(R u57 Z2922 57),(R (R (R Z4819 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5164 u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1124,Z6884,Z1124,Z1124⟩,Z2224,Z3417⟩,⟨⟨(R Z487 u78 78),(R (R (R Z5772 u106 106) u112 112) u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1337,(R Z7140 u31 31),Z1337,Z1337⟩,(R u46 Z2455 46),Z3741⟩,⟨⟨Z720,Z6122,Z720,Z720⟩,⟨(R u96 Z1653 96),Z7481,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u53 Z2735 53),(R (R Z4733 u14 14) u78 78)⟩,⟨⟨Z941,Z6410,Z941,Z941⟩,(R u102 Z1966 102),(R u121 Z2944 121),(R (R (R (R Z4861 u14 14) u78 78) u106 106) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19537 ok19537)
